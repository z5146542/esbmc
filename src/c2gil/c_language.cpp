#include <util/base/compiler_defs.h>
CC_DIAGNOSTIC_PUSH()
CC_DIAGNOSTIC_IGNORE_LLVM_CHECKS()
#include <clang/AST/RecordLayout.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/Builtins.h>
#include <clang/Frontend/ASTUnit.h>
#include <clang/Index/USRGeneration.h>
CC_DIAGNOSTIC_POP()

#include <c2gil/c_language.h>
#include <util/expr/type_byte_size.h>
#include <util/irep/migrate.h>
#include <util/symtab/context.h>

#include <algorithm>

namespace
{
using layoutt = c2gil_languaget::layoutt;

std::string place(
  const std::string &file,
  const std::string &line,
  const std::string &column)
{
  return file + ":" + line + ":" + column;
}

bool same(
  const layoutt &layout,
  const struct_union_typet &type,
  const namespacet &ns)
{
  const type2tc migrated = ns.follow(migrate_type(type));
  std::vector<BigInt> offsets;
  for (const struct_union_typet::componentt &member : type.components())
    if (!member.get_is_padding())
      offsets.push_back(member_offset_bits(migrated, member.get_name(), &ns));
  if (offsets.size() != layout.offsets.size())
    return false;
  for (std::size_t i = 0; i < offsets.size(); ++i)
    if (layout.offsets[i] != -1 && layout.offsets[i] != offsets[i])
      return false;
  return type_byte_size(migrated, &ns) == layout.bytes;
}

class left_out_visitort : public clang::RecursiveASTVisitor<left_out_visitort>
{
public:
  left_out_visitort(
    const clang::ASTContext &context,
    std::multimap<irep_idt, refusalt> &refusals,
    std::multimap<std::string, layoutt> &layouts)
    : context(context),
      sources(context.getSourceManager()),
      refusals(refusals),
      layouts(layouts)
  {
  }

  bool TraverseFunctionDecl(clang::FunctionDecl *function)
  {
    llvm::SmallString<128> usr;
    clang::index::generateUSRForDecl(function, usr);
    id = usr.str().str();
    return RecursiveASTVisitor::TraverseFunctionDecl(function);
  }

  bool VisitFunctionDecl(clang::FunctionDecl *function)
  {
    if (
      function->hasAttr<clang::ConstructorAttr>() ||
      function->hasAttr<clang::DestructorAttr>())
    {
      id = "c:@F@main";
      refuse(
        constructt::attribute,
        "a function that runs before or after main()",
        function->getLocation());
    }
    return true;
  }

  bool VisitRecordDecl(clang::RecordDecl *record)
  {
    if (!record->isCompleteDefinition() || record->isInvalidDecl())
      return true;
    const clang::ASTRecordLayout &clangs = context.getASTRecordLayout(record);
    layoutt layout = {clangs.getSize().getQuantity(), {}};
    for (const clang::FieldDecl *field : record->fields())
      layout.offsets.push_back(
        field->isBitField()
          ? BigInt(-1)
          : BigInt(clangs.getFieldOffset(field->getFieldIndex())));
    // The front end takes a type's place from the same call.
    const clang::PresumedLoc at = sources.getPresumedLoc(
      sources.getFileLoc(record->getSourceRange().getBegin()));
    if (at.isValid())
      layouts.emplace(
        place(
          at.getFilename(),
          std::to_string(at.getLine()),
          std::to_string(at.getColumn())),
        layout);
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *variable)
  {
    if (variable->hasAttr<clang::CleanupAttr>())
      refuse(
        constructt::attribute,
        "a call at the end of a variable's scope",
        variable->getLocation());
    if (variable->hasLocalStorage() && variable->hasAttr<clang::AsmLabelAttr>())
      refuse(
        constructt::assembly,
        "a variable in a register of the machine",
        variable->getLocation());
    return true;
  }

  bool VisitAsmStmt(clang::AsmStmt *statement)
  {
    refuse(
      constructt::assembly, "a statement in assembly", statement->getAsmLoc());
    return true;
  }

  // Where a bit-field lies in its unit is lost in the GOTO program.
  bool VisitMemberExpr(clang::MemberExpr *member)
  {
    const auto *field =
      llvm::dyn_cast<clang::FieldDecl>(member->getMemberDecl());
    if (field && field->isBitField())
      refuse(constructt::bit_field, "a bit-field", member->getMemberLoc());
    return true;
  }

  bool VisitInitListExpr(clang::InitListExpr *list)
  {
    const clang::RecordDecl *record = list->getType()->getAsRecordDecl();
    if (record && !record->isUnion())
      for (const clang::FieldDecl *field : record->fields())
        if (field->isBitField())
        {
          refuse(
            constructt::bit_field,
            "an initial value for a bit-field",
            list->getBeginLoc());
          break;
        }
    return true;
  }

  bool VisitCallExpr(clang::CallExpr *call)
  {
    // The front end drops the path on which the condition is false, where C
    // has an error.
    if (call->getBuiltinCallee() == clang::Builtin::BI__builtin_assume)
      refuse(
        constructt::assume_false, "__builtin_assume()", call->getBeginLoc());
    return true;
  }

  bool VisitCastExpr(clang::CastExpr *cast)
  {
    if (narrows(cast->getType()) && !narrows(cast->getSubExpr()->getType()))
      refuse(
        constructt::qualifier,
        "__cheri_input or __cheri_output",
        cast->getBeginLoc());
    return true;
  }

private:
  const clang::ASTContext &context;
  const clang::SourceManager &sources;
  std::multimap<irep_idt, refusalt> &refusals;
  std::multimap<std::string, layoutt> &layouts;
  irep_idt id;

  static bool narrows(clang::QualType type)
  {
    const clang::QualType pointee = type->getPointeeType();
    return !pointee.isNull() &&
           (pointee.getCanonicalType().getQualifiers().hasInput() ||
            pointee.getCanonicalType().getQualifiers().hasOutput());
  }

  void refuse(
    constructt construct,
    const std::string &detail,
    clang::SourceLocation where)
  {
    const clang::PresumedLoc at = sources.getPresumedLoc(where);
    locationt location;
    if (at.isValid())
    {
      location.set_file(at.getFilename());
      location.set_line(at.getLine());
    }
    refusals.emplace(id, refusalt{construct, detail, location});
  }
};
} // namespace

bool c2gil_languaget::parse(const std::string &path)
{
  if (clang_c_languaget::parse(path))
    return true;
  left_out_visitort(AST->getASTContext(), refusals, layouts)
    .TraverseDecl(AST->getASTContext().getTranslationUnitDecl());
  return false;
}

front_end_factst c2gil_languaget::facts(const contextt &context) const
{
  front_end_factst facts;
  facts.left_out = refusals;
  const namespacet ns(context);
  context.foreach_operand([&](const symbolt &symbol) {
    const typet &type = symbol.get_type();
    if (
      !symbol.is_type || !(type.is_struct() || type.is_union()) ||
      type.incomplete())
      return;
    const struct_union_typet &declared = to_struct_union_type(type);
    const locationt &at = declared.location();
    const auto [first, last] = layouts.equal_range(place(
      at.file().as_string(), at.line().as_string(), at.column().as_string()));
    // Two types from one macro have one place.
    if (first == last || !std::all_of(first, last, [&](const auto &layout) {
          return same(layout.second, declared, ns);
        }))
      facts.misplaced.insert(declared.tag());
  });
  return facts;
}

languaget *new_c2gil_language()
{
  return new c2gil_languaget();
}

#include <util/base/compiler_defs.h>
CC_DIAGNOSTIC_PUSH()
CC_DIAGNOSTIC_IGNORE_LLVM_CHECKS()
#include <clang/AST/Attr.h>
#include <clang/AST/RecordLayout.h>
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Frontend/ASTUnit.h>
#include <clang/Index/USRGeneration.h>
CC_DIAGNOSTIC_POP()

#include <c2gil/c_language.h>
#include <goto2gil/runtime.h>
#include <util/config/config.h>
#include <util/expr/type_byte_size.h>
#include <util/irep/migrate.h>
#include <util/symtab/context.h>

#include <algorithm>
#include <memory>
#include <set>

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

front_end_factst::structuret
structure(const struct_union_typet &declared, const layoutt &layout, bool known)
{
  front_end_factst::structuret out = {
    declared.tag(),
    layout.tag,
    declared.is_union(),
    known,
    layout.bytes,
    layout.align,
    {}};
  if (!known)
    return out;
  std::size_t i = 0;
  for (const struct_union_typet::componentt &member : declared.components())
  {
    if (member.get_is_padding())
      continue;
    std::optional<BigInt> offset;
    if (layout.offsets[i] != -1)
      offset = layout.offsets[i] / 8;
    out.fields.push_back(
      {layout.names[i], offset, migrate_type(member.type())});
    ++i;
  }
  return out;
}

// The lists of what the front end is known to keep, or to leave out without a
// change to what a program computes. Anything else is refused.

/// @p of is the declaration that has it, or null for a statement.
bool is_kept(const clang::Attr &attribute, const clang::Decl *of)
{
  switch (attribute.getKind())
  {
  // For the compiler's warnings, its choice of what to inline and the names of
  // its built-in functions.
  case clang::attr::AlwaysInline:
  case clang::attr::Builtin:
  case clang::attr::Deprecated:
  case clang::attr::EnumExtensibility:
  case clang::attr::FallThrough:
  case clang::attr::FlagEnum:
  case clang::attr::Format:
  case clang::attr::NoInline:
  case clang::attr::Unused:
  case clang::attr::WarnUnusedResult:
  // C has no exceptions.
  case clang::attr::NoThrow:
  // It widens bounds that are never narrowed to a member here.
  case clang::attr::CHERISubobjectBoundsUseRemainingSize:
    return true;

  // Promises. If the program breaks one of its own, C has an error, and nothing
  // would report it; the runtime keeps those of the C library.
  case clang::attr::AllocAlign:
  case clang::attr::AllocSize:
  case clang::attr::C11NoReturn:
  case clang::attr::Const:
  case clang::attr::Pure:
  case clang::attr::Restrict:
  {
    const auto *function = llvm::dyn_cast_or_null<clang::FunctionDecl>(of);
    return attribute.isImplicit() || (function && !function->hasBody());
  }

  // A type's layout is compared with clang's. A variable's block is aligned for
  // every type, and no program can ask for more of its address.
  case clang::attr::Aligned:
    return of &&
           llvm::isa<clang::RecordDecl, clang::FieldDecl, clang::VarDecl>(of);
  case clang::attr::Packed:
    return of && llvm::isa<clang::RecordDecl, clang::FieldDecl>(of);

  default:
    return false;
  }
}

bool is_kept(clang::QualType type)
{
  type = type.getCanonicalType();
  while (true)
  {
    clang::Qualifiers others = type.getQualifiers();
    others.removeCVRQualifiers();
    if (!others.empty() || type->isAtomicType())
      return false;
    if (type->isPointerType())
      type = type->getPointeeType();
    else if (type->isArrayType())
      type = type->castAsArrayTypeUnsafe()->getElementType();
    else
      return true;
  }
}

bool is_kept(const clang::Stmt &statement)
{
  using clang::Stmt;
  switch (statement.getStmtClass())
  {
  case Stmt::ArraySubscriptExprClass:
  case Stmt::AttributedStmtClass:
  case Stmt::BinaryOperatorClass:
  case Stmt::BreakStmtClass:
  case Stmt::CallExprClass:
  case Stmt::CaseStmtClass:
  case Stmt::CharacterLiteralClass:
  case Stmt::CompoundAssignOperatorClass:
  case Stmt::CompoundLiteralExprClass:
  case Stmt::CompoundStmtClass:
  case Stmt::ConditionalOperatorClass:
  case Stmt::ConstantExprClass:
  case Stmt::ContinueStmtClass:
  case Stmt::DeclRefExprClass:
  case Stmt::DeclStmtClass:
  case Stmt::DefaultStmtClass:
  case Stmt::DesignatedInitExprClass:
  case Stmt::DoStmtClass:
  case Stmt::FloatingLiteralClass:
  case Stmt::ForStmtClass:
  case Stmt::GotoStmtClass:
  case Stmt::IfStmtClass:
  case Stmt::ImplicitValueInitExprClass:
  case Stmt::InitListExprClass:
  case Stmt::IntegerLiteralClass:
  case Stmt::LabelStmtClass:
  case Stmt::MemberExprClass:
  case Stmt::NullStmtClass:
  case Stmt::OffsetOfExprClass:
  case Stmt::ParenExprClass:
  case Stmt::PredefinedExprClass:
  case Stmt::ReturnStmtClass:
  case Stmt::StringLiteralClass:
  case Stmt::SwitchStmtClass:
  case Stmt::UnaryExprOrTypeTraitExprClass:
  case Stmt::WhileStmtClass:
    return true;

  case Stmt::UnaryOperatorClass:
    switch (llvm::cast<clang::UnaryOperator>(statement).getOpcode())
    {
    case clang::UO_AddrOf:
    case clang::UO_Deref:
    case clang::UO_Extension:
    case clang::UO_LNot:
    case clang::UO_Minus:
    case clang::UO_Not:
    case clang::UO_Plus:
    case clang::UO_PostDec:
    case clang::UO_PostInc:
    case clang::UO_PreDec:
    case clang::UO_PreInc:
      return true;
    default:
      return false;
    }

  case Stmt::CStyleCastExprClass:
  case Stmt::ImplicitCastExprClass:
    switch (llvm::cast<clang::CastExpr>(statement).getCastKind())
    {
    case clang::CK_ArrayToPointerDecay:
    case clang::CK_BitCast:
    case clang::CK_BuiltinFnToFnPtr:
    case clang::CK_FloatingCast:
    case clang::CK_FloatingToBoolean:
    case clang::CK_FloatingToIntegral:
    case clang::CK_FunctionToPointerDecay:
    case clang::CK_IntegralCast:
    case clang::CK_IntegralToBoolean:
    case clang::CK_IntegralToFloating:
    case clang::CK_IntegralToPointer:
    case clang::CK_LValueToRValue:
    case clang::CK_NoOp:
    case clang::CK_NullToPointer:
    case clang::CK_PointerToBoolean:
    case clang::CK_PointerToIntegral:
    case clang::CK_ToVoid:
      return true;
    default:
      return false;
    }

  default:
    return false;
  }
}

/// A function without a body whose calls the front end answers by itself, and
/// rightly: a failed assertion, an assumption of the program's author, an input
bool is_answered(const clang::FunctionDecl &function)
{
  const llvm::StringRef name = function.getName();
  return name == "__assert" || name == "__ESBMC_assume" ||
         name == "__VERIFIER_assume" ||
         ((name.startswith("nondet_") ||
           name.startswith("__VERIFIER_nondet_")) &&
          function.getNumParams() == 0);
}

/// Whether a function of the program's own has an empty body and a name that
/// the front end gives a meaning. It does not see such a body, and does not
/// call it.
bool is_replaced(const clang::FunctionDecl &function)
{
  const clang::FunctionDecl *definition = function.getDefinition();
  if (!definition)
    return false;
  const auto *body =
    llvm::dyn_cast_or_null<clang::CompoundStmt>(definition->getBody());
  const llvm::StringRef name = function.getName();
  return body && body->body_empty() &&
         (function.getBuiltinID() || name.startswith("__") ||
          name.startswith("nondet_") || name == "assert" ||
          name == "reach_error" || name == "set_unexpected");
}

/// Goes through clang's tree for what is on none of the lists
class left_out_visitort : public clang::RecursiveASTVisitor<left_out_visitort>
{
public:
  left_out_visitort(
    const clang::ASTContext &context,
    std::vector<irep_idt> &functions,
    std::multimap<irep_idt, refusalt> &refusals,
    std::multimap<irep_idt, front_end_factst::undefined_uset> &undefined,
    std::multimap<std::string, layoutt> &layouts,
    std::set<std::string> &local_tags,
    std::map<irep_idt, global_declarationt> &globals,
    std::multimap<irep_idt, front_end_factst::jump_backt> &jumps_back)
    : context(context),
      sources(context.getSourceManager()),
      functions(functions),
      refusals(refusals),
      undefined(undefined),
      layouts(layouts),
      local_tags(local_tags),
      globals(globals),
      jumps_back(jumps_back)
  {
  }

  bool TraverseFunctionDecl(clang::FunctionDecl *function)
  {
    // One function can declare another in its body.
    const irep_idt outer = id;
    id = name(function);
    const bool go_on = RecursiveASTVisitor::TraverseFunctionDecl(function);
    if (function->isThisDeclarationADefinition())
    {
      find_jumps_back();
      find_hidden();
    }
    id = outer;
    return go_on;
  }

  // The two statements that a variable can be declared in
  bool TraverseCompoundStmt(clang::CompoundStmt *block)
  {
    return in_block(
      [&] { return RecursiveASTVisitor::TraverseCompoundStmt(block); });
  }

  bool TraverseForStmt(clang::ForStmt *loop)
  {
    return in_block([&] { return RecursiveASTVisitor::TraverseForStmt(loop); });
  }

  bool VisitLabelStmt(clang::LabelStmt *label)
  {
    labels[label->getDecl()] = ++position;
    return true;
  }

  bool VisitGotoStmt(clang::GotoStmt *jump)
  {
    jumps.push_back({jump, ++position});
    return true;
  }

  // A variable outside any function has its initial value for itself.
  bool TraverseVarDecl(clang::VarDecl *variable)
  {
    const irep_idt outer = id;
    if (id.empty())
      id = name(variable);
    const bool go_on = RecursiveASTVisitor::TraverseVarDecl(variable);
    id = outer;
    return go_on;
  }

  // No instruction comes from any other expression outside a function.
  bool TraverseStmt(clang::Stmt *statement, DataRecursionQueue *queue = nullptr)
  {
    return id.empty() || RecursiveASTVisitor::TraverseStmt(statement, queue);
  }

  bool TraverseStaticAssertDecl(clang::StaticAssertDecl *)
  {
    return true;
  }

  bool VisitFunctionDecl(clang::FunctionDecl *function)
  {
    if (!function->isThisDeclarationADefinition())
      return true;
    if (sources.isWrittenInMainFile(
          sources.getExpansionLoc(function->getLocation())))
      functions.push_back(id);
    const clang::FunctionDecl &latest = *function->getMostRecentDecl();
    const irep_idt own = id;
    if (
      latest.hasAttr<clang::ConstructorAttr>() ||
      latest.hasAttr<clang::DestructorAttr>())
      id = ""; // it runs without a call
    attributes(latest, function->getLocation());
    id = own;
    return true;
  }

  bool VisitVarDecl(clang::VarDecl *variable)
  {
    if (variable->hasGlobalStorage())
      globals[name(variable)] = {
        variable->getType().isConstant(context),
        variable->isStaticLocal() ? id : irep_idt()};
    if (variable->getTLSKind() != clang::VarDecl::TLS_None)
      refuse(
        {constructt::attribute, "a variable that each thread has for itself"},
        variable->getLocation());
    // An array whose size is computed here is another one after a jump back.
    if (
      variable->isLocalVarDecl() && variable->hasLocalStorage() &&
      !context.getAsVariableArrayType(variable->getType()))
      variables.push_back({variable, ++position, blocks.back()});
    return true;
  }

  bool VisitDecl(clang::Decl *declaration)
  {
    // The attributes of these two are looked at where they are used.
    const auto *variable = llvm::dyn_cast<clang::VarDecl>(declaration);
    if (
      !llvm::isa<clang::FunctionDecl>(declaration) &&
      !(variable && variable->hasGlobalStorage()))
      attributes(*declaration, declaration->getLocation());

    const clang::FunctionDecl *function = function_of(*declaration);
    if (function && function->isThisDeclarationADefinition())
    {
      if (variable && variable->hasLocalStorage())
        own_names.insert(variable->getName().str());
      else if (
        variable || llvm::isa<
                      clang::EnumConstantDecl,
                      clang::FunctionDecl,
                      clang::TypedefNameDecl>(declaration))
        other_names.push_back(llvm::cast<clang::NamedDecl>(declaration));
    }
    return true;
  }

  bool VisitDeclRefExpr(clang::DeclRefExpr *use)
  {
    const clang::ValueDecl *used = use->getDecl();
    const auto *variable = llvm::dyn_cast<clang::VarDecl>(used);
    if (variable && variable->hasGlobalStorage())
      attributes(*variable->getMostRecentDecl(), use->getLocation());
    const auto *function = llvm::dyn_cast<clang::FunctionDecl>(used);
    if (!function)
      return true;
    const std::string name = function->getName().str();
    if (is_replaced(*function))
      refuse(
        {constructt::undefined_function, name + "() has an empty body"},
        use->getLocation());
    if (function->hasBody())
      return true;
    attributes(*function->getMostRecentDecl(), use->getLocation());
    if (name == runtime::annotation_name)
      annotated = true;
    else if (
      !is_answered(*function) && name != runtime::exit_name &&
      !runtime::function(name))
    {
      const refusedt r = undefined_function(name);
      undefined.emplace(
        id,
        front_end_factst::undefined_uset{
          this->name(function),
          {r.construct, r.detail, location(use->getLocation())}});
    }
    return true;
  }

  bool VisitRecordDecl(clang::RecordDecl *record)
  {
    if (!record->isCompleteDefinition() || record->isInvalidDecl())
      return true;
    const clang::ASTRecordLayout &clangs = context.getASTRecordLayout(record);
    layoutt layout = {
      clangs.getSize().getQuantity(),
      clangs.getAlignment().getQuantity(),
      {},
      record->getName().str(),
      {}};
    if (function_of(*record))
    {
      local_tags.insert(layout.tag);
      layout.tag.clear();
    }
    for (const clang::FieldDecl *field : record->fields())
    {
      layout.offsets.push_back(
        field->isBitField()
          ? BigInt(-1)
          : BigInt(clangs.getFieldOffset(field->getFieldIndex())));
      layout.names.push_back(field->getName().str());
    }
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

  bool VisitStmt(clang::Stmt *statement)
  {
    if (
      const auto *attributed = llvm::dyn_cast<clang::AttributedStmt>(statement))
      attributes(attributed->getAttrs(), nullptr, attributed->getBeginLoc());
    if (is_kept(*statement))
      return true;
    std::string name = statement->getStmtClassName();
    if (const auto *unary = llvm::dyn_cast<clang::UnaryOperator>(statement))
      name += " " + unary->getOpcodeStr(unary->getOpcode()).str();
    if (const auto *cast = llvm::dyn_cast<clang::CastExpr>(statement))
      name += std::string(" of kind ") + cast->getCastKindName();
    refuse(
      {constructt::statement, "clang's " + name}, statement->getBeginLoc());
    return true;
  }

  bool VisitExpr(clang::Expr *e)
  {
    if (!is_kept(e->getType()))
      refuse(
        {constructt::qualifier,
         "a qualifier of a type but const, volatile and restrict"},
        e->getBeginLoc());
    return true;
  }

  bool VisitAttributedTypeLoc(clang::AttributedTypeLoc type)
  {
    refuse(
      {constructt::attribute, "an attribute of a type"}, type.getBeginLoc());
    return true;
  }

  // The front end forgets that a structure is constant, and this one has no
  // name to ask clang's tree for.
  bool VisitCompoundLiteralExpr(clang::CompoundLiteralExpr *literal)
  {
    const clang::QualType type = literal->getType();
    if (
      literal->isFileScope() && type.isConstant(context) &&
      context.getBaseElementType(type)->isRecordType())
      refuse(
        {constructt::structure, "a constant structure without a name"},
        literal->getBeginLoc());
    return true;
  }

  // Where a bit-field lies in its unit is lost in the GOTO program.
  bool VisitMemberExpr(clang::MemberExpr *member)
  {
    const auto *field =
      llvm::dyn_cast<clang::FieldDecl>(member->getMemberDecl());
    if (field && field->isBitField())
      refuse({constructt::bit_field, "a bit-field"}, member->getMemberLoc());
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
            {constructt::bit_field, "an initial value for a bit-field"},
            list->getBeginLoc());
          break;
        }
    return true;
  }

private:
  const clang::ASTContext &context;
  const clang::SourceManager &sources;
  std::vector<irep_idt> &functions;
  std::multimap<irep_idt, refusalt> &refusals;
  std::multimap<irep_idt, front_end_factst::undefined_uset> &undefined;
  std::multimap<std::string, layoutt> &layouts;
  std::set<std::string> &local_tags;
  std::map<irep_idt, global_declarationt> &globals;
  std::multimap<irep_idt, front_end_factst::jump_backt> &jumps_back;
  /// The function, or the variable outside one, that is gone through, or empty
  irep_idt id;

  // Of the function that is gone through, in the order of its text
  struct blockt
  {
    unsigned first, last;
  };
  struct variablet
  {
    const clang::VarDecl *variable;
    unsigned position;
    std::shared_ptr<blockt> block;
  };
  struct jumpt
  {
    const clang::GotoStmt *jump;
    unsigned position;
  };
  unsigned position = 0;
  std::vector<std::shared_ptr<blockt>> blocks;
  std::vector<variablet> variables;
  std::vector<jumpt> jumps;
  std::map<const clang::LabelDecl *, unsigned> labels;
  bool annotated = false;
  std::set<std::string> own_names; // of the variables of each call
  std::vector<const clang::NamedDecl *> other_names;

  template <typename traverset>
  bool in_block(const traverset &traverse)
  {
    blocks.push_back(std::make_shared<blockt>(blockt{++position, 0}));
    const bool go_on = traverse();
    blocks.back()->last = ++position;
    blocks.pop_back();
    return go_on;
  }

  // C17 6.2.4p6: a variable lives until its block ends, wherever in the block
  // it is declared.
  void find_jumps_back()
  {
    for (const jumpt &jump : jumps)
      for (const variablet &variable : variables)
      {
        const unsigned label = labels.at(jump.jump->getLabel());
        if (
          variable.block->first < label && label < variable.position &&
          variable.position < jump.position &&
          jump.position < variable.block->last)
          jumps_back.emplace(
            id,
            front_end_factst::jump_backt{
              name(variable.variable), location(jump.jump->getGotoLoc())});
      }
    variables.clear();
    jumps.clear();
    labels.clear();
  }

  // An annotation gets the variables that the program shows at its place. The
  // program does not show that another name hides one of them.
  void find_hidden()
  {
    for (const clang::NamedDecl *other : other_names)
      if (annotated && own_names.count(other->getName().str()))
        refuse(
          {constructt::annotation,
           "a function with an annotation, where " + other->getName().str() +
             " is a variable and also something else"},
          other->getLocation());
    annotated = false;
    own_names.clear();
    other_names.clear();
  }

  /// The function that @p declaration is in, or null. For clang, what a block
  /// declares as extern belongs to the file.
  static const clang::FunctionDecl *function_of(const clang::Decl &declaration)
  {
    const clang::DeclContext *in = declaration.getLexicalDeclContext();
    while (in && !in->isFunctionOrMethod())
      in = in->getLexicalParent();
    return llvm::dyn_cast_or_null<clang::FunctionDecl>(in);
  }

  /// The front end's name for a function or a variable
  static irep_idt name(const clang::Decl *declaration)
  {
    llvm::SmallString<128> usr;
    clang::index::generateUSRForDecl(declaration, usr);
    std::string id = usr.str().str();
    const auto *variable = llvm::dyn_cast<clang::VarDecl>(declaration);
    if (
      variable && variable->isLocalVarDecl() &&
      !variable->hasExternalStorage() && variable->getLocation().isMacroID())
      id += "_m" + std::to_string(variable->getLocation().getRawEncoding());
    return id;
  }

  void attributes(const clang::Decl &of, clang::SourceLocation where)
  {
    if (of.hasAttrs())
      attributes(of.getAttrs(), &of, where);
  }

  void attributes(
    llvm::ArrayRef<const clang::Attr *> all,
    const clang::Decl *of,
    clang::SourceLocation where)
  {
    for (const clang::Attr *attribute : all)
      if (!is_kept(*attribute, of))
        refuse(
          {constructt::attribute,
           std::string("the attribute ") + attribute->getSpelling()},
          where);
  }

  locationt location(clang::SourceLocation where) const
  {
    const clang::PresumedLoc at = sources.getPresumedLoc(where);
    locationt location;
    if (at.isValid())
    {
      location.set_file(at.getFilename());
      location.set_line(at.getLine());
    }
    return location;
  }

  void refuse(const refusedt &refused, clang::SourceLocation where)
  {
    refusals.emplace(
      id, refusalt{refused.construct, refused.detail, location(where)});
  }
};
} // namespace

bool c2gil_languaget::parse(const std::string &path)
{
  if (clang_c_languaget::parse(path))
    return true;
  left_out_visitort(
    AST->getASTContext(),
    functions,
    refusals,
    undefined,
    layouts,
    local_tags,
    globals,
    jumps_back)
    .TraverseDecl(AST->getASTContext().getTranslationUnitDecl());
  return false;
}

bool c2gil_languaget::final(contextt &context)
{
  if (config.options.get_bool_option(all_functions))
  {
    symbolt start;
    start.name = "start'"; // no name of C
    start.id = "c2gil::start'";
    start.set_type(code_type2tc(
      std::vector<type2tc>(),
      get_empty_type(),
      std::vector<irep_idt>(),
      false));
    start.set_value(code_blockt());
    config.main = start.name.as_string();
    if (context.move(start))
      throw std::logic_error("two functions to begin with");
  }
  return clang_c_languaget::final(context);
}

front_end_factst c2gil_languaget::facts(const contextt &context) const
{
  front_end_factst facts;
  facts.functions = functions;
  facts.left_out = refusals;
  facts.undefined = undefined;
  facts.globals = globals;
  facts.jumps_back = jumps_back;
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
    const bool placed =
      first != last && std::all_of(first, last, [&](const auto &layout) {
        return same(layout.second, declared, ns);
      });
    if (!placed)
      facts.misplaced.insert(declared.tag());

    // Its members but the padding are the C compiler's, in the same order.
    const std::string kind = type.is_union() ? "union " : "struct ";
    for (auto it = first; it != last; ++it)
      if (
        !it->second.tag.empty() &&
        declared.tag().as_string() == kind + it->second.tag)
      {
        facts.structures.push_back(structure(
          declared, it->second, placed && !local_tags.count(it->second.tag)));
        break;
      }
  });
  return facts;
}

languaget *new_c2gil_language()
{
  return new c2gil_languaget();
}

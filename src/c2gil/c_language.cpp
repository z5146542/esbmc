#include <util/base/compiler_defs.h>
CC_DIAGNOSTIC_PUSH()
CC_DIAGNOSTIC_IGNORE_LLVM_CHECKS()
#include <clang/AST/RecursiveASTVisitor.h>
#include <clang/Basic/Builtins.h>
#include <clang/Frontend/ASTUnit.h>
#include <clang/Index/USRGeneration.h>
CC_DIAGNOSTIC_POP()

#include <c2gil/c_language.h>

namespace
{
class left_out_visitort : public clang::RecursiveASTVisitor<left_out_visitort>
{
public:
  left_out_visitort(
    const clang::SourceManager &sources,
    std::multimap<irep_idt, refusalt> &refusals)
    : sources(sources), refusals(refusals)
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
  const clang::SourceManager &sources;
  std::multimap<irep_idt, refusalt> &refusals;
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
  left_out_visitort(AST->getSourceManager(), refusals)
    .TraverseDecl(AST->getASTContext().getTranslationUnitDecl());
  return false;
}

languaget *new_c2gil_language()
{
  return new c2gil_languaget();
}

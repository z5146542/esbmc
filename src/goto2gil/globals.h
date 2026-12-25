#ifndef ESBMC_GOTO2GIL_GLOBALS_H
#define ESBMC_GOTO2GIL_GLOBALS_H

#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

/// What a declaration says of a variable that is not a function's own, and the
/// program does not show
struct global_declarationt
{
  bool constant;
  /// The function that has it as a static variable, or an empty name
  irep_idt function;
};

/// The objects that live as long as the program: its global and static
/// variables and its string literals. Only those that main() can reach are
/// here, through calls and through the initial values of others.
class globalst
{
public:
  struct objectt
  {
    /// The variable, or an empty name for a string literal
    irep_idt variable;
    /// The name that no other object has, of its block of memory
    std::string name;
    type2tc type;
    /// Whether the program can only read it, if that is known
    std::optional<bool> constant;
    /// The function that has it as a static variable, or an empty name
    irep_idt function;
    expr2tc value;
    /// The instruction that sets the variable, or that has the literal
    const goto_programt::instructiont *instruction;
  };

  /// @p reached are the functions that main() can reach
  globalst(
    const goto_functionst &functions,
    const std::vector<irep_idt> &reached,
    const std::map<irep_idt, global_declarationt> &declarations,
    const namespacet &ns);

  const std::vector<objectt> &all() const
  {
    return objects;
  }

  /// The object of a variable, or null if it is none of these or the program
  /// does not define it
  const objectt *find(const irep_idt &variable) const;

  /// The object of a string literal. Two literals with the same elements are
  /// one object, as clang has it.
  const objectt &find(const constant_string2t &literal) const;

private:
  using keyt = std::pair<type2tc, irep_idt>;

  const std::map<irep_idt, global_declarationt> &declarations;
  const namespacet &ns;
  std::vector<objectt> objects;
  std::map<irep_idt, std::size_t> variables;
  std::map<keyt, std::size_t> literals;
  std::set<std::string> used;
  /// The instructions that run before main(), by the variable they set
  std::map<irep_idt, const goto_programt::instructiont *> initial;

  void collect(const expr2tc &e, const goto_programt::instructiont &in);
};

#endif

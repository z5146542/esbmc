#ifndef ESBMC_GOTO2GIL_GLOBALS_H
#define ESBMC_GOTO2GIL_GLOBALS_H

#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

/// The objects that live as long as the program: its global and static
/// variables. Only those that main() can reach are here, through calls and
/// through the initial values of others.
class globalst
{
public:
  struct objectt
  {
    irep_idt variable;
    /// The name that no other object has, of its block of memory
    std::string name;
    type2tc type;
    /// Whether the program can only read it, if that is known
    std::optional<bool> constant;
    expr2tc value;
    /// The instruction that sets the variable
    const goto_programt::instructiont *instruction;
  };

  /// @p reached are the functions that main() can reach, and @p constant says
  /// of each variable whether it is.
  globalst(
    const goto_functionst &functions,
    const std::vector<irep_idt> &reached,
    const std::map<irep_idt, bool> &constant,
    const namespacet &ns);

  const std::vector<objectt> &all() const
  {
    return objects;
  }

  /// The object of a variable, or null if it is none of these or the program
  /// does not define it
  const objectt *find(const irep_idt &variable) const;

private:
  const std::map<irep_idt, bool> &constant;
  const namespacet &ns;
  std::vector<objectt> objects;
  std::map<irep_idt, std::size_t> variables;
  std::set<std::string> used;
  /// The instructions that run before main(), by the variable they set
  std::map<irep_idt, const goto_programt::instructiont *> initial;

  void collect(const expr2tc &e);
};

#endif

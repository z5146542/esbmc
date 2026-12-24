#ifndef ESBMC_GOTO2GIL_LOCALS_H
#define ESBMC_GOTO2GIL_LOCALS_H

#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>

#include <map>
#include <set>
#include <vector>

/// The local variables and parameters of a function whose address it takes, and
/// its arrays, structures and unions. Each has a block of memory, and the
/// others are GIL variables.
class localst
{
public:
  /// Refuses an instruction before which the block of a variable of the
  /// program's is there on one way to it and not on another.
  localst(
    const namespacet &ns,
    const goto_functiont &function,
    std::vector<refusalt> &refusals);

  bool in_memory(const irep_idt &variable) const
  {
    return taken.count(variable);
  }

  /// The variables whose blocks are there before @p instruction, other than
  /// parameters. One of absent() can be missing.
  const std::set<irep_idt> &
  live_at(const goto_programt::instructiont &instruction) const;

  /// The front end's own variables that are declared on one way to an
  /// instruction and not on another. It declares the structure that a call
  /// returns inside one side of &&, and ends its scope after both.
  const std::set<irep_idt> &absent() const
  {
    return sometimes;
  }

private:
  std::set<irep_idt> taken, sometimes;
  std::map<const goto_programt::instructiont *, std::set<irep_idt>> live;

  void find_taken(const expr2tc &e);
  void find_live(const goto_programt &body, std::vector<refusalt> &refusals);
};

#endif

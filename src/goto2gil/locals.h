#ifndef ESBMC_GOTO2GIL_LOCALS_H
#define ESBMC_GOTO2GIL_LOCALS_H

#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>

#include <map>
#include <set>
#include <vector>

/// The local variables and parameters of a function whose address it takes, and
/// its local arrays. Each has a block of memory, and the others are GIL
/// variables.
class localst
{
public:
  /// Refuses an instruction before which a variable's block is there on one way
  /// to it and not on another.
  localst(const goto_functiont &function, std::vector<refusalt> &refusals);

  bool in_memory(const irep_idt &variable) const
  {
    return taken.count(variable);
  }

  /// The variables whose blocks are there before @p instruction, other than
  /// parameters
  const std::set<irep_idt> &
  live_at(const goto_programt::instructiont &instruction) const;

private:
  std::set<irep_idt> taken;
  std::map<const goto_programt::instructiont *, std::set<irep_idt>> live;

  void find_taken(const expr2tc &e);
  void find_live(const goto_programt &body, std::vector<refusalt> &refusals);
};

#endif

#ifndef ESBMC_GOTO2GIL_CHECK_H
#define ESBMC_GOTO2GIL_CHECK_H

#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <set>
#include <vector>

/// The functions with a body that main() can reach through calls, main() first.
/// Adds to @p refusals what no expression shows by itself: a call that nothing
/// answers, main() with parameters, a function that takes a varying number of
/// arguments. A construct inside a function is refused by its translation.
std::vector<irep_idt> functions_to_translate(
  const goto_functionst &functions,
  const namespacet &ns,
  std::vector<refusalt> &refusals);

/// Refuses what depends on the layout of a type in @p misplaced: an object of
/// it, its size, and a step of a pointer to it.
void check_layouts(
  const goto_programt::instructiont &instruction,
  const std::set<irep_idt> &misplaced,
  const namespacet &ns,
  std::vector<refusalt> &refusals);

#endif

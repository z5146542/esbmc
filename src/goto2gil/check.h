#ifndef ESBMC_GOTO2GIL_CHECK_H
#define ESBMC_GOTO2GIL_CHECK_H

#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <vector>

/// The functions with a body that main() can reach through calls, main() first.
/// Adds to @p refusals what no expression shows by itself: a call that nothing
/// answers, main() with parameters, a function that takes a varying number of
/// arguments. A construct inside a function is refused by its translation.
std::vector<irep_idt> functions_to_translate(
  const goto_functionst &functions,
  const namespacet &ns,
  std::vector<refusalt> &refusals);

#endif

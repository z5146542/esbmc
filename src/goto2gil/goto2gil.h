#ifndef ESBMC_GOTO2GIL_GOTO2GIL_H
#define ESBMC_GOTO2GIL_GOTO2GIL_H

#include <goto2gil/gil.h>
#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <map>

/// Translates a GOTO program of CHERI C, compiled for pure capabilities, to
/// GIL. The program calls the procedures of a runtime, .gil files that it
/// imports, for everything that touches a value or the memory.
///
/// The whole program is translated before any of it is printed. If a function
/// that main() reaches has a construct without a translation, there is no
/// program but a goto2gil_unsupported with every such place.
class goto2gilt
{
public:
  goto2gilt(const namespacet &ns, const goto_functionst &functions);

  /// @p left_out has what a front end found by itself and left out of the GOTO
  /// program, by the function that has it.
  gil::programt
  translate(const std::multimap<irep_idt, refusalt> &left_out = {}) const;

private:
  const namespacet &ns;
  const goto_functionst &functions;
};

#endif

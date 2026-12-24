#ifndef ESBMC_GOTO2GIL_GOTO2GIL_H
#define ESBMC_GOTO2GIL_GOTO2GIL_H

#include <goto2gil/gil.h>
#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <map>
#include <set>

/// What a front end knows and the GOTO program does not show
struct front_end_factst
{
  /// What it left out of the program, by the function that has it, or by the
  /// variable that has it in its initial value
  std::multimap<irep_idt, refusalt> left_out;
  /// The structures and unions, by name, whose members the program puts
  /// elsewhere than the C compiler does
  std::set<irep_idt> misplaced;
  /// The variables that are not a function's own, and whether each is
  /// constant. The program does not say it of a structure.
  std::map<irep_idt, bool> globals;
  /// A jump back over the declaration of a variable, inside its block
  struct jump_backt
  {
    irep_idt variable;
    locationt location;
  };
  /// The jumps back, by the function that has them. The variable is the same
  /// one after the jump, and the program ends it and makes another.
  std::multimap<irep_idt, jump_backt> jumps_back;
};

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

  gil::programt translate(const front_end_factst &facts = {}) const;

private:
  const namespacet &ns;
  const goto_functionst &functions;
};

#endif

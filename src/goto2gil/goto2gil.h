#ifndef ESBMC_GOTO2GIL_GOTO2GIL_H
#define ESBMC_GOTO2GIL_GOTO2GIL_H

#include <goto2gil/gil.h>
#include <goto2gil/globals.h>
#include <goto2gil/names.h>
#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <map>
#include <set>
#include <vector>

/// What a front end knows and the GOTO program does not show
struct front_end_factst
{
  /// The functions with a body that the file itself defines, in its order
  std::vector<irep_idt> functions;
  /// What it left out of the program, by the function that has it, or by the
  /// variable that has it in its initial value, or by an empty name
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
class goto2gilt
{
public:
  goto2gilt(const namespacet &ns, const goto_functionst &functions);

  /// What main() reaches, to be run. If any of it has a construct without a
  /// translation, there is no program but a goto2gil_unsupported with every
  /// such place.
  gil::programt translate(const front_end_factst &facts = {}) const;

  /// Every function of the file and what they reach, for proofs of one function
  /// at a time. No procedure sets the global objects and calls main(): what
  /// they hold is for a specification to say. A function that has a construct
  /// without a translation becomes a procedure that fails, and says why in @p
  /// refused. Only what is outside every function is a goto2gil_unsupported.
  gil::programt translate_all(
    const front_end_factst &facts,
    std::vector<refusalt> &refused) const;

private:
  const namespacet &ns;
  const goto_functionst &functions;

  /// Adds to @p refusals what is refused outside every function
  gil::programt header(
    const globalst &globals,
    const front_end_factst &facts,
    std::vector<refusalt> &refusals) const;

  /// Adds to @p refusals what is refused in the function @p id. The name and
  /// the parameters of the procedure are right all the same.
  gil::proct procedure(
    const irep_idt &id,
    const front_end_factst &facts,
    const globalst &globals,
    procedure_namest &procedures,
    std::vector<refusalt> &refusals) const;
};

#endif

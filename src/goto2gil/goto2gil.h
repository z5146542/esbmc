#ifndef ESBMC_GOTO2GIL_GOTO2GIL_H
#define ESBMC_GOTO2GIL_GOTO2GIL_H

#include <goto2gil/gil.h>
#include <goto2gil/globals.h>
#include <goto2gil/names.h>
#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

/// What a front end knows and the GOTO program does not show
struct front_end_factst
{
  /// The functions with a body that the file itself defines, in its order
  std::vector<irep_idt> functions;
  /// What it left out of the program, by the function that has it, or by the
  /// variable that has it in its initial value, or by an empty name
  std::multimap<irep_idt, refusalt> left_out;
  /// A use of a function without a body that the runtime does not have either
  struct undefined_uset
  {
    irep_idt callee;
    refusalt refusal;
  };
  /// These uses, by the function or the variable that has them. The front end
  /// answers some of them by itself.
  std::multimap<irep_idt, undefined_uset> undefined;
  struct structuret
  {
    /// The program's name for it, and C's
    irep_idt id;
    std::string tag;
    bool is_union;
    /// Whether the program lays it out as the C compiler does, and no function
    /// has a type of its own with the tag. The rest is not known otherwise.
    bool known;
    BigInt size, align;
    struct fieldt
    {
      std::string name; // empty for an anonymous structure or union
      /// In bytes, and none for a bit-field
      std::optional<BigInt> offset;
      type2tc type;
    };
    std::vector<fieldt> fields;
  };
  /// The structures and unions with a tag that are declared outside functions
  std::vector<structuret> structures;
  /// The structures and unions, by name, whose members the program puts
  /// elsewhere than the C compiler does
  std::set<irep_idt> misplaced;
  /// The variables that are not a function's own
  std::map<irep_idt, global_declarationt> globals;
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

/// A translated program, and what of the C program became what
struct translationt
{
  struct functiont
  {
    irep_idt id;
    /// The procedure, and its variables that hold the arguments
    std::string procedure;
    std::vector<std::string> parameters;
    /// It has a construct without a translation, and its procedure only fails
    bool refused = false;
    /// It has no body, and so no procedure
    bool declared = false;
    /// The variables that some annotation can name, each with its GIL variable
    std::vector<std::pair<irep_idt, std::string>> variables = {};
  };

  gil::programt program;
  std::vector<functiont> functions;
  globalst globals;
  /// What is refused in the functions that only fail
  std::vector<refusalt> refused;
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
  translationt translate(const front_end_factst &facts) const;

  /// Every function of the file and what they reach, for proofs of one function
  /// at a time. No procedure sets the global objects and calls main(): what
  /// they hold is for a specification to say. A function that has a construct
  /// without a translation becomes a procedure that fails, and says why. Only
  /// what is outside every function is a goto2gil_unsupported. A call of a
  /// function that is only declared is kept, for its specification.
  translationt translate_all(const front_end_factst &facts) const;

private:
  const namespacet &ns;
  const goto_functionst &functions;

  /// Adds to @p refusals what is refused outside every function
  gil::programt header(
    const globalst &globals,
    const front_end_factst &facts,
    std::vector<refusalt> &refusals) const;

  /// Adds to @p refusals what is refused in the function @p id. The name and
  /// the parameters of the procedure are right all the same, and @p translated
  /// has them. Without @p declared, a call of a function that is only declared
  /// is refused.
  gil::proct procedure(
    const irep_idt &id,
    const front_end_factst &facts,
    bool declared,
    const globalst &globals,
    procedure_namest &procedures,
    translationt::functiont &translated,
    std::vector<refusalt> &refusals) const;
};

#endif

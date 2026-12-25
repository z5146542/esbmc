#ifndef ESBMC_GOTO2GIL_TRANSLATE_H
#define ESBMC_GOTO2GIL_TRANSLATE_H

#include <goto2gil/gil.h>
#include <goto2gil/globals.h>
#include <goto2gil/locals.h>
#include <goto2gil/names.h>
#include <goto2gil/refusal.h>
#include <goto2gil/runtime.h>
#include <goto2gil/types.h>
#include <goto-programs/goto_functions.h>

#include <map>
#include <vector>

/// The translation of one function. An expression becomes commands, appended to
/// the procedure, and a GIL expression that has its value after them.
///
/// The value of an integer is {{ type, number }}, that of a boolean is an
/// int's, 0 or 1, and a pointer is a capability of the memory.
class procedure_translatort
{
public:
  procedure_translatort(
    const namespacet &ns,
    const goto_functionst &functions,
    const irep_idt &function,
    procedure_namest &procedures,
    const globalst &globals,
    std::vector<refusalt> &refusals);

  /// The procedure. What has no translation is added to the refusals, and the
  /// procedure is then not to be used.
  gil::proct translate();

  /// The procedure that a run of a program with global objects begins with,
  /// from the front end's function that sets them: it makes them, gives each
  /// its initial value and calls @p main.
  gil::proct start(const irep_idt &main);

  bool in_memory(const irep_idt &variable) const
  {
    return locals.in_memory(variable);
  }

  /// The variables that some annotation can name, each with its GIL variable
  const std::vector<std::pair<irep_idt, std::string>> &named() const
  {
    return annotated;
  }

private:
  using instructiont = goto_programt::instructiont;

  // Where a value can be put: a GIL variable, or an address in memory
  struct placet
  {
    bool in_memory;
    gil::exprt where;
    type2tc type;
  };

  const namespacet &ns;
  const goto_functionst &functions;
  const goto_functiont &function;
  procedure_namest &procedures;
  const globalst &globals;
  std::vector<refusalt> &refusals;
  localst locals;
  local_namest names;
  gil::proct proc;

  std::vector<std::string> pending_labels;
  unsigned line = 0;

  /// The jumps back to an instruction, in the order of the text. Each closes a
  /// loop that begins there, the last one the outermost, and each loop has a
  /// label of its own.
  struct loopt
  {
    const instructiont *jump;
    std::string label;
  };
  std::map<const instructiont *, std::vector<loopt>> loops;

  /// The commands that the annotations have become, by instruction
  std::map<const instructiont *, std::size_t> annotations;
  std::vector<std::pair<irep_idt, std::string>> annotated;

  template <typename F>
  void refusing_at(const locationt &location, F &&translate);

  // Commands
  gil::commandt &add(gil::commandt::kindt kind);
  void assign(const std::string &target, const gil::exprt &value);
  gil::exprt
  call(const runtime_proct &callee, const std::vector<gil::exprt> &arguments);
  void branch(
    const gil::exprt &condition,
    const std::string &if_true,
    const std::string &if_false);
  void jump(const std::string &label);
  /// The next command gets @p label
  void put_label(const std::string &label);
  /// The labels of @p target, a target of a jump
  void put_labels(const instructiont &target);
  /// The label that the jump @p jump goes to
  std::string label_of_target(const instructiont &jump);
  /// A block for a local variable, which the GIL variable then points to
  void allocate(const std::string &variable, const gil::exprt &size);
  void allocate(const std::string &variable, const type2tc &type);
  /// The size of an object of @p type, for the runtime
  gil::exprt bytes(const type2tc &type);
  void release(const irep_idt &variable);

  // expressions.cpp
  gil::exprt value(const expr2tc &e);
  /// The value of a condition, as a GIL boolean
  gil::exprt truth(const expr2tc &e);
  placet place(const expr2tc &e);
  /// Where @p of is, which must be in memory
  gil::exprt address(const placet &of);
  gil::exprt read(const placet &from);
  void write(const placet &to, const gil::exprt &value);
  /// Gives @p to, of any type, the value of @p e. If @p zeroed, every byte
  /// there is zero already.
  void store(const placet &to, const expr2tc &e, bool zeroed = false);
  placet global(const globalst::objectt &object);
  /// The address of an object with the value of @p e, a structure or a union
  gil::exprt object(const expr2tc &e);
  void copy(const gil::exprt &to, const gil::exprt &from, const type2tc &type);
  placet member(const placet &of, const irep_idt &name);
  gil::exprt
  convert(const gil::exprt &v, const type2tc &from, const type2tc &to);
  gil::exprt
  convert(const gil::exprt &v, const c_typet &from, const c_typet &to);
  gil::exprt null();
  gil::exprt variable(const symbol2t &symbol);
  gil::exprt operation(const expr2tc &e, bool compound);
  /// @p from less @p operand, both of @p type
  gil::exprt
  subtracted(const BigInt &from, const expr2tc &operand, const type2tc &type);
  gil::exprt sized(const gil::exprt &pointer, const BigInt &pointee_size);
  gil::exprt moved(const expr2tc &pointer, const expr2tc &index, bool forward);
  gil::exprt fits(const overflow2t &product);
  gil::exprt both(const expr2tc &first, const expr2tc &second, bool all);
  gil::exprt either(const if2t &choice);
  gil::exprt result(const expr2tc &operand);
  gil::exprt input(const type2tc &type);

  // instructions.cpp
  void translate(const instructiont &i, const instructiont *next);
  void parameters();
  void assignment(const code_assign2t &assign);
  void function_call(const code_function_call2t &call);
  void runtime_call(
    const runtime_proct &callee,
    const code_function_call2t &call,
    std::vector<gil::exprt> arguments);
  void statement(const expr2tc &code);

  // annotations.cpp
  void find_loops();
  /// "__builtin_annot"(text, file and line, the variables visible there, the
  /// loop that follows), a call that no procedure answers: Gillian replaces it
  void annotation(const instructiont &i);
  /// {{ name in C, GIL variable, "value" or "block" }} of each variable
  gil::exprt visible(const instructiont &at);
  /// Tells each annotation of the loop that follows it in its block, with no
  /// branch and no place to jump to between: {{ label, the variables visible at
  /// the loop's start, those of them that the loop assigns }}
  void finish_annotations();
  gil::exprt loop(const instructiont &head);
};

#endif

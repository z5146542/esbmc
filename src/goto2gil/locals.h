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

  /// Whether the block of @p variable is there before @p instruction. The
  /// variable is no parameter. One of absent() can be missing.
  bool has_block(
    const irep_idt &variable,
    const goto_programt::instructiont &instruction) const
  {
    return in_memory(variable) && live_at(instruction).count(variable);
  }

  /// The variables whose blocks are there before @p instruction
  std::vector<irep_idt>
  blocks_at(const goto_programt::instructiont &instruction) const;

  /// In a function with an annotation, the variables and parameters that a name
  /// in C means at @p instruction, in the order of their declarations. One that
  /// an inner variable hides is not there. What hides it can also be a static
  /// variable or a constant, and the program does not show that.
  std::vector<irep_idt>
  visible_at(const goto_programt::instructiont &instruction) const;

  /// The front end's own variables that are declared on one way to an
  /// instruction and not on another. It declares the structure that a call
  /// returns inside one side of &&, and ends its scope after both.
  const std::set<irep_idt> &absent() const
  {
    return sometimes;
  }

  /// In a function with an annotation, whether each of @p variables is still in
  /// scope at @p instruction
  bool in_scope(
    const std::vector<irep_idt> &variables,
    const goto_programt::instructiont &instruction) const;

private:
  const namespacet &ns;
  bool annotated = false;
  std::set<irep_idt> taken, sometimes;
  /// The parameters, and the variables in the order of the text
  std::vector<irep_idt> parameters, declared;
  /// The variables in scope before each instruction, if is_followed(), other
  /// than parameters
  std::map<const goto_programt::instructiont *, std::set<irep_idt>> live;

  const std::set<irep_idt> &
  live_at(const goto_programt::instructiont &instruction) const;

  void find_taken(const expr2tc &e);
  /// Whether find_live() is to say where the variable is in scope: for its
  /// block, or because an annotation can name it
  bool is_followed(const irep_idt &variable) const;
  void find_live(const goto_programt &body, std::vector<refusalt> &refusals);
};

#endif

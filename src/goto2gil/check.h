#ifndef ESBMC_GOTO2GIL_CHECK_H
#define ESBMC_GOTO2GIL_CHECK_H

#include <goto2gil/goto2gil.h>
#include <goto2gil/refusal.h>
#include <goto-programs/goto_functions.h>
#include <util/symtab/namespace.h>

#include <set>
#include <vector>

bool has_body(const goto_functionst &functions, const irep_idt &id);

/// The functions that @p id calls and that have neither a body nor a procedure
/// of the runtime, one for each call
std::vector<irep_idt> declared_functions_called(
  const irep_idt &id,
  const goto_functionst &functions,
  const namespacet &ns);

/// Whether @p instruction is __builtin_annot("TEXT"), a text for Gillian
bool is_annotation(const goto_programt::instructiont &instruction);

/// @p roots, which have a body each, and after them the functions with a body
/// that they can reach through calls
std::vector<irep_idt> functions_reached(
  const goto_functionst &functions,
  const std::vector<irep_idt> &roots);

/// Refuses what no expression of the function @p id shows by itself: that it
/// takes a varying number of arguments, and a call that nothing answers. Any
/// other construct is refused by the translation. If @p declared, a function
/// that is only declared can be called; that the front end has kept every call
/// of it is known from the uses in @p facts.
void check_calls(
  const irep_idt &id,
  const goto_functionst &functions,
  const front_end_factst &facts,
  bool declared,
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

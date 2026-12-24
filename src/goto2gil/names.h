#ifndef ESBMC_GOTO2GIL_NAMES_H
#define ESBMC_GOTO2GIL_NAMES_H

#include <util/irep/irep.h>
#include <util/symtab/namespace.h>

#include <map>
#include <set>
#include <string>

/// A GIL name close to @p name: letters, digits and '_', a letter first, and no
/// word that GIL gives a meaning.
std::string gil_name(const std::string &name);

/// @p base, or @p base with a number, so that it is not in @p used, which then
/// has it
std::string unique_name(const std::string &base, std::set<std::string> &used);

/// The names of the procedures that the program's functions become
class procedure_namest
{
public:
  explicit procedure_namest(const namespacet &ns);

  /// The procedure that a run begins with. If it is not main() itself, it is to
  /// be asked for before any other, and main() gets another name.
  std::string start();

  /// main() keeps its name. A function that has the name of a procedure of the
  /// runtime gets another.
  std::string operator()(const irep_idt &function);

private:
  const namespacet &ns;
  std::map<irep_idt, std::string> names;
  std::set<std::string> used;
};

/// The variables and the labels of one procedure
class local_namest
{
public:
  explicit local_namest(const namespacet &ns);

  /// The variable of a C variable. Two C variables of one name, in two scopes,
  /// are two variables.
  std::string variable(const irep_idt &symbol);

  /// A variable that nothing else has
  std::string temporary();

  /// The label of the instruction @p target, the same at every call
  std::string label_of(const void *target);

  /// A label that nothing else has. Gillian keeps the last of two commands with
  /// one label, and says nothing.
  std::string label();

private:
  const namespacet &ns;
  std::map<irep_idt, std::string> variables;
  std::set<std::string> used;
  std::map<const void *, std::string> targets;
  unsigned temporaries = 0;
  unsigned labels = 0;
};

#endif

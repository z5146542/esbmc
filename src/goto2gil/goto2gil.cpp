#include <goto2gil/check.h>
#include <goto2gil/globals.h>
#include <goto2gil/goto2gil.h>
#include <goto2gil/translate.h>

#include <algorithm>
#include <cstdlib>
#include <set>

namespace
{
// By file and line, each once: a declaration with a first value is two
// instructions, and both refuse its type.
std::vector<refusalt> in_source_order(const std::vector<refusalt> &refusals)
{
  auto line = [](const refusalt &r) {
    return std::atoi(r.location.get_line().as_string().c_str());
  };
  std::vector<refusalt> out;
  std::set<std::string> seen;
  for (const refusalt &r : refusals)
    if (seen.insert(r.text()).second)
      out.push_back(r);
  std::stable_sort(
    out.begin(), out.end(), [&](const refusalt &a, const refusalt &b) {
      const std::string &f = a.location.get_file().as_string(),
                        &g = b.location.get_file().as_string();
      return f != g ? f < g : line(a) < line(b);
    });
  return out;
}
} // namespace

goto2gilt::goto2gilt(const namespacet &ns, const goto_functionst &functions)
  : ns(ns), functions(functions)
{
}

gil::programt goto2gilt::translate(const front_end_factst &facts) const
{
  std::vector<refusalt> refusals;
  gil::programt program;
  program.imports = runtime::imports();

  const auto left_out = [&](const irep_idt &id) {
    const auto [first, last] = facts.left_out.equal_range(id);
    for (auto it = first; it != last; ++it)
      refusals.push_back(it->second);
  };

  const std::vector<irep_idt> reached =
    functions_to_translate(functions, ns, refusals);
  const globalst globals(functions, reached, facts.globals, ns);
  procedure_namest procedures(ns);
  if (!globals.all().empty())
    program.procs.push_back(
      procedure_translatort(
        ns, functions, "__ESBMC_main", procedures, globals, refusals)
        .start(reached.front()));
  for (const globalst::objectt &object : globals.all())
  {
    program.globals.push_back(object.name);
    check_layouts(*object.instruction, facts.misplaced, ns, refusals);
    left_out(object.variable);
  }

  for (const irep_idt &id : reached)
  {
    procedure_translatort procedure(
      ns, functions, id, procedures, globals, refusals);
    // Only a pointer can tell that it is another variable.
    const auto [first, last] = facts.jumps_back.equal_range(id);
    for (auto it = first; it != last; ++it)
    {
      const symbolt *variable = ns.lookup(it->second.variable);
      if (!variable)
        throw std::logic_error("a variable that the program does not have");
      if (procedure.in_memory(variable->id))
        refusals.push_back(
          {constructt::scope,
           "a jump back over the declaration of " + variable->name.as_string() +
             ", which is in memory",
           it->second.location});
    }
    program.procs.push_back(procedure.translate());
    for (const auto &instruction :
         functions.function_map.at(id).body.instructions)
      check_layouts(instruction, facts.misplaced, ns, refusals);
    left_out(id);
  }

  if (!refusals.empty())
    throw goto2gil_unsupported(in_source_order(refusals));
  return program;
}

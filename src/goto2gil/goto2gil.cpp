#include <goto2gil/check.h>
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

  procedure_namest procedures(ns);
  for (const irep_idt &id : functions_to_translate(functions, ns, refusals))
  {
    program.procs.push_back(
      procedure_translatort(ns, functions, id, procedures, refusals)
        .translate());
    check_layouts(functions.function_map.at(id), facts.misplaced, ns, refusals);
    const auto [first, last] = facts.left_out.equal_range(id);
    for (auto it = first; it != last; ++it)
      refusals.push_back(it->second);
  }

  if (!refusals.empty())
    throw goto2gil_unsupported(in_source_order(refusals));
  return program;
}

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

void add_left_out(
  const front_end_factst &facts,
  const irep_idt &by,
  std::vector<refusalt> &refusals)
{
  const auto [first, last] = facts.left_out.equal_range(by);
  for (auto it = first; it != last; ++it)
    refusals.push_back(it->second);
}

translationt::functiont
translated(const irep_idt &id, const gil::proct &proc, bool refused = false)
{
  return {id, proc.name, proc.parameters, refused, false};
}
} // namespace

goto2gilt::goto2gilt(const namespacet &ns, const goto_functionst &functions)
  : ns(ns), functions(functions)
{
}

translationt goto2gilt::translate(const front_end_factst &facts) const
{
  const irep_idt main = "c:@F@main";
  if (!has_body(functions, main))
    throw goto2gil_unsupported(
      {{constructt::no_main, "the program has no main()", locationt()}});

  std::vector<refusalt> refusals;
  if (!to_code_type(functions.function_map.at(main).type).arguments.empty())
    refusals.push_back(
      {constructt::main_parameters,
       "main() has parameters",
       ns.lookup(main)->location});
  const std::vector<irep_idt> reached = functions_reached(functions, {main});
  const globalst globals(functions, reached, facts.globals, ns);
  procedure_namest procedures(ns);
  gil::programt program = header(globals, facts, refusals);
  if (!globals.all().empty())
    program.procs.push_back(
      procedure_translatort(
        ns, functions, "__ESBMC_main", procedures, globals, refusals)
        .start(main));
  std::vector<translationt::functiont> translations;
  for (const irep_idt &id : reached)
  {
    program.procs.push_back(
      procedure(id, facts, false, globals, procedures, refusals));
    translations.push_back(translated(id, program.procs.back()));
  }

  if (!refusals.empty())
    throw goto2gil_unsupported(in_source_order(refusals));
  return {program, translations, globals, {}};
}

translationt goto2gilt::translate_all(const front_end_factst &facts) const
{
  for (const irep_idt &id : facts.functions)
    if (!has_body(functions, id))
      throw std::logic_error("a function that the program does not have");
  const std::vector<irep_idt> reached =
    functions_reached(functions, facts.functions);
  const globalst globals(functions, reached, facts.globals, ns);
  procedure_namest procedures(ns);
  std::vector<refusalt> outside, refused;
  gil::programt program = header(globals, facts, outside);
  std::vector<translationt::functiont> translations;
  std::vector<irep_idt> declared;
  for (const irep_idt &id : reached)
  {
    std::vector<refusalt> refusals;
    gil::proct proc = procedure(id, facts, true, globals, procedures, refusals);
    translations.push_back(translated(id, proc, !refusals.empty()));
    if (refusals.empty())
      for (const irep_idt &called :
           declared_functions_called(id, functions, ns))
        if (std::count(declared.begin(), declared.end(), called) == 0)
          declared.push_back(called);
    if (!refusals.empty())
    {
      gil::commandt fail;
      fail.kind = gil::commandt::kindt::fail;
      fail.callee = "refused";
      for (const refusalt &r : in_source_order(refusals))
      {
        fail.operands.push_back(gil::string(r.text()));
        refused.push_back(r);
      }
      proc.commands = {fail};
    }
    program.procs.push_back(proc);
  }

  if (!outside.empty())
  {
    outside.insert(outside.end(), refused.begin(), refused.end());
    throw goto2gil_unsupported(in_source_order(outside));
  }
  for (const irep_idt &id : declared)
    translations.push_back({id, procedures(id), {}, false, true});
  return {program, translations, globals, in_source_order(refused)};
}

gil::programt goto2gilt::header(
  const globalst &globals,
  const front_end_factst &facts,
  std::vector<refusalt> &refusals) const
{
  gil::programt program;
  program.imports = runtime::imports();
  add_left_out(facts, "", refusals);
  for (const globalst::objectt &object : globals.all())
  {
    program.globals.push_back(object.name);
    if (object.variable.empty())
      continue; // a string literal, which belongs to what has it
    if (!object.constant)
      refusals.push_back(
        {constructt::global_variable,
         "whether " + object.name + " is constant is not known",
         object.instruction->location});
    check_layouts(*object.instruction, facts.misplaced, ns, refusals);
    add_left_out(facts, object.variable, refusals);
    const auto [first, last] = facts.undefined.equal_range(object.variable);
    for (auto it = first; it != last; ++it)
      refusals.push_back(it->second.refusal);
  }
  return program;
}

gil::proct goto2gilt::procedure(
  const irep_idt &id,
  const front_end_factst &facts,
  bool declared,
  const globalst &globals,
  procedure_namest &procedures,
  std::vector<refusalt> &refusals) const
{
  check_calls(id, functions, facts, declared, ns, refusals);
  procedure_translatort translator(
    ns, functions, id, procedures, globals, refusals);
  // Only a pointer can tell that it is another variable.
  const auto [first, last] = facts.jumps_back.equal_range(id);
  for (auto it = first; it != last; ++it)
  {
    const symbolt *variable = ns.lookup(it->second.variable);
    if (!variable)
      throw std::logic_error("a variable that the program does not have");
    if (translator.in_memory(variable->id))
      refusals.push_back(
        {constructt::scope,
         "a jump back over the declaration of " + variable->name.as_string() +
           ", which is in memory",
         it->second.location});
  }
  gil::proct proc = translator.translate();
  for (const auto &instruction :
       functions.function_map.at(id).body.instructions)
    check_layouts(instruction, facts.misplaced, ns, refusals);
  add_left_out(facts, id, refusals);
  return proc;
}

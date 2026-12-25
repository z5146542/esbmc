#include <goto2gil/check.h>
#include <goto2gil/locals.h>
#include <goto2gil/types.h>
#include <irep2/irep2_utils.h>

#include <algorithm>
#include <iterator>

namespace
{
bool is_temporary(const irep_idt &variable)
{
  return variable.as_string().find("::$tmp::") != std::string::npos;
}
} // namespace

localst::localst(
  const namespacet &ns,
  const goto_functiont &function,
  std::vector<refusalt> &refusals)
  : ns(ns)
{
  for (const auto &instruction : function.body.instructions)
  {
    find_taken(instruction.code);
    find_taken(instruction.guard);
    annotated = annotated || is_annotation(instruction);
    if (instruction.is_decl())
    {
      const type2tc &type = instruction.code->type;
      const irep_idt &variable = to_code_decl2t(instruction.code).value;
      declared.push_back(variable);
      if (is_array_type(type) || is_structure(type, ns))
        taken.insert(variable);
    }
  }
  const code_type2t &type = to_code_type(function.type);
  parameters = type.argument_names;
  for (std::size_t i = 0; i < type.argument_names.size(); ++i)
    if (is_structure(type.arguments[i], ns))
      taken.insert(type.argument_names[i]);
  find_live(function.body, refusals);
}

void localst::find_taken(const expr2tc &e)
{
  if (is_nil_expr(e))
    return;
  if (is_address_of2t(e))
  {
    // &x.a[i] is an address in x. The front end writes &p[i] with *(p + i).
    expr2tc object = to_address_of2t(e).ptr_obj;
    while (is_member2t(object) || is_index2t(object))
      object = is_member2t(object) ? to_member2t(object).source_value
                                   : to_index2t(object).source_value;
    if (is_symbol2t(object))
      taken.insert(to_symbol2t(object).thename);
  }
  e->foreach_operand([this](const expr2tc &operand) { find_taken(operand); });
}

void localst::find_live(
  const goto_programt &body,
  std::vector<refusalt> &refusals)
{
  if (taken.empty() && !annotated)
    return;
  live[&body.instructions.front()];
  goto_programt::const_targetst next = {body.instructions.begin()};
  while (!next.empty())
  {
    const goto_programt::const_targett at = next.front();
    next.pop_front();

    std::set<irep_idt> after = live.at(&*at);
    if (at->is_decl() && is_followed(to_code_decl2t(at->code).value))
      after.insert(to_code_decl2t(at->code).value);
    else if (at->type == DEAD)
      after.erase(to_code_dead2t(at->code).value);
    else if (at->is_return())
      after.clear();

    goto_programt::const_targetst successors;
    body.get_successors(at, successors);
    for (const goto_programt::const_targett &successor : successors)
    {
      if (successor == body.instructions.end())
        continue;
      const auto [known, added] = live.emplace(&*successor, after);
      std::set<irep_idt> differing;
      if (!added)
        std::set_symmetric_difference(
          known->second.begin(),
          known->second.end(),
          after.begin(),
          after.end(),
          std::inserter(differing, differing.end()));
      for (auto it = differing.begin(); it != differing.end();)
        it = in_memory(*it) ? std::next(it) : differing.erase(it);
      if (!std::all_of(differing.begin(), differing.end(), is_temporary))
        refusals.push_back(
          {constructt::scope,
           "the variables in scope depend on the way here",
           successor->location});
      sometimes.insert(differing.begin(), differing.end());
      const std::size_t before = known->second.size();
      known->second.insert(after.begin(), after.end());
      if (added || known->second.size() != before)
        next.push_back(successor);
    }
  }
}

const std::set<irep_idt> &
localst::live_at(const goto_programt::instructiont &instruction) const
{
  static const std::set<irep_idt> none;
  const auto it = live.find(&instruction);
  return it == live.end() ? none : it->second;
}

bool localst::is_followed(const irep_idt &variable) const
{
  return in_memory(variable) || (annotated && !is_temporary(variable));
}

std::vector<irep_idt>
localst::blocks_at(const goto_programt::instructiont &instruction) const
{
  std::vector<irep_idt> out;
  for (const irep_idt &variable : live_at(instruction))
    if (in_memory(variable))
      out.push_back(variable);
  return out;
}

std::vector<irep_idt>
localst::visible_at(const goto_programt::instructiont &instruction) const
{
  std::vector<irep_idt> out;
  const auto add = [&](const irep_idt &variable) {
    const irep_idt &name = ns.lookup(variable)->name;
    out.erase(
      std::remove_if(
        out.begin(),
        out.end(),
        [&](const irep_idt &outer) { return ns.lookup(outer)->name == name; }),
      out.end());
    out.push_back(variable);
  };
  for (const irep_idt &parameter : parameters)
    if (!parameter.empty())
      add(parameter);
  const std::set<irep_idt> &in_scope = live_at(instruction);
  for (const irep_idt &variable : declared)
    if (in_scope.count(variable) && !is_temporary(variable))
      add(variable);
  return out;
}

bool localst::in_scope(
  const std::vector<irep_idt> &variables,
  const goto_programt::instructiont &instruction) const
{
  const std::set<irep_idt> &scope = live_at(instruction);
  return std::all_of(
    variables.begin(), variables.end(), [&](const irep_idt &variable) {
      return scope.count(variable) ||
             std::count(parameters.begin(), parameters.end(), variable);
    });
}

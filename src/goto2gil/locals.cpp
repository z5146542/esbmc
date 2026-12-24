#include <goto2gil/locals.h>
#include <irep2/irep2_utils.h>

localst::localst(
  const goto_functiont &function,
  std::vector<refusalt> &refusals)
{
  for (const auto &instruction : function.body.instructions)
  {
    find_taken(instruction.code);
    find_taken(instruction.guard);
    if (instruction.is_decl() && is_array_type(instruction.code->type))
      taken.insert(to_code_decl2t(instruction.code).value);
  }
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
  if (taken.empty())
    return;
  live[&body.instructions.front()];
  goto_programt::const_targetst next = {body.instructions.begin()};
  while (!next.empty())
  {
    const goto_programt::const_targett at = next.front();
    next.pop_front();

    std::set<irep_idt> after = live.at(&*at);
    if (at->is_decl() && in_memory(to_code_decl2t(at->code).value))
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
      if (added)
        next.push_back(successor);
      else if (known->second != after)
        refusals.push_back(
          {constructt::scope,
           "the variables in scope depend on the way here",
           successor->location});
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

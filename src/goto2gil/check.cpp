#include <goto2gil/check.h>
#include <goto2gil/runtime.h>
#include <irep2/irep2_utils.h>

#include <set>

namespace
{
class layout_checkt
{
public:
  layout_checkt(const std::set<irep_idt> &misplaced, const namespacet &ns)
    : misplaced(misplaced), ns(ns)
  {
  }

  /// The name of a misplaced type that @p e depends on, or an empty one
  irep_idt used_in(const expr2tc &e) const
  {
    if (is_nil_expr(e))
      return "";
    irep_idt found = misplaced_in(e->type);
    if (found.empty() && is_sizeof2t(e))
      found = misplaced_in(to_sizeof2t(e).sizeof_type);
    if (found.empty() && (is_add2t(e) || is_sub2t(e)))
      e->foreach_operand([&](const expr2tc &operand) {
        if (is_pointer_type(operand) && found.empty())
          found = misplaced_in(to_pointer_type(operand->type).subtype);
      });
    if (found.empty())
      e->foreach_operand([&](const expr2tc &operand) {
        if (found.empty())
          found = used_in(operand);
      });
    return found;
  }

private:
  const std::set<irep_idt> &misplaced;
  const namespacet &ns;

  irep_idt misplaced_in(const type2tc &unresolved) const
  {
    if (is_nil_type(unresolved))
      return "";
    const type2tc type = ns.follow(unresolved);
    if (is_array_type(type))
      return misplaced_in(to_array_type(type).subtype);
    irep_idt name;
    if (is_struct_type(type))
      name = to_struct_type(type).name;
    else if (is_union_type(type))
      name = to_union_type(type).name;
    return misplaced.count(name) ? name : "";
  }
};
} // namespace

void check_layouts(
  const goto_programt::instructiont &instruction,
  const std::set<irep_idt> &misplaced,
  const namespacet &ns,
  std::vector<refusalt> &refusals)
{
  const layout_checkt check(misplaced, ns);
  for (const expr2tc &e : {instruction.code, instruction.guard})
  {
    const irep_idt name = check.used_in(e);
    if (!name.empty())
      refusals.push_back(
        {constructt::layout,
         "the front end does not lay out " + name.as_string() +
           " as the C compiler does",
         instruction.location});
  }
}

bool has_body(const goto_functionst &functions, const irep_idt &id)
{
  const auto it = functions.function_map.find(id);
  return it != functions.function_map.end() && it->second.body_available;
}

bool is_annotation(const goto_programt::instructiont &instruction)
{
  static const irep_idt id = std::string("c:@F@") + runtime::annotation_name;
  if (!instruction.is_function_call())
    return false;
  const expr2tc &callee = to_code_function_call2t(instruction.code).function;
  return is_symbol2t(callee) && to_symbol2t(callee).thename == id;
}

std::vector<irep_idt> functions_reached(
  const goto_functionst &functions,
  const std::vector<irep_idt> &roots)
{
  std::vector<irep_idt> order = roots;
  std::set<irep_idt> seen(roots.begin(), roots.end());
  for (std::size_t next = 0; next < order.size(); ++next)
    for (const auto &instruction :
         functions.function_map.at(order[next]).body.instructions)
    {
      if (!instruction.is_function_call())
        continue;
      const expr2tc &callee =
        to_code_function_call2t(instruction.code).function;
      if (!is_symbol2t(callee))
        continue;
      const irep_idt &called = to_symbol2t(callee).thename;
      if (has_body(functions, called) && seen.insert(called).second)
        order.push_back(called);
    }
  return order;
}

void check_calls(
  const irep_idt &id,
  const goto_functionst &functions,
  const namespacet &ns,
  std::vector<refusalt> &refusals)
{
  const auto name = [&](const irep_idt &of) {
    const symbolt *symbol = ns.lookup(of);
    return symbol ? symbol->name.as_string() : of.as_string();
  };
  const goto_functiont &function = functions.function_map.at(id);
  if (to_code_type(function.type).ellipsis)
  {
    const symbolt *symbol = ns.lookup(id);
    refusals.push_back(
      {constructt::variadic_function,
       name(id) + "() takes a varying number of arguments",
       symbol ? symbol->location : locationt()});
  }

  for (const auto &instruction : function.body.instructions)
  {
    if (!instruction.is_function_call() || is_annotation(instruction))
      continue;
    const expr2tc &callee = to_code_function_call2t(instruction.code).function;
    if (!is_symbol2t(callee))
      continue; // through a pointer: refused where it is translated
    const irep_idt &called = to_symbol2t(callee).thename;
    if (has_body(functions, called))
      continue;
    if (name(called) == runtime::exit_name)
      refusals.push_back(
        {constructt::exit, "a call of exit()", instruction.location});
    else if (!runtime::function(name(called)))
    {
      const refusedt r = undefined_function(name(called));
      refusals.push_back({r.construct, r.detail, instruction.location});
    }
  }
}

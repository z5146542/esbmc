#include <goto2gil/check.h>
#include <goto2gil/runtime.h>
#include <irep2/irep2_utils.h>

#include <set>

namespace
{
const goto_functiont *
defined(const goto_functionst &functions, const irep_idt &id)
{
  auto it = functions.function_map.find(id);
  if (it == functions.function_map.end() || !it->second.body_available)
    return nullptr;
  return &it->second;
}

void check_signature(
  const irep_idt &id,
  const goto_functiont &function,
  const symbolt *symbol,
  std::vector<refusalt> &refusals)
{
  const code_type2t &type = to_code_type(function.type);
  const locationt location = symbol ? symbol->location : locationt();
  const std::string name = symbol ? symbol->name.as_string() : id.as_string();
  if (type.ellipsis)
    refusals.push_back(
      {constructt::variadic_function,
       name + "() takes a varying number of arguments",
       location});
  if (name == "main" && !type.arguments.empty())
    refusals.push_back(
      {constructt::main_parameters, "main() has parameters", location});
}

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
  const goto_functiont &function,
  const std::set<irep_idt> &misplaced,
  const namespacet &ns,
  std::vector<refusalt> &refusals)
{
  const layout_checkt check(misplaced, ns);
  for (const auto &instruction : function.body.instructions)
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

std::vector<irep_idt> functions_to_translate(
  const goto_functionst &functions,
  const namespacet &ns,
  std::vector<refusalt> &refusals)
{
  const irep_idt main = "c:@F@main";
  if (!defined(functions, main))
  {
    refusals.push_back(
      {constructt::no_main, "the program has no main()", locationt()});
    return {};
  }

  std::vector<irep_idt> order = {main};
  std::set<irep_idt> seen = {main};
  for (std::size_t next = 0; next < order.size(); ++next)
  {
    const irep_idt id = order[next];
    const goto_functiont &function = *defined(functions, id);
    check_signature(id, function, ns.lookup(id), refusals);

    for (const auto &instruction : function.body.instructions)
    {
      if (!instruction.is_function_call())
        continue;
      const expr2tc &callee =
        to_code_function_call2t(instruction.code).function;
      if (!is_symbol2t(callee))
        continue; // through a pointer: refused where it is translated
      const irep_idt &called = to_symbol2t(callee).thename;
      if (defined(functions, called))
      {
        if (seen.insert(called).second)
          order.push_back(called);
        continue;
      }
      const symbolt *symbol = ns.lookup(called);
      const std::string name =
        symbol ? symbol->name.as_string() : called.as_string();
      if (name == runtime::exit_name)
        refusals.push_back(
          {constructt::exit, "a call of exit()", instruction.location});
      else if (!runtime::function(name))
        refusals.push_back(
          {constructt::undefined_function,
           name + "() has no body, and the runtime has no procedure for it",
           instruction.location});
    }
  }
  return order;
}

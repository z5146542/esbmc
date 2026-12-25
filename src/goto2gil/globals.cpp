#include <goto2gil/check.h>
#include <goto2gil/globals.h>
#include <goto2gil/names.h>
#include <irep2/irep2_utils.h>

namespace
{
// The elements of a constant array are constant, and not the array.
bool is_constant(const typet &type)
{
  return type.is_array() ? is_constant(type.subtype()) : type.cmt_constant();
}
} // namespace

globalst::globalst(
  const goto_functionst &functions,
  const std::vector<irep_idt> &reached,
  const std::map<irep_idt, global_declarationt> &declarations,
  const namespacet &ns)
  : declarations(declarations), ns(ns)
{
  const auto start = functions.function_map.find("__ESBMC_main");
  if (start != functions.function_map.end())
    for (const auto &instruction : start->second.body.instructions)
      if (instruction.is_assign())
      {
        const expr2tc &target = to_code_assign2t(instruction.code).target;
        if (is_symbol2t(target))
          initial.emplace(to_symbol2t(target).thename, &instruction);
      }

  for (const irep_idt &id : reached)
    for (const auto &instruction :
         functions.function_map.at(id).body.instructions)
    {
      if (is_annotation(instruction))
        continue; // its text is no object of the program
      collect(instruction.code, instruction);
      collect(instruction.guard, instruction);
    }
  // An initial value can have the address of another object.
  for (std::size_t i = 0; i < objects.size(); ++i)
  {
    const objectt object = objects[i];
    collect(object.value, *object.instruction);
  }
}

void globalst::collect(const expr2tc &e, const goto_programt::instructiont &in)
{
  if (is_nil_expr(e))
    return;
  if (is_constant_string2t(e))
  {
    const constant_string2t &literal = to_constant_string2t(e);
    if (literals.emplace(keyt(e->type, literal.value), objects.size()).second)
      objects.push_back(
        {"",
         unique_name("string", used),
         e->type,
         true,
         "",
         literal.to_array(),
         &in});
    return;
  }
  if (is_symbol2t(e) && !is_code_type(e))
  {
    const irep_idt &id = to_symbol2t(e).thename;
    const symbolt *symbol = ns.lookup(id);
    if (!symbol || !symbol->static_lifetime || variables.count(id))
      return;
    const auto set = initial.find(id);
    if (set == initial.end())
      return;
    // The front end names a compound literal after the path of its file.
    const std::string name = symbol->name.as_string();
    const bool unnamed = name.find("$compound-literal$") != std::string::npos;
    const code_assign2t &assign = to_code_assign2t(set->second->code);
    const auto known = declarations.find(id);
    std::optional<bool> is_known;
    if (unnamed)
      is_known = is_constant(symbol->get_type());
    else if (known != declarations.end())
      is_known = known->second.constant;
    variables.emplace(id, objects.size());
    objects.push_back(
      {id,
       unique_name(unnamed ? "compound_literal" : gil_name(name), used),
       assign.target->type,
       is_known,
       known != declarations.end() ? known->second.function : "",
       assign.source,
       set->second});
    return;
  }
  e->foreach_operand([&](const expr2tc &operand) { collect(operand, in); });
}

const globalst::objectt *globalst::find(const irep_idt &variable) const
{
  const auto it = variables.find(variable);
  return it == variables.end() ? nullptr : &objects[it->second];
}

const globalst::objectt &globalst::find(const constant_string2t &literal) const
{
  return objects[literals.at(keyt(literal.type, literal.value))];
}

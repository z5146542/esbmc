#include <goto2gil/check.h>
#include <goto2gil/translate.h>
#include <irep2/irep2_utils.h>

#include <algorithm>
#include <set>

void procedure_translatort::find_loops()
{
  for (const instructiont &i : function.body.instructions)
    if (i.is_backwards_goto() && !is_false(i.guard))
      loops[&*i.targets.front()].push_back({&i, ""});
}

void procedure_translatort::annotation(const instructiont &i)
{
  expr2tc text = to_code_function_call2t(i.code).operands.at(0);
  while (is_typecast2t(text))
    text = to_typecast2t(text).from;
  if (is_address_of2t(text))
    text = to_address_of2t(text).ptr_obj;
  if (is_index2t(text))
    text = to_index2t(text).source_value;
  if (
    !is_constant_string2t(text) ||
    to_constant_string2t(text).kind != constant_string_kindt::DEFAULT)
    throw refusedt{
      constructt::annotation,
      "an annotation whose text is no plain string literal"};

  const gil::exprt names_here = visible(i);
  const std::string unused = names.temporary();
  annotations.emplace(&i, proc.commands.size());
  gil::commandt &command = add(gil::commandt::kindt::call);
  command.target = unused;
  command.callee = runtime::annotation_name;
  command.operands = {
    gil::string(to_constant_string2t(text).value.as_string()),
    gil::string(::place(i.location)),
    names_here,
    gil::list({})};
}

gil::exprt procedure_translatort::visible(const instructiont &at)
{
  std::vector<gil::exprt> out;
  for (const irep_idt &variable : locals.visible_at(at))
  {
    const std::string gil_variable = names.variable(variable);
    out.push_back(gil::list(
      {gil::string(ns.lookup(variable)->name.as_string()),
       gil::string(gil_variable),
       gil::string(locals.in_memory(variable) ? "block" : "value")}));
    const std::pair both_names(variable, gil_variable);
    if (std::count(annotated.begin(), annotated.end(), both_names) == 0)
      annotated.push_back(both_names);
  }
  return gil::list(out);
}

void procedure_translatort::finish_annotations()
{
  std::vector<const instructiont *> waiting;
  for (const instructiont &i : function.body.instructions)
  {
    if (loops.count(&i))
    {
      // After the end of the annotation's block, a name in it can mean another
      // variable.
      for (const instructiont *annotation : waiting)
        if (locals.in_scope(locals.visible_at(*annotation), i))
          proc.commands[annotations.at(annotation)].operands.back() = loop(i);
      waiting.clear();
    }
    else if (i.is_target())
      waiting.clear();

    if (annotations.count(&i))
      waiting.push_back(&i);
    else if (i.is_goto() || i.is_return())
      waiting.clear();
  }
}

gil::exprt procedure_translatort::loop(const instructiont &head)
{
  const std::string label = names.label_of(&head);
  const auto begins = [&](const gil::commandt &c) {
    return std::count(c.labels.begin(), c.labels.end(), label) > 0;
  };
  const auto goes_round = [&](const gil::commandt &c) {
    return c.then_label == label || c.else_label == label;
  };
  const auto first =
    std::find_if(proc.commands.begin(), proc.commands.end(), begins);
  const auto last =
    std::find_if(proc.commands.rbegin(), proc.commands.rend(), goes_round)
      .base();
  std::set<std::string> assigned;
  for (auto command = first; command < last; ++command)
    assigned.insert(command->target);

  // Of a variable in memory, the GIL variable points to its block and stays.
  std::vector<gil::exprt> changed;
  for (const irep_idt &variable : locals.visible_at(head))
    if (assigned.count(names.variable(variable)))
      changed.push_back(gil::string(names.variable(variable)));
  return gil::list({gil::string(label), visible(head), gil::list(changed)});
}

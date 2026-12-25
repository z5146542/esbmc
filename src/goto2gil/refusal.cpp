#include <goto2gil/refusal.h>

const char *construct_name(constructt construct)
{
  switch (construct)
  {
  case constructt::annotation:
    return "annotation";
  case constructt::array:
    return "array";
  case constructt::assume_false:
    return "assume-false";
  case constructt::attribute:
    return "attribute";
  case constructt::bit_field:
    return "bit-field";
  case constructt::exit:
    return "exit";
  case constructt::expression:
    return "expression";
  case constructt::floating_point:
    return "floating-point";
  case constructt::function_pointer:
    return "function-pointer";
  case constructt::global_variable:
    return "global-variable";
  case constructt::instruction:
    return "instruction";
  case constructt::int128:
    return "int128";
  case constructt::integer_to_pointer:
    return "integer-to-pointer";
  case constructt::layout:
    return "layout";
  case constructt::main_parameters:
    return "main-parameters";
  case constructt::nondet_pointer:
    return "nondet-pointer";
  case constructt::no_main:
    return "no-main";
  case constructt::operation:
    return "operation";
  case constructt::output:
    return "output";
  case constructt::qualifier:
    return "qualifier";
  case constructt::scope:
    return "scope";
  case constructt::statement:
    return "statement";
  case constructt::structure:
    return "structure";
  case constructt::undefined_function:
    return "undefined-function";
  case constructt::variadic_function:
    return "variadic-function";
  }
  throw std::logic_error("unknown construct");
}

refusedt undefined_function(const std::string &name)
{
  return {
    constructt::undefined_function,
    name + "() has no body, and the runtime has no procedure for it"};
}

std::string place(const locationt &location)
{
  std::string out = location.get_file().as_string();
  if (!location.get_line().empty())
    out += ":" + location.get_line().as_string();
  return out;
}

std::string refusalt::text() const
{
  const std::string where = place(location);
  return (where.empty() ? "" : where + ": ") + "refused [" +
         construct_name(construct) + "]: " + detail;
}

std::string text(const std::vector<refusalt> &refusals)
{
  std::string out;
  for (const refusalt &r : refusals)
    out += (out.empty() ? "" : "\n") + r.text();
  return out;
}

goto2gil_unsupported::goto2gil_unsupported(
  const std::vector<refusalt> &refusals)
  : std::runtime_error(text(refusals)), refusals(refusals)
{
}

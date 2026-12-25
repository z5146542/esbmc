#include <goto2gil/check.h>
#include <goto2gil/translate.h>
#include <irep2/irep2_utils.h>

#include <cstdlib>
#include <stdexcept>

procedure_translatort::procedure_translatort(
  const namespacet &ns,
  const goto_functionst &functions,
  const irep_idt &id,
  procedure_namest &procedures,
  const globalst &globals,
  std::vector<refusalt> &refusals)
  : ns(ns),
    functions(functions),
    function(functions.function_map.at(id)),
    procedures(procedures),
    globals(globals),
    refusals(refusals),
    locals(ns, function, refusals),
    names(ns)
{
  proc.name = id == "__ESBMC_main" ? procedures.start() : procedures(id);
}

gil::commandt &procedure_translatort::add(gil::commandt::kindt kind)
{
  gil::commandt &c = proc.commands.emplace_back();
  c.kind = kind;
  c.line = line;
  c.labels.swap(pending_labels);
  return c;
}

void procedure_translatort::assign(
  const std::string &target,
  const gil::exprt &value)
{
  gil::commandt &c = add(gil::commandt::kindt::assign);
  c.target = target;
  c.operands = {value};
}

gil::exprt procedure_translatort::call(
  const runtime_proct &callee,
  const std::vector<gil::exprt> &arguments)
{
  if (arguments.size() != callee.arguments)
    throw std::logic_error(std::string("wrong call of ") + callee.name);
  const std::string result = names.temporary();
  gil::commandt &c = add(gil::commandt::kindt::call);
  c.target = result;
  c.callee = callee.name;
  c.operands = arguments;
  return gil::variable(result);
}

void procedure_translatort::branch(
  const gil::exprt &condition,
  const std::string &if_true,
  const std::string &if_false)
{
  gil::commandt &c = add(gil::commandt::kindt::conditional);
  c.operands = {condition};
  c.then_label = if_true;
  c.else_label = if_false;
}

void procedure_translatort::jump(const std::string &label)
{
  add(gil::commandt::kindt::jump).then_label = label;
}

void procedure_translatort::put_label(const std::string &label)
{
  pending_labels.push_back(label);
}

void procedure_translatort::put_labels(const instructiont &target)
{
  put_label(names.label_of(&target));
  const auto begun = loops.find(&target);
  if (begun == loops.end())
    return;
  std::vector<loopt> &nested = begun->second;
  nested.back().label = names.label_of(&target);
  for (auto inner = std::next(nested.rbegin()); inner != nested.rend(); ++inner)
  {
    inner->label = names.label();
    put_label(inner->label);
  }
}

std::string procedure_translatort::label_of_target(const instructiont &jump)
{
  const instructiont *target = &*jump.targets.front();
  const auto begun = loops.find(target);
  if (begun != loops.end())
    for (const loopt &loop : begun->second)
      if (loop.jump == &jump)
        return loop.label;
  return names.label_of(target);
}

void procedure_translatort::allocate(
  const std::string &variable,
  const gil::exprt &size)
{
  assign(variable, call(runtime::allocate, {size}));
}

gil::exprt procedure_translatort::bytes(const type2tc &type)
{
  type2tc element = type;
  while (is_array_type(element))
    element = to_array_type(element).subtype;
  if (!is_structure(element, ns))
    type_of(element, ns);
  return gil::list({gil::string("uint64"), gil::integer(size_of(type, ns))});
}

void procedure_translatort::allocate(
  const std::string &variable,
  const type2tc &type)
{
  allocate(variable, bytes(type));
}

void procedure_translatort::release(const irep_idt &variable)
{
  call(runtime::release, {gil::variable(names.variable(variable))});
}

template <typename F>
void procedure_translatort::refusing_at(
  const locationt &location,
  F &&translate)
{
  try
  {
    translate();
  }
  catch (const refusedt &r)
  {
    refusals.push_back({r.construct, r.detail, location});
  }
}

gil::proct procedure_translatort::translate()
{
  const auto &body = function.body.instructions;
  locationt here = body.front().location;
  find_loops();
  refusing_at(here, [this] { parameters(); });
  // free() accepts NULL.
  for (const irep_idt &variable : locals.absent())
    assign(names.variable(variable), null());
  for (auto it = body.begin(); it != body.end(); ++it)
  {
    // A return can jump to the end where no jump of the program does.
    if (it->is_target() || it->is_end_function())
      put_labels(*it);
    if (!it->location.get_line().empty())
      here = it->location;
    line = std::strtoul(here.get_line().as_string().c_str(), nullptr, 10);
    auto next = std::next(it);
    refusing_at(
      here, [&] { translate(*it, next == body.end() ? nullptr : &*next); });
  }
  finish_annotations();
  return std::move(proc);
}

gil::proct procedure_translatort::start(const irep_idt &main)
{
  for (const globalst::objectt &object : globals.all())
  {
    const locationt &here = object.instruction->location;
    line = std::strtoul(here.get_line().as_string().c_str(), nullptr, 10);
    refusing_at(here, [&] {
      const gil::exprt location = gil::location(object.name);
      const gil::exprt block =
        call(runtime::make_global, {location, bytes(object.type)});
      store({true, block, object.type}, object.value, true);
      call(runtime::finish_global, {location});
    });
  }
  line = 0;
  gil::commandt &command = add(gil::commandt::kindt::call);
  command.target = "ret";
  command.callee = procedures(main);
  add(gil::commandt::kindt::return_);
  return std::move(proc);
}

void procedure_translatort::parameters()
{
  const code_type2t &type = to_code_type(function.type);
  for (const irep_idt &name : type.argument_names)
    proc.parameters.push_back(
      name.empty() ? names.temporary() : names.variable(name));

  for (std::size_t i = 0; i < type.argument_names.size(); ++i)
  {
    const irep_idt &name = type.argument_names[i];
    if (!locals.in_memory(name))
      continue;
    const gil::exprt variable = gil::variable(proc.parameters[i]);
    const std::string argument = names.temporary();
    assign(argument, variable);
    allocate(proc.parameters[i], type.arguments[i]);
    // The caller passes a structure as the address of one with its value.
    if (is_structure(type.arguments[i], ns))
      copy(variable, gil::variable(argument), type.arguments[i]);
    else
      write({true, variable, type.arguments[i]}, gil::variable(argument));
  }
}

void procedure_translatort::translate(
  const instructiont &i,
  const instructiont *next)
{
  switch (i.type)
  {
  case SKIP:
  case LOCATION:
    return;

  case DEAD:
  {
    const irep_idt &variable = to_code_dead2t(i.code).value;
    if (!locals.has_block(variable, i))
      return;
    release(variable);
    if (locals.absent().count(variable))
      assign(names.variable(variable), null());
    return;
  }

  case DECL:
  {
    const code_decl2t &decl = to_code_decl2t(i.code);
    if (!locals.in_memory(decl.value))
    {
      type_of(decl.type, ns);
      assign(names.variable(decl.value), gil::undefined());
    }
    else if (!has_run_time_size(decl.type))
      allocate(names.variable(decl.value), decl.type);
    return;
  }

  case ASSIGN:
    assignment(to_code_assign2t(i.code));
    return;

  case FUNCTION_CALL:
    if (is_annotation(i))
      annotation(i);
    else
      function_call(to_code_function_call2t(i.code));
    return;

  case OTHER:
    statement(i.code);
    return;

  case ASSERT:
  {
    const gil::exprt condition = truth(i.guard);
    add(gil::commandt::kindt::assert_).operands = {condition};
    return;
  }

  case ASSUME:
  {
    // The front end writes the end of a program so. Gillian would drop the
    // path, and an error before its end would never be reported.
    if (is_false(i.guard))
      throw refusedt{constructt::assume_false, "an end of the path"};
    const gil::exprt condition = truth(i.guard);
    add(gil::commandt::kindt::assume).operands = {condition};
    return;
  }

  case GOTO:
  {
    if (i.targets.size() != 1)
      throw refusedt{constructt::instruction, "a jump to several places"};
    if (is_false(i.guard))
      return;
    const std::string target = label_of_target(i);
    if (is_true(i.guard))
    {
      jump(target);
      return;
    }
    const gil::exprt condition = truth(i.guard);
    const std::string otherwise = names.label();
    branch(condition, target, otherwise);
    put_label(otherwise);
    return;
  }

  case RETURN:
  {
    assign("ret", result(to_code_return2t(i.code).operand));

    // The front end marks the end of the scopes that other jumps leave, but not
    // of those that a return does.
    for (const irep_idt &variable : locals.blocks_at(i))
      release(variable);

    const instructiont &end = function.body.instructions.back();
    const bool ends =
      next && (next == &end || (next->is_goto() && is_true(next->guard) &&
                                &*next->targets.front() == &end));
    if (!ends)
      jump(names.label_of(&end));
    return;
  }

  case END_FUNCTION:
    if (is_empty_type(to_code_type(function.type).ret_type))
      assign("ret", gil::undefined());
    for (const irep_idt &name : to_code_type(function.type).argument_names)
      if (locals.in_memory(name))
        release(name);
    add(gil::commandt::kindt::return_);
    return;

  default:
    throw refusedt{
      constructt::instruction,
      "an instruction of kind " + std::to_string(static_cast<int>(i.type))};
  }
}

gil::exprt procedure_translatort::result(const expr2tc &operand)
{
  // The front end returns an arbitrary value where the function's end is
  // reached without a return. C leaves it undefined.
  const bool missing = is_nil_expr(operand) || is_sideeffect2t(operand);
  const type2tc &type = to_code_type(function.type).ret_type;
  if (is_structure(type, ns))
  {
    // A structure is returned in a block of its own, which the caller frees.
    const std::string block = names.temporary();
    allocate(block, type);
    if (!missing)
      copy(gil::variable(block), object(operand), type);
    return gil::variable(block);
  }
  return missing ? gil::undefined()
                 : convert(value(operand), operand->type, type);
}

void procedure_translatort::assignment(const code_assign2t &a)
{
  // An array of run-time size gets its size after its declaration, and after
  // the front end's own checks of the size.
  if (is_dynamic_size2t(a.target))
  {
    const expr2tc &array = to_dynamic_size2t(a.target).value;
    if (!is_address_of2t(array) || !is_symbol2t(to_address_of2t(array).ptr_obj))
      throw refusedt{constructt::array, "a size set at run time"};
    allocate(
      names.variable(to_symbol2t(to_address_of2t(array).ptr_obj).thename),
      value(a.source));
    return;
  }
  if (is_array_type(a.target) || is_structure(a.target->type, ns))
  {
    store(place(a.target), a.source);
    return;
  }

  // The front end writes c += 1, for a c narrower than int, as an assignment to
  // (int)c. The sum has the cast's type and is converted back to c's.
  const bool compound = is_typecast2t(a.target);
  std::vector<type2tc> types = {a.source->type, a.target->type};
  expr2tc object = a.target;
  while (is_typecast2t(object))
  {
    object = to_typecast2t(object).from;
    types.push_back(object->type);
  }
  const placet target = place(object);
  gil::exprt v = compound ? operation(a.source, true) : value(a.source);
  for (std::size_t i = 1; i < types.size(); ++i)
    v = convert(v, types[i - 1], types[i]);
  write(target, v);
}

void procedure_translatort::function_call(const code_function_call2t &c)
{
  if (!is_symbol2t(c.function))
    throw refusedt{constructt::function_pointer, "a call through a pointer"};
  const irep_idt &id = to_symbol2t(c.function).thename;
  const code_type2t &type = to_code_type(c.function->type);

  std::vector<gil::exprt> arguments;
  for (std::size_t i = 0; i < c.operands.size(); ++i)
  {
    const expr2tc &argument = c.operands[i];
    if (is_structure(argument->type, ns))
    {
      arguments.push_back(object(argument));
      continue;
    }
    const gil::exprt v = value(argument);
    arguments.push_back(
      i < type.arguments.size() ? convert(v, argument->type, type.arguments[i])
                                : v);
  }

  const bool defined = has_body(functions, id);
  if (!defined)
  {
    const symbolt *symbol = ns.lookup(id);
    const runtime_proct *callee =
      runtime::function(symbol ? symbol->name.as_string() : id.as_string());
    if (callee)
    {
      runtime_call(*callee, c, arguments);
      return;
    }
    // Any other is only declared. The check refuses it, or its specification
    // stands for it.
  }

  const code_type2t &callee_type =
    defined ? to_code_type(functions.function_map.at(id).type) : type;
  if (callee_type.ellipsis)
    throw refusedt{
      constructt::variadic_function,
      "a call of a function that takes a varying number of arguments"};
  if (arguments.size() != callee_type.arguments.size())
    throw refusedt{
      constructt::expression, "a call with another number of arguments"};
  const std::string result = names.temporary();
  gil::commandt &command = add(gil::commandt::kindt::call);
  command.target = result;
  command.callee = procedures(id);
  command.operands = arguments;
  if (is_structure(callee_type.ret_type, ns))
  {
    if (!is_nil_expr(c.ret))
      copy(address(place(c.ret)), gil::variable(result), callee_type.ret_type);
    call(runtime::release, {gil::variable(result)});
  }
  else if (!is_nil_expr(c.ret))
    write(place(c.ret), gil::variable(result));
}

void procedure_translatort::runtime_call(
  const runtime_proct &callee,
  const code_function_call2t &c,
  std::vector<gil::exprt> arguments)
{
  if (arguments.size() != callee.arguments)
    throw refusedt{
      constructt::undefined_function,
      std::string(callee.name) + " of the runtime takes " +
        std::to_string(callee.arguments) + " arguments"};
  const gil::exprt result = call(callee, arguments);

  if (callee.replaces_argument)
  {
    expr2tc argument = c.operands[0];
    while (is_typecast2t(argument))
      argument = to_typecast2t(argument).from;
    if (is_symbol2t(argument) && to_symbol2t(argument).thename != "NULL")
      write(place(argument), result);
  }
  if (!is_nil_expr(c.ret))
    write(place(c.ret), result);
}

void procedure_translatort::statement(const expr2tc &code)
{
  switch (code->expr_id)
  {
  case expr2t::code_skip_id:
    return;
  case expr2t::code_expression_id:
  {
    // The value is not used, but a load in it is still made. The operand of
    // sizeof is not evaluated.
    const expr2tc &e = to_code_expression2t(code).operand;
    if (is_nil_expr(e) || is_sizeof2t(e))
      return;
    if (is_structure(e->type, ns))
      object(e);
    else
      value(e);
    return;
  }
  case expr2t::code_printf_id:
    throw refusedt{constructt::output, "output"};
  default:
    throw refusedt{
      constructt::instruction, "the statement " + get_expr_id(code)};
  }
}

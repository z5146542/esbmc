#include <goto2gil/translate.h>
#include <irep2/irep2_utils.h>

gil::exprt procedure_translatort::null()
{
  const std::string result = names.temporary();
  gil::commandt &c = add(gil::commandt::kindt::action);
  c.target = result;
  c.callee = runtime::null_action;
  return gil::variable(result);
}

gil::exprt procedure_translatort::variable(const symbol2t &symbol)
{
  if (is_code_type(symbol.type))
    throw refusedt{constructt::function_pointer, "a function as a value"};
  const symbolt *declared = ns.lookup(symbol.thename);
  if (declared && declared->static_lifetime)
    throw refusedt{
      constructt::global_variable,
      "the variable " + declared->name.as_string() + " outlives its function"};
  type_of(symbol.type, ns);
  return gil::variable(names.variable(symbol.thename));
}

// A capability's value does not say what it points to, so a cast between two
// pointer types is no command; moved() supplies the size.
gil::exprt procedure_translatort::convert(
  const gil::exprt &v,
  const type2tc &from,
  const type2tc &to)
{
  return convert(v, type_of(from, ns), type_of(to, ns));
}

gil::exprt procedure_translatort::convert(
  const gil::exprt &v,
  const c_typet &from,
  const c_typet &to)
{
  using kindt = c_typet::kindt;
  if (from == to || (from.name == to.name && from.kind == kindt::boolean))
    return v;

  switch (to.kind)
  {
  case kindt::none:
    return gil::undefined();
  case kindt::boolean:
    return call(runtime::cast, {gil::string("_Bool"), v});
  case kindt::integer:
    // CHERI C: the integer that a pointer converts to is its address.
    return call(
      runtime::cast,
      {gil::string(to.name),
       from.kind == kindt::capability ? call(runtime::address, {v}) : v});
  case kindt::capability:
    break;
  }
  throw refusedt{
    constructt::integer_to_pointer, "a pointer made from an integer"};
}

gil::exprt procedure_translatort::value(const expr2tc &e)
{
  switch (e->expr_id)
  {
  case expr2t::constant_bool_id:
    return gil::list(
      {gil::string("int32"),
       gil::integer(to_constant_bool2t(e).value ? 1 : 0)});

  case expr2t::constant_int_id:
    return gil::list(
      {gil::string(type_of(e->type, ns).name),
       gil::integer(to_constant_int2t(e).value)});

  case expr2t::sizeof_id:
    return convert(
      value(to_sizeof2t(e).value), to_sizeof2t(e).value->type, e->type);

  case expr2t::symbol_id:
    if (is_pointer_type(e) && to_symbol2t(e).thename == "NULL")
      return null();
    return read(place(e));

  case expr2t::dereference_id:
  case expr2t::index_id:
  case expr2t::member_id:
    return read(place(e));

  case expr2t::address_of_id:
  {
    const expr2tc &object = to_address_of2t(e).ptr_obj;
    if (is_constant_string2t(object))
      throw refusedt{constructt::string_literal, "a string literal"};
    if (
      is_index2t(object) &&
      is_constant_string2t(to_index2t(object).source_value))
      throw refusedt{constructt::string_literal, "a string literal"};
    const placet at = place(object);
    if (!at.in_memory)
      throw refusedt{
        constructt::address_of_local, "the address of a local variable"};
    return at.where;
  }

  case expr2t::typecast_id:
  {
    const expr2tc &from = to_typecast2t(e).from;
    if (is_pointer_type(e) && is_constant_int2t(from))
      if (to_constant_int2t(from).value.is_zero())
        return null();
    return convert(value(from), from->type, e->type);
  }

  case expr2t::not_id:
  case expr2t::and_id:
  case expr2t::or_id:
    return call(runtime::value_of_bool, {truth(e)});

  case expr2t::if_id:
    return either(to_if2t(e));

  case expr2t::neg_id:
  {
    const expr2tc &operand = to_neg2t(e).value;
    const c_typet type = type_of(e->type, ns);
    if (is_constant_int2t(operand))
    {
      const BigInt negated = -to_constant_int2t(operand).value;
      if (negated >= type.low && negated <= type.high)
        return gil::list({gil::string(type.name), gil::integer(negated)});
    }
    return subtracted(0, operand, e->type);
  }

  case expr2t::bitnot_id:
  {
    // ~x is -1 - x, or the maximum minus x for an unsigned type.
    const c_typet type = type_of(e->type, ns);
    return subtracted(
      type.low.is_negative() ? BigInt(-1) : type.high,
      to_bitnot2t(e).value,
      e->type);
  }

  case expr2t::sideeffect_id:
    if (to_sideeffect2t(e).kind == sideeffect_allockind::nondet)
      return input(e->type);
    throw refusedt{constructt::expression, "a side effect in an expression"};

  case expr2t::constant_floatbv_id:
  case expr2t::constant_fixedbv_id:
    throw refusedt{constructt::floating_point, "a floating-point number"};

  case expr2t::constant_string_id:
    throw refusedt{constructt::string_literal, "a string literal"};

  default:
    return operation(e, false);
  }
}

gil::exprt procedure_translatort::subtracted(
  const BigInt &from,
  const expr2tc &operand,
  const type2tc &type)
{
  return call(
    *runtime::operation(expr2t::sub_id),
    {gil::list({gil::string(type_of(type, ns).name), gil::integer(from)}),
     convert(value(operand), operand->type, type)});
}

// The first operand of either is computed always and the second only when it is
// needed: it can load through a pointer that the first one tests, or read a
// variable that is only set when the first one holds.
gil::exprt procedure_translatort::both(
  const expr2tc &first,
  const expr2tc &second,
  bool all)
{
  const std::string result = names.temporary();
  const std::string more = names.label(), done = names.label();
  assign(result, truth(first));
  branch(gil::variable(result), all ? more : done, all ? done : more);
  put_label(more);
  assign(result, truth(second));
  put_label(done);
  return gil::variable(result);
}

gil::exprt procedure_translatort::either(const if2t &choice)
{
  const std::string result = names.temporary();
  const std::string yes = names.label(), no = names.label(),
                    done = names.label();
  branch(truth(choice.cond), yes, no);
  put_label(yes);
  assign(
    result,
    convert(value(choice.true_value), choice.true_value->type, choice.type));
  jump(done);
  put_label(no);
  assign(
    result,
    convert(value(choice.false_value), choice.false_value->type, choice.type));
  put_label(done);
  return gil::variable(result);
}

gil::exprt procedure_translatort::truth(const expr2tc &e)
{
  switch (e->expr_id)
  {
  case expr2t::constant_bool_id:
    return gil::boolean(to_constant_bool2t(e).value);
  case expr2t::not_id:
    return gil::logical_not(truth(to_not2t(e).value));
  case expr2t::and_id:
    return both(to_and2t(e).side_1, to_and2t(e).side_2, true);
  case expr2t::or_id:
    return both(to_or2t(e).side_1, to_or2t(e).side_2, false);
  case expr2t::typecast_id:
    // A condition is often cast to an integer and back.
    if (is_bool_type(to_typecast2t(e).from))
      return truth(to_typecast2t(e).from);
    break;
  default:
    break;
  }
  return call(runtime::bool_of_value, {value(e)});
}

// A pointer moves by its pointee's size, which the runtime takes from the
// capability. One that was loaded from memory has none, and a cast between two
// pointer types leaves the old one, so it is set here each time.
gil::exprt procedure_translatort::moved(
  const expr2tc &pointer,
  const expr2tc &index,
  bool forward)
{
  const gil::exprt start = call(
    runtime::cast,
    {gil::integer(pointee_size(pointer->type, ns)), value(pointer)});
  return call(
    *runtime::operation(forward ? expr2t::add_id : expr2t::sub_id),
    {start, value(index)});
}

gil::exprt procedure_translatort::operation(const expr2tc &e, bool compound)
{
  type_of(e->type, ns);
  const runtime_proct *callee = runtime::operation(e->expr_id);
  if (!callee)
    throw refusedt{constructt::operation, "the operation " + get_expr_id(e)};
  const expr2tc &a = *e->get_sub_expr(0), &b = *e->get_sub_expr(1);

  if (is_add2t(e) && is_pointer_type(b))
    return moved(b, a, true);
  if ((is_add2t(e) || is_sub2t(e)) && is_pointer_type(e))
    return moved(a, b, is_add2t(e));
  if (is_sub2t(e) && is_pointer_type(a))
  {
    const gil::exprt size = gil::integer(pointee_size(a->type, ns));
    const gil::exprt from = call(runtime::cast, {size, value(a)});
    const gil::exprt to = call(runtime::cast, {size, value(b)});
    return call(*callee, {from, to});
  }
  if (is_pointer_type(a) != is_pointer_type(b))
    throw refusedt{
      constructt::expression, get_expr_id(e) + " of a pointer and an integer"};

  // C converts the operands to one type, but for a shift's. The front end has
  // done it, but it casts the right one of us /= i, for an unsigned short us
  // and an int i, to unsigned too. The left one always has the type that C
  // computes a compound assignment in.
  const c_typet left = type_of(a->type, ns);
  const c_typet right = type_of(b->type, ns);
  const gil::exprt first = value(a);
  gil::exprt second = value(b);
  const bool shift = is_shl2t(e) || is_ashr2t(e) || is_lshr2t(e);
  if (!(left == right) && !shift)
  {
    if (!compound)
      throw refusedt{
        constructt::expression, get_expr_id(e) + " of operands of two types"};
    second = convert(second, right, left);
  }
  return call(*callee, {first, second});
}

procedure_translatort::placet procedure_translatort::place(const expr2tc &e)
{
  switch (e->expr_id)
  {
  case expr2t::symbol_id:
    return {false, variable(to_symbol2t(e)), e->type};
  case expr2t::dereference_id:
    return {true, value(to_dereference2t(e).value), e->type};
  case expr2t::index_id:
  {
    const index2t &index = to_index2t(e);
    if (!is_pointer_type(index.source_value))
      throw refusedt{constructt::array, "an array's element"};
    return {true, moved(index.source_value, index.index, true), e->type};
  }
  case expr2t::member_id:
    throw refusedt{constructt::structure, "a member of a structure"};
  default:
    throw refusedt{
      constructt::expression, get_expr_id(e) + " as the place of a value"};
  }
}

gil::exprt procedure_translatort::read(const placet &from)
{
  if (!from.in_memory)
    return from.where;
  const c_typet type = type_of(from.type, ns);
  if (type.kind == c_typet::kindt::none)
    throw refusedt{constructt::expression, "a load of no type"};
  const gil::exprt loaded =
    call(runtime::load, {from.where, gil::string(type.stored)});
  if (type.stored == type.name)
    return loaded;
  return call(runtime::cast, {gil::string(type.name), loaded});
}

void procedure_translatort::write(const placet &to, const gil::exprt &value)
{
  if (!to.in_memory)
  {
    assign(to.where.text, value);
    return;
  }
  // The runtime stores at the size that the value's own type has.
  const c_typet type = type_of(to.type, ns);
  if (type.kind == c_typet::kindt::none)
    throw refusedt{constructt::expression, "a store of no type"};
  call(
    runtime::store,
    {to.where,
     type.stored == type.name
       ? value
       : call(runtime::cast, {gil::string(type.stored), value})});
}

gil::exprt procedure_translatort::input(const type2tc &type)
{
  const c_typet of = type_of(type, ns);
  if (of.kind != c_typet::kindt::integer && of.kind != c_typet::kindt::boolean)
    throw refusedt{constructt::nondet_pointer, "a pointer as an input"};
  const std::string name = names.temporary();
  const gil::exprt number = gil::variable(name);
  add(gil::commandt::kindt::fresh).target = name;
  add(gil::commandt::kindt::assume_int).target = name;
  add(gil::commandt::kindt::assume).operands = {gil::conjunction(
    gil::at_most(gil::integer(of.low), number),
    gil::at_most(number, gil::integer(of.high)))};
  return gil::list({gil::string(of.name), number});
}

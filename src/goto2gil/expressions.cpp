#include <goto2gil/translate.h>
#include <irep2/irep2_utils.h>
#include <util/expr/type_byte_size.h>
#include <util/irep/pad_names.h>

gil::exprt procedure_translatort::null()
{
  const std::string result = names.temporary();
  gil::commandt &c = add(gil::commandt::kindt::action);
  c.target = result;
  c.callee = runtime::null_action;
  return gil::variable(result);
}

procedure_translatort::placet
procedure_translatort::global(const globalst::objectt &object)
{
  return {
    true,
    call(
      runtime::global,
      {gil::location(object.name),
       bytes(object.type),
       gil::boolean(object.constant.value_or(true))}),
    object.type};
}

gil::exprt procedure_translatort::variable(const symbol2t &symbol)
{
  if (is_code_type(symbol.type))
    throw refusedt{constructt::function_pointer, "a function as a value"};
  const symbolt *declared = ns.lookup(symbol.thename);
  if (declared && declared->static_lifetime)
    throw refusedt{
      constructt::global_variable,
      "the program does not define " + declared->name.as_string()};
  if (!locals.in_memory(symbol.thename))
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
    return address(place(to_address_of2t(e).ptr_obj));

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

  case expr2t::overflow_id:
    return call(
      runtime::value_of_bool, {gil::logical_not(fits(to_overflow2t(e)))});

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
  const auto chosen = [&](const expr2tc &e) {
    return is_structure(choice.type, ns)
             ? object(e)
             : convert(value(e), e->type, choice.type);
  };
  const std::string result = names.temporary();
  const std::string yes = names.label(), no = names.label(),
                    done = names.label();
  branch(truth(choice.cond), yes, no);
  put_label(yes);
  assign(result, chosen(choice.true_value));
  jump(done);
  put_label(no);
  assign(result, chosen(choice.false_value));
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
gil::exprt procedure_translatort::sized(
  const gil::exprt &pointer,
  const BigInt &pointee_size)
{
  return call(runtime::cast, {gil::integer(pointee_size), pointer});
}

gil::exprt procedure_translatort::moved(
  const expr2tc &pointer,
  const expr2tc &index,
  bool forward)
{
  const gil::exprt start =
    sized(value(pointer), pointee_size(pointer->type, ns));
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
    const BigInt size = pointee_size(a->type, ns);
    const gil::exprt from = sized(value(a), size);
    const gil::exprt to = sized(value(b), size);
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
  const gil::exprt result = call(*callee, {first, second});
  // Both operands can be addresses if they have an address's size. The runtime
  // knows no C type of an address, so the difference of two gets its type here.
  if (
    is_sub2t(e) && size_of(a->type, ns) == 8 && !is_constant_int2t(a) &&
    !is_constant_int2t(b))
    return call(runtime::cast, {gil::string(left.name), result});
  return result;
}

procedure_translatort::placet procedure_translatort::place(const expr2tc &e)
{
  switch (e->expr_id)
  {
  case expr2t::symbol_id:
    if (const auto *object = globals.find(to_symbol2t(e).thename))
      return global(*object);
    return {
      locals.in_memory(to_symbol2t(e).thename),
      variable(to_symbol2t(e)),
      e->type};
  case expr2t::dereference_id:
    return {true, value(to_dereference2t(e).value), e->type};
  case expr2t::index_id:
  {
    const index2t &index = to_index2t(e);
    if (!is_array_type(index.source_value))
      throw refusedt{constructt::expression, "an index into no array"};
    const gil::exprt array = address(place(index.source_value));
    if (
      is_constant_int2t(index.index) &&
      to_constant_int2t(index.index).value.is_zero())
      return {true, array, e->type};
    const gil::exprt start = sized(array, size_of(e->type, ns));
    return {
      true,
      call(*runtime::operation(expr2t::add_id), {start, value(index.index)}),
      e->type};
  }
  case expr2t::constant_string_id:
    return global(globals.find(to_constant_string2t(e)));
  case expr2t::member_id:
    return member(place(to_member2t(e).source_value), to_member2t(e).member);
  case expr2t::if_id:
    if (is_structure(e->type, ns))
      return {true, either(to_if2t(e)), e->type};
    [[fallthrough]];
  default:
    throw refusedt{
      constructt::expression, get_expr_id(e) + " as the place of a value"};
  }
}

gil::exprt procedure_translatort::address(const placet &of)
{
  if (!of.in_memory)
    throw refusedt{constructt::expression, "the address of a plain variable"};
  return of.where;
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
  // The type goes with the value, since an undefined value has none of its own.
  const c_typet type = type_of(to.type, ns);
  if (type.kind == c_typet::kindt::none)
    throw refusedt{constructt::expression, "a store of no type"};
  call(
    runtime::store,
    {to.where,
     type.stored == type.name
       ? value
       : call(runtime::cast, {gil::string(type.stored), value}),
     gil::string(type.stored)});
}

// a * b leaves an unsigned type if a is more than its maximum divided by b.
gil::exprt procedure_translatort::fits(const overflow2t &product)
{
  const expr2tc &e = product.operand;
  const c_typet type = type_of(e->type, ns);
  if (!is_mul2t(e) || type.low.is_negative())
    throw refusedt{
      constructt::operation, "a test of whether an operation overflows"};
  const expr2tc &factor = to_mul2t(e).side_2;
  if (!is_constant_int2t(factor) || to_constant_int2t(factor).value.is_zero())
    throw refusedt{
      constructt::array, "two dimensions whose size is known at run time"};
  const gil::exprt most = gil::list(
    {gil::string(type.name),
     gil::integer(type.high / to_constant_int2t(factor).value)});
  return call(
    runtime::bool_of_value,
    {call(
      *runtime::operation(expr2t::lessthanequal_id),
      {value(to_mul2t(e).side_1), most})});
}

// Whether every byte of the value is zero. Those of NULL are.
static bool is_zero(const expr2tc &e)
{
  switch (e->expr_id)
  {
  case expr2t::constant_int_id:
    return to_constant_int2t(e).value.is_zero();
  case expr2t::constant_bool_id:
    return !to_constant_bool2t(e).value;
  case expr2t::symbol_id:
    return is_pointer_type(e) && to_symbol2t(e).thename == "NULL";
  case expr2t::typecast_id:
    return is_zero(to_typecast2t(e).from);
  case expr2t::constant_array_id:
  case expr2t::constant_array_of_id:
  case expr2t::constant_struct_id:
  case expr2t::constant_union_id:
  {
    bool all = true;
    e->foreach_operand(
      [&all](const expr2tc &operand) { all = all && is_zero(operand); });
    return all;
  }
  default:
    return false;
  }
}

void procedure_translatort::store(
  const placet &to,
  const expr2tc &e,
  bool zeroed)
{
  const type2tc type = ns.follow(to.type);
  if (zeroed && is_zero(e))
    return; // an array of zeros is no constant_array2t
  if (is_array_type(type))
  {
    if (!is_constant_array2t(e))
      throw refusedt{constructt::array, "an array assigned as a whole"};
    const type2tc &element = to_array_type(type).subtype;
    const std::vector<expr2tc> &values =
      to_constant_array2t(e).datatype_members;
    const gil::exprt start = sized(address(to), size_of(element, ns));
    for (std::size_t i = 0; i < values.size(); ++i)
    {
      if (zeroed && is_zero(values[i]))
        continue;
      const gil::exprt index =
        gil::list({gil::string("int64"), gil::integer(BigInt(i))});
      store(
        {true,
         i ? call(*runtime::operation(expr2t::add_id), {start, index}) : start,
         element},
        values[i],
        zeroed);
    }
  }
  else if (is_constant_struct2t(e))
  {
    const std::vector<irep_idt> &names = to_struct_type(type).member_names;
    const std::vector<expr2tc> &values =
      to_constant_struct2t(e).datatype_members;
    if (names.size() != values.size())
      throw refusedt{constructt::structure, "a structure's initial value"};
    for (std::size_t i = 0; i < values.size(); ++i)
      if (
        !is_padding_name(names[i].as_string()) &&
        !(zeroed && is_zero(values[i])))
        store(member(to, names[i]), values[i], zeroed);
  }
  else if (is_constant_union2t(e))
  {
    const constant_union2t &value = to_constant_union2t(e);
    if (value.init_field.empty() || value.datatype_members.size() != 1)
      throw refusedt{constructt::structure, "a union's initial value"};
    store(member(to, value.init_field), value.datatype_members[0], zeroed);
  }
  else if (is_structure(type, ns))
    copy(address(to), object(e), type);
  else
    write(to, convert(value(e), e->type, type));
}

gil::exprt procedure_translatort::object(const expr2tc &e)
{
  if (is_constant_struct2t(e) || is_constant_union2t(e) || is_sideeffect2t(e))
    throw refusedt{
      constructt::structure, "a structure's value inside an expression"};
  return address(place(e));
}

void procedure_translatort::copy(
  const gil::exprt &to,
  const gil::exprt &from,
  const type2tc &type)
{
  const gil::exprt size =
    gil::list({gil::string("uint64"), gil::integer(size_of(type, ns))});
  call(runtime::copy, {to, from, size});
}

procedure_translatort::placet
procedure_translatort::member(const placet &of, const irep_idt &name)
{
  const type2tc type = ns.follow(of.type);
  if (!is_structure(type, ns))
    throw refusedt{constructt::expression, "a member of no structure"};
  const gil::exprt start = address(of);
  const BigInt bits = member_offset_bits(type, name, &ns);
  if (!(bits % 8).is_zero())
    throw refusedt{constructt::bit_field, "a member between two bytes"};
  const type2tc of_member = struct_union_members(
    type)[struct_union_get_component_number(type, name).value()];
  if (bits.is_zero())
    return {true, start, of_member};
  const gil::exprt offset =
    gil::list({gil::string("int64"), gil::integer(bits / 8)});
  return {
    true,
    call(*runtime::operation(expr2t::add_id), {sized(start, 1), offset}),
    of_member};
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

#include <goto2gil/refusal.h>
#include <goto2gil/types.h>
#include <irep2/irep2_utils.h>
#include <util/expr/type_byte_size.h>

namespace
{
c_typet integer_type(const type2tc &type, bool is_signed)
{
  const unsigned width = type->get_width();
  switch (width)
  {
  case 8:
  case 16:
  case 32:
  case 64:
    break;
  case 128:
    // uintptr_t and unsigned __int128 are one type to the front end.
    throw refusedt{constructt::int128, "an integer type of 128 bits"};
  default:
    throw refusedt{
      constructt::bit_field,
      "an integer type of " + std::to_string(width) + " bits"};
  }
  const std::string name = (is_signed ? "int" : "uint") + std::to_string(width);
  const BigInt values = BigInt::power2(width);
  if (is_signed)
    return {c_typet::kindt::integer, name, name, -(values / 2), values / 2 - 1};
  return {c_typet::kindt::integer, name, name, 0, values - 1};
}
} // namespace

c_typet type_of(const type2tc &unresolved, const namespacet &ns)
{
  const type2tc type = ns.follow(unresolved);
  switch (type->type_id)
  {
  case type2t::empty_id:
    return {c_typet::kindt::none, "", "", 0, 0};
  case type2t::bool_id:
    return {c_typet::kindt::boolean, "int32", "uint8", 0, 1};
  case type2t::signedbv_id:
    return integer_type(type, true);
  case type2t::unsignedbv_id:
    return integer_type(type, false);
  case type2t::pointer_id:
    return {c_typet::kindt::capability, "cap", "cap", 0, 0};
  case type2t::floatbv_id:
  case type2t::fixedbv_id:
    throw refusedt{constructt::floating_point, "a floating-point type"};
  case type2t::array_id:
    throw refusedt{constructt::array, "an array"};
  case type2t::struct_id:
    throw refusedt{constructt::structure, "a structure"};
  case type2t::union_id:
    throw refusedt{constructt::structure, "a union"};
  case type2t::code_id:
    throw refusedt{constructt::function_pointer, "a function as a value"};
  default:
    throw refusedt{
      constructt::expression, "a value of type " + get_type_id(type)};
  }
}

BigInt size_of(const type2tc &type, const namespacet &ns)
{
  if (has_run_time_size(type))
    throw refusedt{
      constructt::array, "a step over arrays whose size is known at run time"};
  return type_byte_size(type, &ns);
}

bool is_structure(const type2tc &type, const namespacet &ns)
{
  const type2tc followed = ns.follow(type);
  return is_struct_type(followed) || is_union_type(followed);
}

bool has_run_time_size(const type2tc &type)
{
  return is_array_type(type) &&
         (!is_constant_int2t(to_array_type(type).array_size) ||
          has_run_time_size(to_array_type(type).subtype));
}

BigInt pointee_size(const type2tc &pointer, const namespacet &ns)
{
  const type2tc pointee = ns.follow(to_pointer_type(pointer).subtype);
  if (is_empty_type(pointee) || is_code_type(pointee))
    return 1;
  return size_of(pointee, ns);
}

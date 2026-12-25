#include <goto2gil/gil.h>

namespace gil
{
exprt integer(const BigInt &n)
{
  return {exprt::kindt::integer, n, "", {}};
}

exprt string(const std::string &s)
{
  return {exprt::kindt::string, 0, s, {}};
}

exprt location(const std::string &name)
{
  return {exprt::kindt::location, 0, name, {}};
}

std::string block_name(const std::string &name)
{
  return "$loc_" + name;
}

exprt boolean(bool b)
{
  return {exprt::kindt::boolean, b ? 1 : 0, "", {}};
}

exprt undefined()
{
  return {exprt::kindt::undefined, 0, "", {}};
}

exprt variable(const std::string &name)
{
  return {exprt::kindt::variable, 0, name, {}};
}

exprt list(const std::vector<exprt> &elements)
{
  return {exprt::kindt::list, 0, "", elements};
}

exprt logical_not(const exprt &e)
{
  return {exprt::kindt::logical_not, 0, "", {e}};
}

exprt conjunction(const exprt &a, const exprt &b)
{
  return {exprt::kindt::conjunction, 0, "", {a, b}};
}

exprt at_most(const exprt &a, const exprt &b)
{
  return {exprt::kindt::at_most, 0, "", {a, b}};
}

} // namespace gil

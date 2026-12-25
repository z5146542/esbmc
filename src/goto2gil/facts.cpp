#include <goto2gil/facts.h>
#include <goto2gil/types.h>
#include <irep2/irep2_utils.h>
#include <nlohmann/json.hpp>

namespace
{
using jsont = nlohmann::ordered_json;

class factst
{
public:
  factst(const front_end_factst &facts, const namespacet &ns)
    : facts(facts), ns(ns)
  {
  }

  /// The runtime's name of an integer's type, "_Bool" or "void", or an object
  /// that says what else it is
  jsont type(const type2tc &unresolved) const
  {
    if (is_pointer_type(unresolved))
      return {{"pointer", type(to_pointer_type(unresolved).subtype)}};
    const type2tc followed = ns.follow(unresolved);
    if (is_array_type(followed))
    {
      // The front end's type for what is declared and not defined is an array
      // too.
      const array_type2t &array = to_array_type(followed);
      if (array.size_is_infinite)
        return {{"other", "a type that is not complete"}};
      if (has_run_time_size(followed))
        return {{"other", "an array whose length is only known at run time"}};
      return {
        {"array", type(array.subtype)},
        {"length", number(to_constant_int2t(array.array_size).value)}};
    }
    if (is_struct_type(followed))
      return structure("struct", to_struct_type(followed).name);
    if (is_union_type(followed))
      return structure("union", to_union_type(followed).name);
    try
    {
      const c_typet known = type_of(followed, ns);
      if (known.kind == c_typet::kindt::none)
        return "void";
      return known.kind == c_typet::kindt::boolean ? "_Bool" : known.name;
    }
    catch (const refusedt &r)
    {
      return {{"other", r.detail}};
    }
  }

  jsont structure(const front_end_factst::structuret &s) const
  {
    jsont out = {{"name", s.tag}, {"kind", s.is_union ? "union" : "struct"}};
    if (!s.known)
    {
      out["refused"] = true;
      return out;
    }
    out["size"] = number(s.size);
    out["align"] = number(s.align);
    out["fields"] = jsont::array();
    for (const auto &f : s.fields)
    {
      jsont field = {{"name", f.name}};
      if (f.offset)
        field["offset"] = number(*f.offset);
      else
        field["bit_field"] = true;
      field["type"] = type(f.type);
      out["fields"].push_back(field);
    }
    return out;
  }

  jsont function(const translationt::functiont &f) const
  {
    const symbolt &symbol = *ns.lookup(f.id);
    const code_type2t &code = to_code_type(symbol.get_type2());
    jsont out = {
      {"name", symbol.name.as_string()},
      {"procedure", f.procedure},
      {"refused", f.refused}};
    if (f.declared)
      out["declared"] = true;
    out["parameters"] = jsont::array();
    for (std::size_t i = 0; i < code.arguments.size(); ++i)
    {
      jsont parameter = {{"name", name(code, i)}};
      if (!f.declared)
        parameter["variable"] = f.parameters.at(i);
      parameter["type"] = type(code.arguments[i]);
      out["parameters"].push_back(parameter);
    }
    out["result"] = type(code.ret_type);
    // The procedure of a refused function has no annotation.
    if (!f.refused)
      for (const auto &[id, variable] : f.variables)
        out["variables"].push_back(
          {{"variable", variable},
           {"type", type(ns.lookup(id)->get_type2())}});
    return out;
  }

  jsont global(const globalst::objectt &object) const
  {
    // A constant structure without a name is an object too.
    const std::string name = ns.lookup(object.variable)->name.as_string();
    const bool unnamed = name.find("$compound-literal$") != std::string::npos;
    jsont out = {
      {"name", unnamed ? "" : name},
      {"location", gil::block_name(object.name)}};
    if (!object.function.empty())
      out["in"] = ns.lookup(object.function)->name.as_string();
    out["type"] = type(object.type);
    out["size"] = number(size_of(object.type, ns));
    out["constant"] = object.constant.value();
    return out;
  }

  /// A string literal's elements as memory holds them, the low byte first
  jsont string(const globalst::objectt &object) const
  {
    jsont bytes = jsont::array();
    for (const expr2tc &element :
         to_constant_array2t(object.value).datatype_members)
    {
      BigInt rest = to_constant_int2t(element).value;
      const unsigned width = element->type->get_width();
      if (rest < 0)
        rest += BigInt::power2(width);
      for (unsigned bit = 0; bit < width; bit += 8, rest /= 256)
        bytes.push_back(number(rest % 256));
    }
    return {{"location", gil::block_name(object.name)}, {"bytes", bytes}};
  }

private:
  const front_end_factst &facts;
  const namespacet &ns;

  static jsont number(const BigInt &n)
  {
    if (n < 0 || !n.is_uint64())
      throw std::logic_error("a size that no JSON number has");
    return n.to_uint64();
  }

  std::string name(const code_type2t &code, std::size_t parameter) const
  {
    const irep_idt &id = code.argument_names.at(parameter);
    const symbolt *symbol = id.empty() ? nullptr : ns.lookup(id);
    return symbol ? symbol->name.as_string() : "";
  }

  jsont structure(const char *kind, const irep_idt &id) const
  {
    for (const front_end_factst::structuret &s : facts.structures)
      if (s.id == id)
        return {{kind, s.tag}};
    return {
      {"other",
       "a structure or a union that has no tag, is not defined, or is declared "
       "in a function"}};
  }
};
} // namespace

std::string facts_text(
  const translationt &translation,
  const front_end_factst &facts,
  const namespacet &ns)
{
  const factst fact(facts, ns);
  std::vector<jsont> structures, functions, globals, strings;
  for (const auto &structure : facts.structures)
    structures.push_back(fact.structure(structure));
  for (const auto &function : translation.functions)
    functions.push_back(fact.function(function));
  for (const globalst::objectt &object : translation.globals.all())
    if (object.variable.empty())
      strings.push_back(fact.string(object));
    else
      globals.push_back(fact.global(object));

  // One fact a line
  const auto list = [](const std::string &name, const std::vector<jsont> &all) {
    std::string out = "\"" + name + "\": [";
    for (std::size_t i = 0; i < all.size(); ++i)
      out += (i ? ",\n  " : "\n  ") + all[i].dump();
    return out + "]";
  };
  return "{" + list("structures", structures) + ",\n" +
         list("functions", functions) + ",\n" + list("globals", globals) +
         ",\n" + list("strings", strings) + "}\n";
}

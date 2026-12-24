#include <goto2gil/names.h>
#include <goto2gil/print.h>
#include <goto2gil/runtime.h>

#include <cctype>

std::string gil_name(const std::string &name)
{
  std::string out;
  for (unsigned char c : name)
    out += std::isalnum(c) ? static_cast<char>(c) : '_';
  if (out.empty() || !std::isalpha(static_cast<unsigned char>(out[0])))
    out = "v" + out;
  if (gil::is_keyword(out))
    out += "_";
  return out;
}

static std::string source_name(const irep_idt &id, const namespacet &ns)
{
  if (const symbolt *symbol = ns.lookup(id))
    if (!symbol->name.empty())
      return symbol->name.as_string();
  const std::string text = id.as_string();
  return text.substr(text.find_last_of("@:") + 1);
}

std::string unique_name(const std::string &base, std::set<std::string> &used)
{
  std::string name = base;
  for (unsigned n = 2; !used.insert(name).second; ++n)
    name = base + "_" + std::to_string(n);
  return name;
}

procedure_namest::procedure_namest(const namespacet &ns) : ns(ns)
{
  for (const runtime_proct &proc : runtime::all())
    used.insert(proc.name);
}

std::string procedure_namest::start()
{
  return unique_name("main", used);
}

std::string procedure_namest::operator()(const irep_idt &function)
{
  auto [it, added] = names.emplace(function, "");
  if (added)
    it->second = unique_name(gil_name(source_name(function, ns)), used);
  return it->second;
}

local_namest::local_namest(const namespacet &ns) : ns(ns), used({"ret"})
{
}

std::string local_namest::variable(const irep_idt &symbol)
{
  auto [it, added] = variables.emplace(symbol, "");
  if (added)
    it->second = unique_name(gil_name(source_name(symbol, ns)), used);
  return it->second;
}

std::string local_namest::temporary()
{
  return unique_name("t" + std::to_string(temporaries++), used);
}

std::string local_namest::label_of(const void *target)
{
  auto [it, added] = targets.emplace(target, "");
  if (added)
    it->second = label();
  return it->second;
}

std::string local_namest::label()
{
  return "l" + std::to_string(labels++);
}

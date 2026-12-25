#include <goto2gil/print.h>
#include <util/arith/mp_arith.h>

#include <algorithm>
#include <set>
#include <sstream>
#include <stdexcept>

namespace gil
{
namespace
{
std::string quoted(const std::string &s)
{
  std::string out = "\"";
  for (char c : s)
  {
    if (c == '\n')
      out += "\\n";
    else if (c == '\t')
      out += "\\t";
    else
    {
      if (c == '"' || c == '\\')
        out += '\\';
      out += c;
    }
  }
  return out + "\"";
}

// The name that Gillian gives to the block of a global object
std::string block_name(const std::string &name)
{
  return "$loc_" + name;
}

std::string text(const exprt &e);

std::string separated(const std::vector<exprt> &es)
{
  std::string out;
  for (const exprt &e : es)
    out += (out.empty() ? "" : ", ") + text(e);
  return out;
}

std::string infix(const exprt &e, const std::string &op)
{
  return "(" + text(e.operands[0]) + " " + op + " " + text(e.operands[1]) + ")";
}

std::string text(const exprt &e)
{
  switch (e.kind)
  {
  case exprt::kindt::integer:
    return integer2string(e.number) + "i";
  case exprt::kindt::string:
    return quoted(e.text);
  case exprt::kindt::location:
    return block_name(e.text);
  case exprt::kindt::boolean:
    return e.number.is_zero() ? "false" : "true";
  case exprt::kindt::undefined:
    return "undefined";
  case exprt::kindt::variable:
    return e.text;
  case exprt::kindt::list:
    return e.operands.empty() ? "{{ }}" : "{{ " + separated(e.operands) + " }}";
  case exprt::kindt::logical_not:
    return "(not " + text(e.operands[0]) + ")";
  case exprt::kindt::conjunction:
    return infix(e, "and");
  case exprt::kindt::at_most:
    return infix(e, "i<=");
  }
  throw std::logic_error("unknown GIL expression");
}

std::string text(const commandt &c)
{
  switch (c.kind)
  {
  case commandt::kindt::skip:
    return "skip";
  case commandt::kindt::assign:
    return c.target + " := " + text(c.operands[0]);
  case commandt::kindt::call:
    return c.target + " := " + quoted(c.callee) + "(" + separated(c.operands) +
           ")";
  case commandt::kindt::action:
    return c.target + " := [" + c.callee + "](" + separated(c.operands) + ")";
  case commandt::kindt::fresh:
    return c.target + " := fresh_svar()";
  case commandt::kindt::assume_int:
    return "assume_type (" + c.target + ", Int)";
  case commandt::kindt::assume:
    return "assume (" + text(c.operands[0]) + ")";
  case commandt::kindt::assert_:
    return "assert (" + text(c.operands[0]) + ")";
  case commandt::kindt::fail:
    return "fail[" + c.callee + "](" + separated(c.operands) + ")";
  case commandt::kindt::jump:
    return "goto " + c.then_label;
  case commandt::kindt::conditional:
    return "goto [" + text(c.operands[0]) + "] " + c.then_label + " " +
           c.else_label;
  case commandt::kindt::return_:
    return "return";
  }
  throw std::logic_error("unknown GIL command");
}

// The column that commands start in, unless their label is longer.
std::string margin(const std::string &label)
{
  std::string out = label.empty() ? "" : "  " + label + ":";
  out.resize(
    std::max<std::size_t>(out.size() + (label.empty() ? 0 : 1), 8), ' ');
  return out;
}

void print(const proct &p, std::ostream &out)
{
  out << "proc " << p.name << "(";
  for (std::size_t i = 0; i < p.parameters.size(); ++i)
    out << (i ? ", " : "") << p.parameters[i];
  out << ") {\n";

  unsigned line = 0;
  for (std::size_t i = 0; i < p.commands.size(); ++i)
  {
    const commandt &c = p.commands[i];
    if (c.line && c.line != line)
    {
      line = c.line;
      out << margin("") << "(* line " << line << " *)\n";
    }
    for (std::size_t l = 0; l + 1 < c.labels.size(); ++l)
      out << margin(c.labels[l]) << "skip;\n";
    out << margin(c.labels.empty() ? "" : c.labels.back()) << text(c)
        << (i + 1 < p.commands.size() ? ";\n" : "\n");
  }
  out << "};\n";
}
} // namespace

std::string print(const programt &program)
{
  std::ostringstream out;
  if (!program.globals.empty())
  {
    out << "#begin_init_data\n[";
    for (std::size_t i = 0; i < program.globals.size(); ++i)
      out << (i ? ",\n " : "")
          << "{\"loc\": " << quoted(block_name(program.globals[i]))
          << ", \"kind\": \"var\", \"name\": " << quoted(program.globals[i])
          << "}";
    out << "]\n#end_init_data\n";
  }
  out << "import ";
  for (std::size_t i = 0; i < program.imports.size(); ++i)
    out << (i ? ", " : "") << quoted(program.imports[i]);
  out << ";\n";
  for (const proct &p : program.procs)
  {
    out << "\n";
    print(p, out);
  }
  return out.str();
}

bool is_keyword(const std::string &name)
{
  // The keyword table of GIL's lexer, GIL_Lexer.mll in GillianCore. A word that
  // is missing here makes Gillian refuse the file; it cannot change a meaning.
  static const std::set<std::string> keywords = {
    "Undefined",     "Null",          "Empty",         "None",
    "Bool",          "Int",           "Num",           "Str",
    "Obj",           "List",          "Type",          "Set",
    "undefined",     "null",          "empty",         "true",
    "True",          "false",         "False",         "nan",
    "inf",           "nil",           "and",           "or",
    "m_atan2",       "not",           "isNaN",         "m_abs",
    "m_acos",        "m_asin",        "m_atan",        "m_ceil",
    "m_cos",         "m_exp",         "m_floor",       "m_log",
    "m_round",       "m_sgn",         "m_sin",         "m_sqrt",
    "m_tan",         "is_int",        "as_int",        "as_num",
    "num_to_string", "num_to_int",    "num_to_uint16", "num_to_int32",
    "num_to_uint32", "string_to_num", "car",           "cdr",
    "set_to_list",   "typeOf",        "exists",        "skip",
    "args",          "goto",          "with",          "apply",
    "PHI",           "return",        "throw",         "extern",
    "par",           "none",          "emp",           "types",
    "forall",        "abstract",      "pure",          "pred",
    "nounfold",      "facts",         "guard",         "fold",
    "unfold",        "unfold_all",    "symb_exec",     "if",
    "then",          "else",          "macro",         "invariant",
    "consume",       "produce",       "assert",        "assume",
    "assume_type",   "fresh_svar",    "bind",          "existentials",
    "sep_assert",    "branch",        "use_subst",     "axiomatic",
    "incomplete",    "lemma",         "variant",       "spec",
    "bispec",        "normal",        "error",         "fail",
    "trusted",       "proc",          "import",        "verify"};
  return keywords.count(name) > 0;
}
} // namespace gil

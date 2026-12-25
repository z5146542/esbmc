#include <goto2gil/runtime.h>

#include <map>

namespace runtime
{
const runtime_proct load = {"i__load", 2};
const runtime_proct store = {"i__store", 3};
const runtime_proct cast = {"i__unops_cast", 2};
const runtime_proct value_of_bool = {"i__value_of_bool", 1};
const runtime_proct bool_of_value = {"i__bool_of_value", 1};
const runtime_proct address = {"i__cheri_address_get", 1};
const runtime_proct allocate = {"i__malloc", 1};
const runtime_proct release = {"i__free", 1, true};
const runtime_proct copy = {"i__memcpy", 3};
const runtime_proct make_global = {"i__global_make", 2};
const runtime_proct finish_global = {"i__global_finish", 1};
const runtime_proct global = {"i__global", 3};

const char *const null_action = "NULL";
const char *const exit_name = "gil_exit";
const char *const annotation_name = "__builtin_annot";

namespace
{
const std::map<expr2t::expr_ids, runtime_proct> operations = {
  {expr2t::add_id, {"i__binops_add", 2}},
  {expr2t::sub_id, {"i__binops_sub", 2}},
  {expr2t::mul_id, {"i__binops_mul", 2}},
  {expr2t::div_id, {"i__binops_div", 2}},
  {expr2t::modulus_id, {"i__binops_mod", 2}},
  {expr2t::shl_id, {"i__binops_leftshift", 2}},
  {expr2t::ashr_id, {"i__binops_rightshift", 2}},
  {expr2t::lshr_id, {"i__binops_rightshift", 2}},
  {expr2t::bitand_id, {"i__binops_bitwiseand", 2}},
  {expr2t::bitor_id, {"i__binops_bitwiseor", 2}},
  {expr2t::bitxor_id, {"i__binops_bitwisexor", 2}},
  {expr2t::equality_id, {"i__binops_cmp_eq", 2}},
  {expr2t::notequal_id, {"i__binops_cmp_neq", 2}},
  {expr2t::lessthan_id, {"i__binops_cmp_lt", 2}},
  {expr2t::lessthanequal_id, {"i__binops_cmp_leq", 2}},
  {expr2t::greaterthan_id, {"i__binops_cmp_ge", 2}},
  {expr2t::greaterthanequal_id, {"i__binops_cmp_geq", 2}}};

const std::map<std::string, runtime_proct> functions = {
  {"gil_malloc", allocate},
  {"gil_free", release},
  {"gil_realloc", {"realloc", 2}},
  {"gil_trap", {"i__trap", 0}},
  {"abort", {"abort", 0}},
  {"calloc", {"calloc", 2}},
  {"memcpy", copy},
  {"memmove", {"i__memmove", 3}},
  {"memset", {"memset", 3}},
  {"strcmp", {"strcmp", 2}},
  {"strcpy", {"strcpy", 2}},
  {"strlen", {"strlen", 1}},
  {"__builtin_cheri_address_get", {"i__cheri_address_get", 1}},
  {"__builtin_cheri_address_set", {"i__cheri_address_set", 2}},
  {"__builtin_cheri_base_get", {"i__cheri_base_get", 1}},
  {"__builtin_cheri_bounds_set", {"i__cheri_bounds_set", 2}},
  {"__builtin_cheri_bounds_set_exact", {"i__cheri_bounds_set_exact", 2}},
  {"__builtin_cheri_length_get", {"i__cheri_length_get", 1}},
  {"__builtin_cheri_offset_get", {"i__cheri_offset_get", 1}},
  {"__builtin_cheri_perms_and", {"i__cheri_perms_and", 2}},
  {"__builtin_cheri_perms_get", {"i__cheri_perms_get", 1}},
  {"__builtin_cheri_tag_clear", {"i__cheri_tag_clear", 1}},
  {"__builtin_cheri_tag_get", {"i__cheri_tag_get", 1}},
  // A declaration of the program's own: whether one permission is there, by
  // its place in the order load, store, load and store of a capability, store
  // of a local capability, global.
  {"i__builtin_cheri_perms_get", {"i__builtin_cheri_perms_get", 2}}};
} // namespace

const std::vector<std::string> &imports()
{
  static const std::vector<std::string> files = {
    "unops_common.gil",
    "binops_common.gil",
    "internals.gil",
    "stdlib_cap256.gil",
    "cheri_purecap_uncompressed.gil",
    "string_common.gil"};
  return files;
}

const runtime_proct *operation(expr2t::expr_ids id)
{
  auto it = operations.find(id);
  return it == operations.end() ? nullptr : &it->second;
}

const runtime_proct *function(const std::string &name)
{
  auto it = functions.find(name);
  return it == functions.end() ? nullptr : &it->second;
}

const std::string &prelude()
{
  // The new names reach everything the program calls so, a structure's member
  // or a local variable as well as the function. That changes no meaning: each
  // use of the name is renamed with its declaration. It would only clash with a
  // name of the program's own that begins with gil_.
  static const std::string text =
    "#include <sys/cdefs.h>\n"
    // CheriBSD's <stdlib.h> names an old version of qsort_r with an asm outside
    // any function, which the front end refuses. A declaration takes its place.
    "#undef __sym_compat\n"
    "#define __sym_compat(sym, impl, verid) struct __hack\n"
    "#define exit gil_exit\n"
    "#define free gil_free\n"
    "#define malloc gil_malloc\n"
    "#define realloc gil_realloc\n"
    "void gil_trap(void);\n"
    "#define __builtin_trap() gil_trap()\n"
    "void __builtin_annot(const char *);\n";
  return text;
}

std::vector<runtime_proct> all()
{
  std::vector<runtime_proct> procs = {
    load,
    store,
    cast,
    value_of_bool,
    bool_of_value,
    address,
    make_global,
    finish_global,
    global};
  for (const auto &[id, proc] : operations)
    procs.push_back(proc);
  for (const auto &[name, proc] : functions)
    procs.push_back(proc);
  return procs;
}
} // namespace runtime

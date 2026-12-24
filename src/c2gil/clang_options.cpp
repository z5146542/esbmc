#include <c2gil/clang_options.h>

const std::vector<std::string> &clang_options()
{
  // The front end's own options come first, so these win. It defines a macro
  // for each of these built-ins that turns it into an expression over ESBMC's
  // model of a capability, or into a constant.
  static const std::vector<std::string> options = {
    "-target",
    "riscv64-unknown-freebsd",
    "-march=rv64gcxcheri",
    "-mabi=l64pc128d",
    "-mno-relax",
    // The front end passes -cheri=128, which only MIPS has a use for.
    "-Qunused-arguments",
    "-U__builtin_cheri_base_get",
    "-U__builtin_cheri_bounds_set",
    "-U__builtin_cheri_flags_get",
    "-U__builtin_cheri_length_get",
    "-U__builtin_cheri_perms_get",
    "-U__builtin_cheri_sealed_get",
    "-U__builtin_cheri_tag_get",
    "-U__builtin_cheri_top_get",
    "-U__builtin_cheri_type_get"};
  return options;
}

#ifndef ESBMC_GOTO2GIL_RUNTIME_H
#define ESBMC_GOTO2GIL_RUNTIME_H

#include <irep2/irep2_expr.h>

#include <string>
#include <vector>

/// A procedure of the runtime, the .gil files that a translated program
/// imports. runtime.cpp is the only file with their names.
struct runtime_proct
{
  const char *name;
  unsigned arguments;
  /// The answer replaces the argument, if that is a variable: free() answers
  /// its argument with the tag cleared.
  bool replaces_argument = false;
};

namespace runtime
{
extern const runtime_proct load;          // (address, type)
extern const runtime_proct store;         // (address, value, type)
extern const runtime_proct cast;          // (type or pointee's size, value)
extern const runtime_proct value_of_bool; // (GIL boolean): 0 or 1, an int
extern const runtime_proct bool_of_value; // (integer): a GIL boolean
extern const runtime_proct address;       // (capability)
extern const runtime_proct allocate;      // (bytes)
extern const runtime_proct release;       // (capability)
extern const runtime_proct copy;          // (to, from, bytes)

// A global object, by its location. make_global() makes a block of zeros and
// answers a capability that can write to it. After finish_global() nothing can
// free the block. The capability of a constant object cannot write to it.
extern const runtime_proct make_global;   // (location, bytes)
extern const runtime_proct finish_global; // (location)
extern const runtime_proct global;        // (location, bytes, whether constant)

/// The memory action that gives NULL, the only one a program names
extern const char *const null_action;

/// The files to import
const std::vector<std::string> &imports();

/// The procedure of a binary operator, or null
const runtime_proct *operation(expr2t::expr_ids id);

/// The procedure of a C function that has no body in the program, or null.
/// @p name is the function's after prelude().
const runtime_proct *function(const std::string &name);

/// What exit() is called after prelude()
extern const char *const exit_name;

/// The function whose calls are annotations, texts for Gillian. The prelude
/// declares it, and it is no procedure of the runtime.
extern const char *const annotation_name;

/// C text to include before the program. The front end gives malloc, realloc,
/// free, exit and __builtin_trap a meaning of its own, where the translation
/// needs each to stay a call.
const std::string &prelude();

/// Every procedure that a translated program can call
std::vector<runtime_proct> all();
} // namespace runtime

#endif

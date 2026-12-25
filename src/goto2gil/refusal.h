#ifndef ESBMC_GOTO2GIL_REFUSAL_H
#define ESBMC_GOTO2GIL_REFUSAL_H

#include <util/irep/location.h>

#include <stdexcept>
#include <string>
#include <vector>

/// What a program can contain that has no translation. A test asks for one of
/// these by its name (construct_name()) and its line, not for a text.
enum class constructt
{
  annotation,
  array,
  assume_false,
  attribute,
  bit_field,
  exit,
  expression,
  floating_point,
  function_pointer,
  global_variable,
  instruction,
  int128,
  integer_to_pointer,
  layout,
  main_parameters,
  nondet_pointer,
  no_main,
  operation,
  output,
  qualifier,
  scope,
  statement,
  structure,
  undefined_function,
  variadic_function
};

const char *construct_name(constructt construct);

/// One place where the program has a construct without a translation
struct refusalt
{
  constructt construct;
  std::string detail;
  locationt location;

  /// file:line: refused [construct]: detail
  std::string text() const;
};

/// file:line, or what of it is known
std::string place(const locationt &location);

/// The texts of @p refusals, one on each line
std::string text(const std::vector<refusalt> &refusals);

/// Thrown where the construct is met. The place is filled in by the caller that
/// knows the instruction.
struct refusedt
{
  constructt construct;
  std::string detail;
};

/// For a function without a body that the runtime does not have either
refusedt undefined_function(const std::string &name);

/// The translation's failure, with every refusal and not only the first
class goto2gil_unsupported : public std::runtime_error
{
public:
  explicit goto2gil_unsupported(const std::vector<refusalt> &refusals);

  const std::vector<refusalt> refusals;
};

#endif

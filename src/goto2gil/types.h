#ifndef ESBMC_GOTO2GIL_TYPES_H
#define ESBMC_GOTO2GIL_TYPES_H

#include <big-int/bigint.hh>
#include <irep2/irep2.h>
#include <util/symtab/namespace.h>

#include <string>

/// What the translation needs to know of a C type
struct c_typet
{
  enum class kindt
  {
    none, // void
    boolean,
    integer,
    capability
  };

  kindt kind;
  /// The runtime's name of the type of a value of it. A boolean's value is an
  /// int, 0 or 1.
  std::string name;
  /// The runtime's name of the type that memory holds it at, which differs only
  /// for a boolean
  std::string stored;
  /// The range of an integer or a boolean
  BigInt low, high;

  bool operator==(const c_typet &other) const
  {
    return kind == other.kind && name == other.name;
  }
};

/// The record of @p type, or a refusal
c_typet type_of(const type2tc &type, const namespacet &ns);

/// The bytes of @p type, or a refusal if they are only known at run time
BigInt size_of(const type2tc &type, const namespacet &ns);

/// Whether @p type is a structure or a union
bool is_structure(const type2tc &type, const namespacet &ns);

/// Whether @p type is an array with a length that is only known at run time
bool has_run_time_size(const type2tc &type);

/// The bytes that adding 1 to a pointer of type @p pointer moves it by. A
/// pointer to void or to a function moves by one, as in GNU C.
BigInt pointee_size(const type2tc &pointer, const namespacet &ns);

#endif

#ifndef ESBMC_GOTO2GIL_FACTS_H
#define ESBMC_GOTO2GIL_FACTS_H

#include <goto2gil/goto2gil.h>

#include <string>

/// What a specification needs to know of a program to name a part of it, as
/// JSON: the structures and unions with a tag, the functions, the global
/// variables and the string literals.
std::string facts_text(
  const translationt &translation,
  const front_end_factst &facts,
  const namespacet &ns);

#endif

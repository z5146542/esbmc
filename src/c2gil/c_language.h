#ifndef ESBMC_C2GIL_C_LANGUAGE_H
#define ESBMC_C2GIL_C_LANGUAGE_H

#include <clang-c-frontend/clang_c_language.h>
#include <goto2gil/refusal.h>

#include <map>

/// ESBMC's C front end. It leaves some constructs out of the GOTO program and
/// says nothing, so they are looked for in clang's tree.
class c2gil_languaget : public clang_c_languaget
{
public:
  bool parse(const std::string &path) override;

  languaget *new_language() const override
  {
    return new c2gil_languaget();
  }

  /// What was left out, by the function that has it. A function that runs
  /// before or after main() counts as main()'s.
  const std::multimap<irep_idt, refusalt> &left_out() const
  {
    return refusals;
  }

private:
  std::multimap<irep_idt, refusalt> refusals;
};

languaget *new_c2gil_language();

#endif

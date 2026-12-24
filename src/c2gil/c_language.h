#ifndef ESBMC_C2GIL_C_LANGUAGE_H
#define ESBMC_C2GIL_C_LANGUAGE_H

#include <clang-c-frontend/clang_c_language.h>
#include <goto2gil/goto2gil.h>

#include <map>

/// ESBMC's C front end. It leaves some constructs out of the GOTO program, and
/// computes the layout of a structure by rules of its own, which do not always
/// give clang's. It says nothing of either, so clang's tree is asked.
class c2gil_languaget : public clang_c_languaget
{
public:
  bool parse(const std::string &path) override;

  languaget *new_language() const override
  {
    return new c2gil_languaget();
  }

  /// What was left out, by the function that has it, where one that runs before
  /// or after main() counts as main()'s; and the types of @p context that do
  /// not have clang's layout.
  front_end_factst facts(const contextt &context) const;

  /// Clang's layout of a structure or a union
  struct layoutt
  {
    BigInt bytes;
    /// In bits, and -1 for a bit-field, which is refused by itself
    std::vector<BigInt> offsets;
  };

private:
  std::multimap<irep_idt, refusalt> refusals;
  /// By the place of the type's definition
  std::multimap<std::string, layoutt> layouts;
  std::map<irep_idt, bool> globals;
  std::multimap<irep_idt, front_end_factst::jump_backt> jumps_back;
};

languaget *new_c2gil_language();

#endif

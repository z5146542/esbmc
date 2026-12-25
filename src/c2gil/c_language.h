#ifndef ESBMC_C2GIL_C_LANGUAGE_H
#define ESBMC_C2GIL_C_LANGUAGE_H

#include <clang-c-frontend/clang_c_language.h>
#include <goto2gil/goto2gil.h>

#include <map>
#include <set>
#include <string>
#include <vector>

/// ESBMC's C front end. It leaves some constructs out of the GOTO program, and
/// computes the layout of a structure by rules of its own, which do not always
/// give clang's. It says nothing of either, so clang's tree is asked.
class c2gil_languaget : public clang_c_languaget
{
public:
  bool parse(const std::string &path) override;

  /// The front end wants a function that a run begins with. With the option
  /// all_functions it gets an empty one, which is not the program's.
  bool final(contextt &context) override;

  static constexpr const char *all_functions = "all-functions";

  languaget *new_language() const override
  {
    return new c2gil_languaget();
  }

  /// What was left out, the functions of the file, and the types of @p context
  /// that do not have clang's layout
  front_end_factst facts(const contextt &context) const;

  /// Clang's layout of a structure or a union
  struct layoutt
  {
    BigInt bytes, align;
    /// In bits, and -1 for a bit-field, which is refused by itself
    std::vector<BigInt> offsets;
    /// Empty if it has none, or if it is declared in a function
    std::string tag;
    /// Of the members, empty for an anonymous structure or union
    std::vector<std::string> names;
  };

private:
  std::vector<irep_idt> functions;
  std::multimap<irep_idt, refusalt> refusals;
  /// By the place of the type's definition
  std::multimap<std::string, layoutt> layouts;
  /// Of the types that are declared in functions
  std::set<std::string> local_tags;
  std::multimap<irep_idt, front_end_factst::undefined_uset> undefined;
  std::map<irep_idt, global_declarationt> globals;
  std::multimap<irep_idt, front_end_factst::jump_backt> jumps_back;
};

languaget *new_c2gil_language();

#endif

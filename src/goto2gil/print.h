#ifndef ESBMC_GOTO2GIL_PRINT_H
#define ESBMC_GOTO2GIL_PRINT_H

#include <goto2gil/gil.h>

namespace gil
{
/// The program as the text of a .gil file. This is the only code that writes
/// GIL.
std::string print(const programt &program);

/// Whether GIL gives @p name a meaning of its own, so that it can be neither a
/// variable nor a label.
bool is_keyword(const std::string &name);
} // namespace gil

#endif

#ifndef ESBMC_C2GIL_CLANG_OPTIONS_H
#define ESBMC_C2GIL_CLANG_OPTIONS_H

#include <string>
#include <vector>

/// What clang is given for every program: the target, 64-bit RISC-V with
/// 16-byte capabilities as every pointer, and the CHERI built-ins as calls.
const std::vector<std::string> &clang_options();

#endif

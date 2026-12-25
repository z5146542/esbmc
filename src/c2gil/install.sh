#!/usr/bin/env bash
# Builds c2gil, without the rest of ESBMC, and installs it under PREFIX. See
# README.md for what it needs.
#
# usage: install.sh ARCHIVES BUILD PREFIX [option of cmake]...
#        ARCHIVES has the two archives, and BUILD is a directory to build in.
#        JOBS compiles run at once, 4 unless it is set.
set -eu

[ $# -ge 3 ] || { echo "usage: install.sh ARCHIVES BUILD PREFIX [option]..."; exit 2; }
source=$(cd "$(dirname "$0")/../.." && pwd)
archives=$(cd "$1" && pwd)
mkdir -p "$2" "$3"
build=$(cd "$2" && pwd)
prefix=$(cd "$3" && pwd)
shift 3

cd "$archives"
sha256sum -c "$source/src/c2gil/archives.sha256"

cd "$build"
[ -d clang-cheri-17 ] || cmake -E tar xf "$archives/clang-cheri-17.zip"
cmake -E tar xf "$archives/sysroot-riscv64-purecap.zip" -- \
  sysroot-riscv64-purecap/usr/include

# ESBMC's build downloads these two, and c2gil has no use for them. An empty CPM
# file would be downloaded again.
mkdir -p unused/cpm
touch unused/CMakeLists.txt
echo '# unused' > unused/cpm/CPM_0.38.1.cmake

# A header of LLVM 17 uses uint64_t without including it. The sysroot is where
# the installed compiler looks for the headers of the C library.
cmake -G Ninja -S "$source" -B "$build/esbmc" \
  -DCMAKE_BUILD_TYPE=Release \
  "-DCMAKE_CXX_FLAGS=-include cstdint" \
  -DESBMC_CHERI=On \
  -DLLVM_DIR="$build/clang-cheri-17/lib/cmake/llvm" \
  -DClang_DIR="$build/clang-cheri-17/lib/cmake/clang" \
  -DESBMC_CHERI_PURECAP_SYSROOT="$prefix/share/c2gil/sysroot" \
  -DESBMC_CHERI_HYBRID_SYSROOT="$prefix/share/c2gil/sysroot" \
  -DDOWNLOAD_DEPENDENCIES=On \
  -DFETCHCONTENT_SOURCE_DIR_CHERI_COMPRESSED_CAP="$build/unused" \
  -DCPM_SOURCE_CACHE="$build/unused" \
  -DESBMC_BUNDLE_LIBC=Off \
  -DENABLE_BUNDLE_LIBC_32BIT=Off \
  -DENABLE_LIBM=Off \
  -DENABLE_BITWUZLLOB=Off \
  -DENABLE_NEUROSYM=Off \
  -DBUILD_TESTING=Off \
  "$@"
cmake --build "$build/esbmc" --target c2gil -j "${JOBS:-4}"

install -D -m 755 "$build/esbmc/src/c2gil/c2gil" "$prefix/bin/c2gil"
cmake -E copy_directory "$build/sysroot-riscv64-purecap/usr/include" \
  "$prefix/share/c2gil/sysroot/usr/include"
echo "installed: $prefix/bin/c2gil"

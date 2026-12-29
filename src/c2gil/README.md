# c2gil

`c2gil` compiles one file of CHERI C to GIL, the language of
[Gillian](https://github.com/z5146542/Gillian). It is ESBMC's C front end with a
translation of its own, `src/goto2gil/`, and has none of ESBMC's solvers.
Gillian's CHERI instance, `Gillian-CHERI/`, runs what it prints.

    c2gil program.c -o program.gil

Without `-o` the translation goes to the standard output. `-I` and `-D` are as for
a C compiler, `-W c,OPTION` passes any option on to clang, and `--list-runtime`
prints the procedures of the runtime that a translation can call, each with its
number of arguments. The status is 0, 1 if the program is refused or is no valid
C, 64 for an option that `c2gil` does not know, and 70 for an internal error.

The translation has what `main()` reaches, and begins by setting the global
variables. `--all-functions` is for proofs of one function at a time:

- Every function of the file is translated, and what they reach in the headers.
  No `main()` is needed.
- Nothing sets the global variables. A specification has to say what they hold.
- A function that has no translation becomes a procedure that fails, with the
  reasons, and the others are kept. The status is then 2. A constructor, or
  anything else that is refused outside the functions, still refuses the file.
- A call of a function that the file only declares is kept, for a specification
  of that function. Without the option it is refused.

`--facts FILE` writes what a specification needs to know to name a part of the
program, as JSON:

- `structures`: the size, the alignment and the fields of each structure and
  union that has a tag and is declared outside functions. `refused` is one whose
  layout is not known, or whose tag a function has for a type of its own.
- `functions`: the procedure of each function that is translated, the GIL
  variables and the types of its parameters, and the type of its result.
  `refused` is one whose procedure only fails, `declared` one that is called and
  has no procedure.
  `variables` has the types of the variables that an annotation in it can name.
- `globals`: the block and the type of each global variable that is used. `in`
  is the function whose static variable it is.
- `strings`: the block and the bytes of each string literal that is used.

An integer type has the runtime's name, such as `"uint64"`. The others are
`"_Bool"`, `"void"`, and an object with `pointer`, `struct`, `union`, `array` and
its `length`, or `other`, which says in words what else it is.

`__builtin_annot("TEXT")` is an annotation for Gillian, such as a loop's
invariant. The program needs no declaration for it, and `TEXT` is a string
literal. The call stays at its place, for Gillian to replace, and has four
arguments:

1. The text, which `c2gil` does not look into.
2. The file and the line, `"program.c:12"`.
3. The variables that a name in C means there, each with its name in C, its GIL
   variable, and `"value"`, or `"block"` if the GIL variable points to a block
   of memory with the value.
4. The loop that follows in the same block, if no branch is between: the label
   that it begins with, the variables visible there, and the GIL variables among
   them that the loop assigns. Otherwise this is empty.

Two loops never begin with one label.

## Build and install

The [releases](https://github.com/z5146542/esbmc/releases) of this repository have
the program ready to run, for Linux on x86-64: unpack the archive and put its
`bin/` on `PATH`. The rest of this section is for a build from the sources.

This needs Linux on x86-64, 5 GB of disk to build in and 2 GB for the archives.

1. The system's packages. On Fedora:

       sudo dnf install bison boost-devel cmake flex gcc-c++ git libxml2-devel \
         ncurses-devel ninja-build python3 zlib-devel

   On Ubuntu 24.04:

       sudo apt install bison cmake flex g++-14 git libboost-date-time-dev \
         libboost-filesystem-dev libboost-iostreams-dev \
         libboost-program-options-dev libncurses-dev libxml2-dev ninja-build \
         python3 zlib1g-dev
       export CC=gcc-14 CXX=g++-14

2. Two archives, in a directory of their own: LLVM 17 for CHERI (1.4 GB) and the
   headers of the C library, from CheriBSD (0.5 GB).

       mkdir archives
       cd archives
       curl -LO https://github.com/XLiZHI/esbmc/releases/download/v17/clang-cheri-17.zip
       curl -LO https://github.com/XLiZHI/esbmc/releases/download/v17/sysroot-riscv64-purecap.zip
       cd ..

   The next step compares them with `archives.sha256`.

3. The compiler, from the root of this repository, into `~/.local` for example:

       src/c2gil/install.sh archives build-c2gil ~/.local

This installs `bin/c2gil` (84 MB) and the headers, `share/c2gil/sysroot` (22 MB).
The archives and `build-c2gil` can then be removed. It takes about four minutes,
and the build's configuration downloads four libraries: fmt, json, yaml-cpp and
immer.

- Four compiles run at once, and one can take 1.8 GB of memory. `JOBS=2` before
  the command runs two.
- The compiler looks for the headers in `../share/c2gil/sysroot`, from where the
  program is. The two directories can be moved together.
- It uses the system's Boost. If an upgrade of the system replaces Boost, install
  it again. A program that needs no library of the system is built with
  `-DBUILD_STATIC=On` after the directories, on Ubuntu 24.04 with `libbz2-dev`,
  `liblzma-dev` and `libzstd-dev` too.

## Tests

`regression/c2gil/` tests the text that is printed, and `regression/c2gil-run/`
runs compiled programs on Gillian; see the README there.

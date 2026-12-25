# Compiled programs, run on Gillian

These tests need a checkout of Gillian with the CHERI instance, `Gillian-CHERI/`:
the branch `cse-port` of https://github.com/z5146542/Gillian. The tables hold at
its commit `3abcebe6`. Without the checkout the tests are skipped.

`regression/c2gil/` tests the text that `c2gil` prints. The tests here compile a C
program, run what was printed, and compare how the run ends with what C says. Each
directory has its programs and a table, `expected`:

    program  mode  ending

- **program**: `NAME` is `NAME.c`. `NAME_twin`, `NAME_twin2` and `NAME_wayN` are
  the same file compiled with `-DTWIN`, `-DTWIN2` and `-DWAY=N`. A twin has one
  change that turns a program that holds into one that fails, or the other way
  round.
- **mode**: `exec` runs with concrete values and `wpst` with symbolic ones; `both`
  is each in turn. A program with an input is for `wpst`.
- **ending**: `ok`, `assert` for an assertion that fails, or the name of the error.

To run them all, or one directory by hand, from the build directory:

    export GILLIAN_DIR=<checkout of Gillian>
    ctest -L c2gil-run
    ../regression/c2gil-run/run.sh src/c2gil/c2gil structures

The instance is run through `dune exec` in that checkout, unless `GILLIAN_CHERI`
names its built program. Set it for a parallel `ctest`: two runs of `dune` in one
checkout lock each other out.

The compiled programs are not kept here. The scripts that compile a table's
programs and name an ending are Gillian's, `examples/compiled/compile.sh` and
`scripts/testPrograms.sh` in `Gillian-CHERI/`. The programs that evaluate the
instance, not the compiler, are there too, with their GIL.

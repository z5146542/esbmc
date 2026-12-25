#!/usr/bin/env bash
# Compiles the programs of DIRECTORY with c2gil, runs them on Gillian's CHERI
# instance and compares each ending with the table "expected". See README.md.
#
# usage: GILLIAN_DIR=<checkout of Gillian> run.sh C2GIL DIRECTORY
#        Without GILLIAN_DIR nothing runs and the status is 10, a skipped test.
set -u

if [ -z "${GILLIAN_DIR:-}" ]; then
  echo "skipped: GILLIAN_DIR names no checkout of Gillian, see README.md"
  exit 10
fi
[ $# = 2 ] || { echo "usage: run.sh C2GIL DIRECTORY"; exit 2; }

# The script changes its directory.
C2GIL=$(realpath "$1") || exit 1
export C2GIL
programs=$(cd "$(dirname "$0")" && pwd)/$(basename "$2")
"$GILLIAN_DIR/Gillian-CHERI/scripts/testPrograms.sh" "$programs"

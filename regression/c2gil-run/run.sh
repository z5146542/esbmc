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

instance=$GILLIAN_DIR/Gillian-CHERI
work=$(mktemp -d) || exit 1
trap 'rm -rf "$work"' EXIT
programs=$work/$(basename "$2")
cp -r "$(cd "$(dirname "$0")" && pwd)/$(basename "$2")" "$programs" || exit 1

C2GIL=$1 "$instance/examples/compiled/compile.sh" "$programs" || exit 1
"$instance/scripts/testPrograms.sh" "$programs"

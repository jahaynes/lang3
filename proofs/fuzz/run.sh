#!/bin/bash
# run.sh NAME FIRSTSEED COUNT: makes COUNT random programs, and runs what the checker
# accepts, stopping at anything that uses what's been freed. Those are left in
# faults/, here. Fuzz is for arenas, and Both for those with linear values, generic
# functions and classes as well. RunOne does the same for programs that it's given,
# such as those that linear.py makes:
#
#     python3 linear.py FIRSTSEED COUNT DIR && RunOne DIR/*.l3 | grep Fault
#
# Finding nothing only means much if it finds bugs that are there, so try a change to
# one of these on a checker with an old bug put back.
#
# With EMIT, Both leaves programs there that print, to run as machine code. l3c --debug
# writes over what's freed.
# Needs LANG3_STDLIB, and stack's own arguments, if any, in STACK_ARGS.
here=$(cd "$(dirname "$0")" && pwd); out=${TMPDIR:-/tmp}/l3fuzz-$USER
mkdir -p "$here/faults" "$out/$1"; cd "$here/../.." || exit 1
stack $STACK_ARGS exec -- ghc -O1 -i"$here" -outputdir "$out/$1" -o "$out/run$1" "$here/$1.hs" >&2 &&
    "$out/run$1" "$2" "$3" "$here/faults"

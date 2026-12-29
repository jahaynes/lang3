#!/bin/bash
# Checks the proof. Needs lean 4 (it was written with 4.37.1), and nothing else.
# It should depend on no axioms but propext, Classical.choice and Quot.sound: sorryAx
# would be a gap.
cd "$(dirname "$0")" && out=$(mktemp -d) && trap 'rm -rf "$out"' EXIT && export LEAN_PATH=$out
for f in Arena; do ${LEAN:-lean} -o "$out/$f.olean" $f.lean || exit 1; done

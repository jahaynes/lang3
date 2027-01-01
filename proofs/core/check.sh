#!/bin/bash
# Checks the proofs. Needs lean 4 (they were written with 4.37.1), and nothing else.
cd "$(dirname "$0")" && out=$(mktemp -d) && trap 'rm -rf "$out"' EXIT && export LEAN_PATH=$out
for f in Language Soundness Moved Check Infer Examples Algorithms; do ${LEAN:-lean} -o "$out/$f.olean" $f.lean || exit 1; done

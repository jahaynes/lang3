#!/bin/bash
# Checks the collection classes. Laws.lean needs only lean, so it runs alongside. Signatures.lean needs the core proof's checker, so that's built first.
cd "$(dirname "$0")" && out=$(mktemp -d) && trap 'rm -rf "$out"' EXIT && export LEAN_PATH=$out
${LEAN:-lean} Laws.lean & laws=$!
(cd ../core && for f in Language Soundness Check Infer Examples; do ${LEAN:-lean} -o "$out/$f.olean" $f.lean || exit 1; done) && ${LEAN:-lean} Signatures.lean
core=$?
wait $laws && exit $core

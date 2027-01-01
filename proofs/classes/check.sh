#!/bin/bash
# Checks the collection classes. Laws.lean and Library.lean need only lean, so they run alongside. Signatures.lean needs the core proof's checker, so that's built first.
cd "$(dirname "$0")" && out=$(mktemp -d) && trap 'rm -rf "$out"' EXIT && export LEAN_PATH=$out
(${LEAN:-lean} -o "$out/Laws.olean" Laws.lean && ${LEAN:-lean} Library.lean) & laws=$!
(cd ../core && for f in Language Soundness Check Infer Examples; do ${LEAN:-lean} -o "$out/$f.olean" $f.lean || exit 1; done) && ${LEAN:-lean} Signatures.lean
core=$?
wait $laws && exit $core

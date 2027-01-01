#!/bin/bash
# Checks all the proofs. See core/README.md and classes/README.md.
cd "$(dirname "$0")" || exit 1
core/check.sh & core=$!
classes/check.sh; classes=$?
wait $core && exit $classes

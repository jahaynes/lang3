#!/bin/sh
# Builds and runs every example, and compares what it prints with expected/. Those in
# refused/ have to fail to compile, with the error in expected/refused/.
#
#     LANG3_STDLIB=/path/to/lang3-stdlib ./run.sh [l3c's options]
#
# L3C says which compiler to use, if it isn't the l3c on PATH. ./run.sh --no-inline
# tries them without inlining. It leaves nothing behind: ./build.sh is for keeping them.
cd "$(dirname "$0")" || exit 1
l3c=${L3C:-l3c}
if ! command -v "$l3c" >/dev/null 2>&1; then
    echo "run.sh: no l3c: put it on PATH, or its path in L3C" >&2
    exit 127
fi
out=$(mktemp -d) || exit 1
trap 'rm -rf "${out:?}"' EXIT
failed=0

check() {
    if diff "$2" "$3" >"$out/diff" 2>&1; then
        echo "ok    $1"
    else
        echo "WRONG $1"
        cat "$out/diff"
        failed=1
    fi
}

for f in [0-9]*.l3; do
    name=${f%.l3}
    BUILD="$out" ./build.sh "$name" "$@" >"$out/said" 2>&1 && "$out/$name" >"$out/said" 2>&1
    check "$name" "expected/$name.txt" "$out/said"
done

for f in refused/*.l3; do
    name=${f%.l3}
    "$l3c" "$@" -I . -o "$out/refused" "$f" >"$out/said" 2>&1 && echo "it compiled" >>"$out/said"
    check "$name" "expected/$name.txt" "$out/said"
done
exit $failed

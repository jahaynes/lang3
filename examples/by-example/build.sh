#!/bin/sh
# Builds the examples into build/: all of them, or only those that are named.
#
#     LANG3_STDLIB=/path/to/lang3-stdlib ./build.sh [example ...] [l3c's options]
#     ./build.sh 17-huffman --no-inline
#     build/17-huffman
#
# Run them from this folder, as some read data/. L3C says which compiler to use, if it isn't
# the l3c on PATH, and BUILD another folder to build into. ./clean.sh undoes this.
cd "$(dirname "$0")" || exit 1
l3c=${L3C:-l3c}
build=${BUILD:-build}
if ! command -v "$l3c" >/dev/null 2>&1; then
    echo "build.sh: no l3c: put it on PATH, or its path in L3C" >&2
    exit 127
fi

# What starts with a digit is an example, and anything else is for l3c.
names=
count=$#
while [ "$count" -gt 0 ]; do
    case $1 in
        [0-9]*)
            name=$(basename "$1" .l3)
            if [ ! -f "$name.l3" ]; then
                echo "build.sh: there's no example $name" >&2
                exit 1
            fi
            names="$names $name" ;;
        *) set -- "$@" "$1" ;;
    esac
    shift
    count=$((count - 1))
done
if [ -z "$names" ]; then
    for f in [0-9]*.l3; do names="$names ${f%.l3}"; done
fi

mkdir -p "$build" || exit 1
failed=0
for name in $names; do
    c=
    grep -q '^import Files' "$name.l3" && c="$c $LANG3_STDLIB/System/Linear/file.c"
    grep -q -E '^import (Collections.Array|Files)' "$name.l3" && c="$c $LANG3_STDLIB/Collections/memory.c"
    # shellcheck disable=SC2086
    if ! "$l3c" "$@" -o "$build/$name" "$name.l3" $c; then
        echo "build.sh: $name failed" >&2
        failed=1
    fi
done
exit $failed

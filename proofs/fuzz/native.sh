#!/bin/bash
# native.sh FIRSTSEED COUNT: makes COUNT random linear programs, builds each natively with and
# without each pass, and with what's freed overwritten, and says where they differ, or leave
# linear cells. Only the last line is printed if there's nothing wrong.
#
# Needs l3c built, with its path in L3C, LANG3_STDLIB, and STACK_ARGS as run.sh does.
here=$(cd "$(dirname "$0")" && pwd); out=${TMPDIR:-/tmp}/l3fuzz-$USER/native
L3C=${L3C:-$(command -v l3c)}; [ -x "$L3C" ] || { echo "set L3C to where l3c is" >&2; exit 1; }
mkdir -p "$out/o" "$out/programs"; rm -f "$out"/programs/native* "$out"/programs/linear*; cd "$here/../.." || exit 1
stack $STACK_ARGS exec -- ghc -w -O1 -i"$here" -outputdir "$out/o" -o "$out/run" "$here/Linear.hs" >&2 || exit 1
"$out/run" "$1" "$2" "$out/programs" native | grep "^FAULT\|^CRASH"
one() {
    b=${1%.l3}
    for m in "none --no-inline --no-dataflow" "inline --inline --no-dataflow" "dataflow --no-inline --dataflow" "both --inline --dataflow"; do
        set -- $m
        "$L3C" --debug $2 $3 -o "$b.$1" "$b.l3" >"$b.err" 2>&1 || { echo "$b.l3 doesn't build, $1: $(head -c 200 "$b.err")"; continue; }
        timeout 10 "$b.$1" >"$b.$1.txt" 2>&1 || echo "$b.l3 fails, $1"
        awk 'NR % 2 == 0 && $0 != "0" { n++ } END { exit n > 0 }' "$b.$1.txt" || echo "$b.l3 leaves linear cells, $1"
        cmp -s "$b.none.txt" "$b.$1.txt" || echo "$b.l3 gives something else, $1"
    done
}
export -f one; export L3C
ls "$out"/programs/*.l3 | xargs -P "${JOBS:-4}" -I{} bash -c 'one {}'
echo "$(ls "$out"/programs/native*.l3 | wc -l) programs, $(cat "$out"/programs/*.none.txt | awk 'END { print NR / 2 }') calls"

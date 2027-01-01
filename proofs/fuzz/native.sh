#!/bin/bash
# native.sh NAME FIRSTSEED COUNT: makes COUNT random programs, builds each natively with and
# without optimisations, and with what's freed overwritten, and says where one gives anything but what the
# interpreter does, or leaves linear cells. Only the last line is printed if there's nothing wrong. NAME is Fuzz or
# Linear, as for run.sh.
#
# Needs l3c built, with its path in L3C, LANG3_STDLIB, and STACK_ARGS as run.sh does.
here=$(cd "$(dirname "$0")" && pwd); out=${TMPDIR:-/tmp}/l3fuzz-$USER/native$1
L3C=${L3C:-$(command -v l3c)}; [ -x "$L3C" ] || { echo "set L3C to where l3c is" >&2; exit 1; }
mkdir -p "$out/o" "$out/programs"; rm -f "$out"/programs/*; cd "$here/../.." || exit 1
stack $STACK_ARGS exec -- ghc -w -O1 -i"$here" -outputdir "$out/o" -o "$out/run" "$here/$1.hs" >&2 || exit 1
"$out/run" "$2" "$3" "$out/programs" native | grep "^FAULT\|^CRASH"
one() {
    b=${1%.l3}
    for m in none all; do
        set -- $m $([ $m = none ] && echo --no-inline --no-loop-state --no-unwrap)
        "$L3C" --debug ${@:2} -o "$b.$1" "$b.l3" >"$b.err" 2>&1 || { echo "$b.l3 doesn't build, $1: $(head -c 200 "$b.err")"; continue; }
        timeout 10 "$b.$1" >"$b.$1.txt" 2>&1 || echo "$b.l3 fails, $1"
        awk 'NR % 2 == 0 && $0 != "0" { n++ } END { exit n > 0 }' "$b.$1.txt" || echo "$b.l3 leaves linear cells, $1"
        cmp -s "$b.expected" "$b.$1.txt" || echo "$b.l3 gives something else, $1"
    done
}
export -f one; export L3C
ls "$out"/programs/*.l3 | xargs -P "${JOBS:-4}" -I{} bash -c 'one {}'
echo "$(ls "$out"/programs/native*.l3 | wc -l) programs, $(cat "$out"/programs/*.none.txt | awk 'END { print NR / 2 }') calls"

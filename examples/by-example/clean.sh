#!/bin/sh
# Removes the programs that build.sh put in build/, and any that were built beside their source.
# Anything else in build/ is left alone.
cd "$(dirname "$0")" || exit 1
for f in [0-9]*.l3; do
    name=${f%.l3}
    rm -f -- "$name" "build/$name" || exit 1
done
if [ -d build ] && ! rmdir build 2>/dev/null; then
    echo "clean.sh: left what else is in build/" >&2
fi

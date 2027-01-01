#!/bin/bash
# planted.sh [COUNT]: puts faults in a copy of the checker, one for each rule, and
# says how many Linear finds with programs that break it, which should be some for each.
# Strict isn't a rule: it has the checker refuse what's fine, so what's counted is how many
# Linear says were REFUSED.
#
# If planted.patch no longer applies, make the same changes to the checker as it is now.
# Needs LANG3_STDLIB, and stack's own arguments, if any, in STACK_ARGS.
here=$(cd "$(dirname "$0")" && pwd); out=${TMPDIR:-/tmp}/l3fuzz-$USER/planted; count=${1:-8}
mkdir -p "$out/faults" "$out/o"; rm -rf "$out/src"; cd "$here/../.." || exit 1
tar -cf - --exclude .claude -C compiler-lib src | tar -xf - -C "$out" && patch -s -d "$out/src" -p1 <"$here/planted.patch" || exit 1
cat >"$out/src/Planted.hs" <<'H'
module Planted (bug) where
import System.Environment (lookupEnv)
import System.IO.Unsafe (unsafePerformIO)
bug :: String -> Bool
bug n = theBug == Just n
theBug :: Maybe String
theBug = unsafePerformIO (lookupEnv "BUG")
{-# NOINLINE theBug #-}
H
cat >"$out/src/Paths_compiler_lib.hs" <<'H'
module Paths_compiler_lib where
getDataFileName :: FilePath -> IO FilePath
getDataFileName = pure
getDataDir :: IO FilePath
getDataDir = pure "."
H
stack $STACK_ARGS exec -- ghc -w -O1 -j4 -hide-package compiler-lib -XHaskell2010 -XDeriveFunctor -XInstanceSigs -XLambdaCase \
    -XOverloadedStrings -XQuasiQuotes -i"$here" -i"$out/src" -outputdir "$out/o" -o "$out/run" "$here/Linear.hs" >&2 || exit 1
one() { echo "$1: $(BUG=$1 "$out/run" 1 "$count" "$out/faults" "$1" | grep -c "^$([ "$1" = Strict ] && echo REFUSED || echo FAULT)") faults"; }
export -f one; export out count
printf '%s\n' Again Viewed Forget Branch Order Capture LetView NotAny NotDrop Contain Partial Wild Marks Leave Strict | xargs -P "${JOBS:-4}" -I{} bash -c 'one {}'

# Where the memory work is

As of 2026-12-29. Start here to pick it up again. The rules are in `memory-rules.md`, and what's
wrong is in `memory-problems.md`. What to do next is in `next.md`.

Linear types are gone, on the branch `strip-linear` of lang3 and of the standard library. The two go
together. `pause-linearity` has both as they were before, with linear types, their proofs and their fuzzer.

## What's left

- Arenas: `@tmp` on a line of its own, and `f @tmp x`. `TypeSystem/Reach.hs` checks them.
- `view` and `sealed` in types, which are what the checker goes by. They don't change what a program does.

## What went

- `linear` types, `once`, `open x of` and `view x of`. The last two are `case x of` again.
- `Drop`, `drop` and `leave`, and the library's second versions of things that were for linear elements.
  `Stream` is a `Functor` again.
- Freeing one object at a time, and the free lists and counts for that.

## If linear types come back

Design them first, on a small core: whether a function uses up or only views its argument has to be
part of its type, everywhere. Write that checker in Lean, prove it, and run it on what the compiler
gives in tests. The old proofs were sound, but of a model that left out where the mistakes were.

## Worth knowing

- The fuzzer finds little by luck. With each of three old holes put back, only 2 seeds of 32 found it.
  After a change to the checker, put an old bug back and see that it's found, and write variants by hand.
- Lean and the arm64 setup were only in a temporary folder. For Lean, unpack the 4.37.1 release and run
  `LEAN=.../bin/lean proofs/check.sh`.
- For arm64 without a Mac, unpack Debian's `qemu-user`, `binutils-aarch64-linux-gnu`,
  `libc6-arm64-cross`, `libc6-dev-arm64-cross`, `linux-libc-dev-arm64-cross`, `libgcc-14-dev-arm64-cross`
  and `libgcc-s1-arm64-cross`. In a copy of the tree, make `thisPlatform` be `darwinArm64` with no symbol
  prefix, and with a script for `cc`. The script compiles with `clang --target=aarch64-linux-gnu`, links
  statically, and makes the program a script that runs it under `qemu-aarch64`. The assembly needs this
  first, with `sed -E`:

  ```
  /^\.build_version/d
  s/^\.section __TEXT,__const/.section .rodata/
  s/^\.zerofill __DATA,__bss,([a-z]+),([0-9]+),3/.local \1\n.comm \1,\2,8/
  s/([A-Za-z0-9_.$]+)@PAGEOFF/:lo12:\1/g
  s/([A-Za-z0-9_.$]+)@PAGE/\1/g
  /^ *\.byte/!s/\b_(l3_[A-Za-z0-9_]+)/\1/g
  ```

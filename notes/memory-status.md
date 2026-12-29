# Where the memory work is

As of 2026-12-28. Start here to pick it up again. The rules are in `memory-rules.md`, and what's
wrong is in `memory-problems.md`.

Everything is on `allocators-and-linearity`, in lang3 and in the standard library, and **none of it is
committed**. The two go together: the library needs this checker, and its new signatures.

## Done

- `Reach.hs` is split up, and the rules are written down, with examples that are run as tests.
- `sealed`, `view` and `once` are refused wherever they wouldn't be checked (`TypeSystem/Marks.hs`).
- `view` is remembered on a function in a data type's field.
- Three holes in the arena checker are closed (A3 in the rules). They let what's in a freed arena be used:
  - what a sealed function in a data type makes
  - what's made by a function that's in what another function gives
  - what a closure in a closure gives of what it holds
- `open` frees objects of up to 1,023 fields. It was 31.
- Where things are in an arena is only in `CodeGen/Arena.hs`, and a test checks that `lang3.h` agrees.
- The library says `once` wherever it relied on what its functions do.
- `Arena.lean` has `sealed`.

Checked: 1,170 tests on Linux x86-64, `codegen`'s 193 on emulated arm64 as well, the proofs with Lean
4.37.1, and 1,204 seeds of the fuzzers with no faults.

## Next

1. **Decide on linear bytes.** A long-lived `Map` with `Bytes` in it leaks: 10,000 inserts and deletes
   of a `Bytes` key left 320,000 bytes. The suggestion is a type for bytes with one owner, that `drop`
   frees. It costs a second type of bytes, and a copy when they're put in a map. The other choice is to
   leave it. Not decided.
2. **Wasm.** It never frees anything. Put off until later, on purpose. There's a plan in problem 1.
3. **Merge.** Run the tests on a Mac, squash each repo, and merge lang3 and then the library.
   `cached-compiles` then needs rebasing, with at least 12 conflicts, and its cache has to keep the
   memory `Signatures`.
4. **More proof.** The holes were in how `Reach/Parts.hs` and `Reach/Calls.hs` work out from types what a
   call could give. The model doesn't do that: it says that anything could be new. Modelling it is
   what would find others.

## Worth knowing

- The fuzzers find little by luck. With each of the three holes put back, only 2 seeds of 32 found it.
  After a change to the checker, put an old bug back and see that it's found, and write variants by hand:
  that's what found the second hole.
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

# Next

As of 2026-12-31, on `any-linear`. What's wrong is in `memory-problems.md`.

## 0. Start here

Written on 2026-12-30, to carry on from another computer. lang3 is on `any-linear` and lang3-stdlib on `strip-linear`.
Each needs the other as it was on that day: the compiler and the stdlib changed together.

**The aim:** bring lang3, then lang3-stdlib, in line with the design doc, "lang3 memory feature matrix"
(https://claude.ai/artifact/LyHspVKNKGcd5owePL4z3w), as far as `proofs/core/` proves it sound. The doc comes first, then
the compiler, then the stdlib. Breaking changes are fine. John makes the commits and branches.

**Check that it works there:**

    export LANG3_STDLIB=/path/to/lang3-stdlib
    stack test                          # 946 in compiler-lib, 158 in interpreters, 194 in codegen
    proofs/check.sh                     # Lean
    proofs/fuzz/run.sh Linear 1 20      # and Fuzz, for arenas: a line with FAULT is a bug
    L3C=/path/to/l3c proofs/fuzz/native.sh Linear 1 20    # and Fuzz
    L3C=/path/to/l3c proofs/fuzz/examples.py    # the proofs' examples, given to the compiler
    proofs/fuzz/planted.sh              # each has some faults, but for Contain

Linear's seeds up to about 30,000 have been used in places, so start higher to find something new. To make a program
with a fault smaller, build `Shrink.hs` as `run.sh` builds the others, and give it the file.

**To do:** what's below: section 1 for the proofs, and 2 and 3 for the compiler and the stdlib.

**Decided on 2026-12-31:** the collection classes, in https://claude.ai/artifact/VBVFFdWwydFnLUE5EHYzNF, which the
compiler, the stdlib and `proofs/core/Infer.lean` now follow. `map` is pure, `traverse` is for functions with effects, and
`Any a` in a class's method goes by the container (`anyElement` in `TypeSystem/Types.hs`, and `own` in the proof). What let
`f{e}` be a type with nowhere to keep an effect, `TypeSystem/Slots.hs`, is gone.

**Decided on 2026-12-30:**

- The dataflow pass is gone, and inlining (`Inline.hs`, `WithoutClosures.hs` and `IdleArenas.hs`) stays.
  Since 2026-12-31 it makes a linear constructor where it's used (`moved` in `Inline.hs`), so one that's opened in the same
  turn of a loop is never made.
- `Optimisation/LoopState.hs`, new on 2026-12-31, gives a loop the fields of a constructor that it takes apart each time, so a
  stream's state isn't made for each element: `take`, `map`, `filter` and `fold` are the loop that would be written by hand.
  `l3c --no-loop-state` leaves it out. With two takes, only the first one's count is done. What's ordinary is left alone if
  the loop needs it whole. `proofs/fuzz/loops.py 1 200` tests it, as `Fuzz` and `Linear` don't make such loops.
  A linear constructor only counts if it's written in the call: one that's named and viewed first would never be freed.
  That making ordinary state again is safe is proved, of a model of it, in `proofs/core/Moved.lean`.
- `data` or `newtype` starts a type's definition, after `linear` if it's always linear: `linear newtype File = File Int`.
  A newtype costs nothing: `Optimisation/Unwrap.hs` takes it off, in values and in types, after everything's checked. One
  that's made from itself stays as `data`. `l3c --no-unwrap` leaves them all. The proof has no newtypes, as to the checker one is `data`.
- The doc doesn't have `Dup` as a class any more. A type is ordinary or it isn't, as in the compiler. The proof still
  calls that `Cap.dup`.
- A `let` that uses itself has to be written as a function, `let f n = ..`, as in the proof. `let xs = Cons 1 xs` and
  `let f = g (\y. f y)` are errors (`TypeSystem/RecursiveValues.hs`).

## 1. Add to the core language what it leaves out

`proofs/core/` proves a design with effects, arenas, linear types and classes together. Its README has the
rules, and all that's left out. Top-level values, as the compiler has them, and groups of local functions
that use each other were added on 2026-12-30. A program can't write such a group yet: `parseBinding` in
`Parse/Expression.hs` only makes a `let` of one binding, though what comes after the parser takes more. What's left:

- local functions that are polymorphic. The compiler doesn't have them either: a `let`'s names are monomorphic

## 2. Fit lang3 to it

The checker, the language and the standard library, in this order. Breaking changes are fine.

1. **Linear types: done.** `linear` at a use or on a declaration, `open`, `view` and `case`, `Any`,
   `Drop`, `drop`, instances for linear types, contexts on a class's methods, `view (a -> b)` that captures views, one
   `view List a` for both kinds, pairs of up to five, and copies that the compiler writes (`TypeSystem/Copies.hs`) all
   work from the parser to native code. `TypeSystem/Linear.hs` checks them by the rules of `proofs/core/Check.lean`.
   It's written to follow them, and isn't itself proved. A linear thing can have at most 62 fields.
   A lambda can say which parameters it views, `\(view x). size x`, and so can `let f (view x) = ...`. With
   `let view f = \n. size x + n` it can have views in it. What it views is the proof's `lend`: it can't be used up until
   the end of the block that f is in, so using it up afterwards takes a block of its own for f.
2. **The standard library's temporary lists are linear now**, in `Collections.List` and the merge sort. Streams
   pass linear cells between their stages. `List`, `Maybe` and `Map` have linear instances of `Functor`,
   `Traverse` and `Foldable`, so a `linear List` can be of files. Nothing makes a `linear Map` yet but `copy`, and only of a
   linear one.
3. **Arenas: done.** `TypeSystem/Reach.hs` has the proved rule for leaving one, in place of the old rules and of
   `sealed`, which is gone. What each function keeps is recorded for each module, and an error names the function that's
   called. It isn't itself proved either. `proofs/fuzz/Fuzz.hs` tests it, and finds each of nine faults put in it on
   purpose. `Linear.hs` there does the same for linear types, and finds twelve of
   thirteen. It misses one where another check refuses the same programs: that what's ordinary holds nothing linear.

## 3. Smaller things

- **Local functions that use each other**, which John would like, but not in a hurry. A `let` has only ever had one binding.
  It needs syntax, and `parseBinding` in `Parse/Expression.hs` to make a `Let` of several. Inference, `Reach.hs` and
  the code generator take several already, though no program has tested that, and `HasTy.group` in the proof has the rule.
  Top-level functions can already call each other, without using up the stack.
- **`S.fold` keeps every element that it's given**, and `S.iterate`'s stages have no arena. `S.lines` and `S.generate` keep
  only what comes out of the last stage. See `memory-problems.md`.
- **To decide: should declaring a type `linear` always rule out `Drop`?** It does now. That's right for a `File`, but a type
  that only holds memory, like an array, then needs a function of its own to free it: see `free` in the
  library's `Collections/Array.l3`.
- **Wasm never frees anything**, linear things included. Put off on purpose. See `memory-problems.md`.

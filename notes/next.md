# Next

As of 2026-12-30, on `any-linear`. What's wrong is in `memory-problems.md`.

## 0. Start here

Written on 2026-12-30, to carry on from another computer. lang3 is on `any-linear` and lang3-stdlib on `strip-linear`.
Each needs the other as it was on that day: the compiler and the stdlib changed together.

**The aim:** bring lang3, then lang3-stdlib, in line with the design doc, "lang3 feature matrix"
(https://claude.ai/artifact/LyHspVKNKGcd5owePL4z3w), as far as `proofs/core/` proves it sound. The doc comes first, then
the compiler, then the stdlib. Breaking changes are fine. John makes the commits and branches.

**Check that it works there:**

    export LANG3_STDLIB=/path/to/lang3-stdlib
    stack test                          # 934 in compiler-lib, 153 in interpreters, 176 in codegen
    proofs/check.sh                     # Lean
    proofs/fuzz/run.sh Linear 1 20      # and Fuzz, for arenas: a line with FAULT is a bug
    L3C=/path/to/l3c proofs/fuzz/native.sh Linear 1 20    # and Fuzz
    proofs/fuzz/planted.sh              # each has some faults, but for Contain

Linear's seeds up to about 30,000 have been used in places, so start higher to find something new. To make a program
with a fault smaller, build `Shrink.hs` as `run.sh` builds the others, and give it the file.

**To do, in this order:**

1. **See whether John accepts the suggestion in the doc to drop `Dup` as a class.** It isn't a difference in the rules: it's the doc's name
   for what's ordinary, which every `a` without `Any` is. The compiler has the same rule, but no class of that name to
   write in a signature, as it would add nothing: `(Any a, Dup a) =>` is a plain `a`. `Copy` is something else, in both.
2. Then what's below: section 1 for the proofs, and 2 and 3 for the compiler and the stdlib.

**Decided on 2026-12-30:** the dataflow pass is gone, and inlining (`Inline.hs`, `WithoutClosures.hs` and `IdleArenas.hs`)
stays. `linear File = File Int` is the syntax. A `let` that uses itself has to be written as a
function, `let f n = ..`, as in the proof: `let xs = Cons 1 xs` and `let f = g (\y. f y)` are errors
(`TypeSystem/RecursiveValues.hs`).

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
2. **The standard library's temporary lists are linear now**, in `Collections.List` and the merge sort. Maps, sets
   and streams don't use anything linear yet, and there's no `LFunctor` there: only a test has one.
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
- **A stream keeps all its elements until it's done**, which the old rules avoided. See `memory-problems.md`.
- **Wasm never frees anything**, linear things included. Put off on purpose. See `memory-problems.md`.

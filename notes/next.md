# Next

As of 2026-12-30, on `any-linear`. What's wrong is in `memory-problems.md`.

## 1. Add to the core language what it leaves out

`proofs/core/` proves a design with effects, arenas, linear types and classes together. Its README has the
rules, and all that's left out. Most important first:

- top-level values, which are made once and kept
- groups of closures that refer to each other
- local functions that are polymorphic

## 2. Fit lang3 to it

The checker, the language and the standard library, in this order. Breaking changes are fine.

1. **Linear types: a first part is done.** `linear T`, `open` and `view` work from the parser to native code, and
   `TypeSystem/Linear.hs` checks them by the rules of `proofs/core/Check.lean`. It's written to follow them, and
   isn't itself proved. What it refuses for now, that the proof allows: functions that hold something linear, even a
   view, type variables for something linear (`Any a`), `Drop`, instances for linear types, and one `view List a` for
   both kinds. A linear thing can have at most 62 fields. There's no `linear (a, b)`, as there are no pairs.
2. **Move the standard library's temporary lists to linear ones.** `traverse`, `foldr`, `filter`, `append` and the
   merge sort build theirs in an arena, then give back a list with the same elements. The proved rule for arenas
   refuses that, so this has to come before the next step.
3. **Replace `Reach` and `Marks` with the proved rule for leaving an arena.** Until then, arenas have the older
   rules, which are fuzzed but no longer have a proof. `RulesTest` has examples of them.

Besides the core's own rules, it takes:

- **Pairs**: `(a, b)`, and `linear (a, b)`. Brackets straight before an arrow are still its parameters.
- **What each function keeps**, recorded for each module, as calls from other modules are checked against it. An error
  that comes from it has to name the function that's called as well as the call.

## 3. Smaller things

- **Run the tests on x86-64.** They pass on arm64 macOS as of 2026-12-30, but how x86-64 allocates and frees what's
  linear has only been assembled, and never run.
- **The 16 bytes that a stream keeps for each element.** `map`'s arenas are taken out after inlining, which
  is too late for it to remove the `More`. Simplifying again after `IdleArenas` could.
- **Wasm never frees anything**, linear things included. Put off on purpose. See `memory-problems.md`.

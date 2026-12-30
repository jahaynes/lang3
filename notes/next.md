# Next

As of 2026-12-30, on `any-linear`. What's wrong is in `memory-problems.md`.

## 1. Add to the core language what it leaves out

`proofs/core/` proves a design with effects, arenas, linear types and classes together. Its README has the
rules, and all that's left out. Most important first:

- top-level values, which are made once and kept
- groups of closures that refer to each other
- local functions that are polymorphic

## 2. Fit lang3 to it

The checker, the language and the standard library. Breaking changes are fine. Until then, the compiler has
older rules, which are fuzzed but no longer have a proof. `RulesTest` has examples of them.

Besides the core's own rules, it takes:

- **Pairs**: `(a, b)`, and `linear (a, b)`. Brackets straight before an arrow are still its parameters.
- **Patterns inside `open` patterns.** Which arm it is has to be known before any of the inner cells are freed.
- **What each function keeps**, recorded for each module, as calls from other modules are checked against it. An error
  that comes from it has to name the function that's called as well as the call.
- **An allocator that reuses freed cells**, with a list of free ones for each size.

## 3. Smaller things

- **Run the tests on arm64.** They haven't been since linear types went. How to without a Mac is in
  `git show c1b87e0:notes/memory-status.md`.
- **The 16 bytes that a stream keeps for each element.** `map`'s arenas are taken out after inlining, which
  is too late for it to remove the `More`. Simplifying again after `IdleArenas` could.
- **Wasm never frees anything.** Put off on purpose. See `memory-problems.md`.

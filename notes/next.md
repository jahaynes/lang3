# Next

As of 2026-12-29, on `strip-linear`. What's wrong is in `memory-problems.md`.

## 1. Add to the core language what it leaves out

`proofs/core/` proves a design with effects, arenas and linear types together. Its README has the rules, and
all that's left out. Most important first:

- classes, and type variables that take types, like the `f` in `Functor f`
- top-level values, which are made once and kept
- groups of closures that refer to each other
- local functions that are polymorphic

## 2. Fit lang3 to it

The checker, the language and the standard library. Breaking changes are fine. Until then, the compiler has
older rules, which are fuzzed but no longer have a proof. `RulesTest` has examples of them.

## 3. Smaller things

- **Run the tests on arm64.** They haven't been since linear types went. How to without a Mac is in
  `git show c1b87e0:notes/memory-status.md`.
- **The 16 bytes that a stream keeps for each element.** `map`'s arenas are taken out after inlining, which
  is too late for it to remove the `More`. Simplifying again after `IdleArenas` could.
- **Wasm never frees anything.** Put off on purpose. See `memory-problems.md`.

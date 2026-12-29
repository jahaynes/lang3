# Next

As of 2026-12-29, on `strip-linear`. Where things are is in `memory-status.md`, and what's wrong is in
`memory-problems.md`.

## 1. Cut the arena checker back to what's proved

`proofs/Arena.lean` proves that a program that passes never uses a freed arena, whatever it does with
closures. But it's a small model, and the Haskell accepts more than the model does. All three holes found
so far were in how the Haskell works out what a call could give.

The proved rule for a call is `Held.gives`. Going only by the function's type, the result may have:

- anything new, in the allocator that it's called in
- anything that the function holds, unless it's `sealed`
- anything of its arguments', unless it's marked `view`, where the types allow it

The Haskell goes further in two ways:

- **`Known`** (`Reach/Value.hs`, `Reach/Calls.hs`): it looks at the body of a function that it can see.
- **`Parts`** (`Reach/Parts.hs`, `Reach/Calls.hs`): it works out from the types which things could be new.

To do:

1. On a branch, turn off each of these, one at a time and then both.
2. For each, list what's then refused in the standard library, the examples and the tests.
3. Decide:
   - If little breaks, leave it out, and change what broke.
   - If a lot does, keep it, and add it to the model (2).

Then put an old hole back, and see that the fuzzer finds it.

## 2. Add to the model what it leaves out

Most important first:

- `Known` and `Parts`, if they stay
- that the facts about types that the proof takes as given (`Fits`) are true of what `Parts.hs` and
  `Marks.hs` do
- top-level values, which are made once and kept. The model makes them again at each use
- groups of closures that refer to each other
- classes, and type variables that take types, like the `f` in `Functor f`
- effects

The optimiser and code generation aren't modelled either. Only the tests cover both. The fuzzer runs
optimised code, but stops before machine code.

## 3. Smaller things

- **Run the tests on arm64.** They haven't been since linear types went. `memory-status.md` says how.
- **The 16 bytes that a stream keeps for each element.** `map`'s arenas are taken out after inlining, which
  is too late for it to remove the `More`. Simplifying again after `IdleArenas` could.
- **Wasm never frees anything.** Put off on purpose. See `memory-problems.md`.

## Not now

Linear types. If they come back, it's by a design that's proved in Lean first: see `memory-status.md`.

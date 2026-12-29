# A core for lang3: effects, arenas and linear types together

`./check.sh` checks it all in a few seconds. It needs only Lean 4 (4.37.1).

| File | |
|---|---|
| `Language.lean` | Types, terms, an evaluator that faults on any misuse of memory, and the typing rules |
| `Soundness.lean` | `safety`: what's well typed never faults, leaks nothing linear, and does no IO if it's pure |
| `Check.lean` | A checker that runs. `accepted_safe`: what it accepts is safe |
| `Infer.lean` | Hindley-Milner inference in front of the checker. Not proved: the checker looks at what it gives |
| `Examples.lean` | Programs that are accepted and refused, some of them run without the checker to show the fault |

## Rules that the proof needed

1. **What a call views has to be there after the call has used up the rest.** `f (view x) x` is refused.
2. **A function that captures a view has a type of its own**, a local one. It can only be viewed, and has none of
   `Dup`, `Drop` and `Copy`. So `view` does make a difference for functions. Without that, `back : Dup a => view a -> a`
   would let one out.
3. **Matching a view gives views.** Matching something that's owned uses it up.
4. **Where a cell is goes by its type's declaration.** A `List File` is linear, but its cells are in an arena, so it
   can't leave a block. A type that's declared linear is never in an arena.
5. **Leaving an arena** goes by the type of what's given (nothing ordinary in it), or by every way through ending in a
   `copy`.
6. **`error` can leave anything unused**, as nothing comes after it.
7. **`copy` only views what it copies.** So a generic block needs `(Copy a, Dup a)`, or it has to drop the original.

## What isn't in it

- Reusing memory in place, and freeing an arena before a tail call
- Classes with methods, and type variables that take types (`Functor f`). A dictionary would be an ordinary value
- Local polymorphism: only top levels are polymorphic
- Top-level values that are made once and kept
- Mutable references. One that could hold something ordinary would break rule 5
- Groups of local functions that refer to each other. One that refers to itself is in
- That inference finds a type whenever there is one
- Effects are compared as lists, not sets, when they're inside another type. That can only refuse too much
- The Haskell compiler

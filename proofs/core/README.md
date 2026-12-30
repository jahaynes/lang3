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
3. **`open` and `view` are two forms.** `open x of` uses x up, frees its cell if it's linear, and what was in it is
   owned. `view x of` leaves x, and what's in it is viewed. A view can't be opened, unless it's of something ordinary.
   `case` is `view` for a view and `open` for what's owned. That's settled before types are inferred, so nothing is
   proved of `case` itself.
4. **Where a cell is goes by its type's declaration.** A `List File` is linear, but its cells are in an arena, so it
   can't leave a block. A type that's declared linear is never in an arena.
5. **Leaving an arena** goes by the type of what's given (nothing ordinary in it), or by what its last line uses. A
   copy will do, and so will anything from outside the block, or a call that's given nothing from inside it. So will a
   lambda, if all that it captures could leave and it doesn't name the block's arena: its type wouldn't say, but it can
   be seen. An `Int` never needs an arena, even one that was matched out of something there.
6. **`error` can leave anything unused**, as nothing comes after it.
7. **`copy` only views what it copies.** So a generic block needs `(Copy a, Dup a)`, or it has to drop the original.
8. **`Dup` extends `Drop`**, for type variables as well.
9. **An instance's method is checked against the class's type**, for every type that the instance is for. A caller knows
   only that type. So an instance can't drop, use up or do what the class doesn't say.
10. **Something linear can hold something ordinary.** The ordinary part stays in its arena, and outlives the cell. The
    other way around, what holds something linear is linear.
11. **A class can extend others**, and `Drop`, `Dup` and `Copy`. `Ord a =>` is short for `(Ord a, Eq a) =>`, and an
    instance has to have what its class extends, by what it asks for and other instances. `DT.enough`: whoever has the
    short one has the long one. So dictionaries need nothing inside them for it, and classes that extend each other do no
    harm. Safety doesn't depend on any of this.

A lambda's marks (which parameters it views, and whether it may capture views) come from the type of what it's given to,
or are written.

## What isn't in it

- Reusing memory in place, and freeing an arena before a tail call
- Default methods, and instances of `Drop`, `Dup` and `Copy` that aren't the compiler's.
  Nothing stops two instances for one type
- `Num (f a) =>` doesn't come with the `Dup` that `Num a =>` does, as that can only be asked of type variables
- Dictionaries as values. Here they're known when a program is compiled, as when each function is specialised
- Kinds: `Int Int` is a type, with nothing in it
- Local polymorphism: only top levels are polymorphic
- Top-level values that are made once and kept
- Mutable references. One that could hold something ordinary would break rule 5
- Groups of local functions that refer to each other. One that refers to itself is in
- That inference finds a type whenever there is one
- Effects are compared as lists, not sets, when they're inside another type. That can only refuse too much
- The Haskell compiler

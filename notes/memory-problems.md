# Memory problems

What's wrong or missing in arenas and linear types, most important first. Checked on
2026-12-28, on Linux x86-64 and wasm. The rules themselves are in `memory-rules.md`.

## 1. Wasm never frees anything

Arenas and `open` are checked, but do nothing when the program runs. Every arena is the one
heap, which can only grow, up to 4GB.

| | Native | Wasm |
|---|---|---|
| 200,000 inserts and deletes in a `Map` that has 100 things in it | 11 MB | 303 MB |
| 100,000 turns of a loop, with a list of 100 in an arena each turn | 10 MB | 514 MB |
| 10,000,000 turns of it | 10 MB | **stops: out of memory** |

(These are for the whole process. Node is about 50 MB of it.)

`assertEmpty` can't check anything there, so it fails and says so.

Where: `Free` in `CodeGen/Wasm/Emit.hs`, and `Core.Allocator` in `lang3.mjs`.

To fix it:

1. Have `open` put objects on a list for each size, as native programs do. That fixes the `Map`.
2. Make arenas out of chunks of the heap, which go back to be used again. There's only one
   memory, so an arena can't have 1GB of addresses to itself as it does natively.

The interpreters don't free arenas either. That matters less, as they're for testing.

## 2. A long-lived map's keys and values pile up, if they're ordinary

Dropping a `Map Bytes Bytes`, or replacing what's in it, frees its nodes but not the `Bytes`, which
stay until the arena is freed. With 100 small entries, 3,200 bytes were left. So a program that keeps
one map for as long as it runs, and keeps changing it, needs more and more memory.

It isn't a mistake in `open`. `Bytes` aren't linear, so something else could still have them. The same
goes for closures, and for a `List Int`'s cells.

Until there's more, `copy` the map into a new arena now and then, and drop the old arena. That only
works where the program's shape allows it, as an arena goes with a block.

To fix it needs something new in the language. The smallest would be linear bytes, with a function that
copies `Bytes` into them, and a `Drop` that frees them. They could be a `Map`'s keys and values as they are.

## 3. Some promises depend on a function's body

Whether `f : view List a -> Int` can be used on linear elements isn't in its type. It's worked
out from its body, by `viewing` in `TypeSystem/Linear.hs`. So a change to the body alone can
break its callers, and the error is in them.

Writing `view List (once a)` avoids it, as the function itself is then checked (O3). The standard
library does that for everything that `data-structure-summary.md` promises. Other code has to
remember to.

Anything that caches compiled modules has to keep these, or it will miss such a change.

## 4. Smaller things that `open` doesn't free

- **An object of 1,024 fields or more.** Up to 32 words, there's a list of freed ones for each size.
  From there to 1,024 there are four sizes each time it doubles, and an object is given as much as its
  list has, which is up to a quarter more than it needs.
- **What's given to `leave`**, which is what it's for.

Freed memory is only used again for objects in the same list.

## 5. Not checked

- **arm64 on a Mac.** All of `codegen`'s tests pass on arm64 Linux under qemu, with the assembly
  translated for it. macOS itself, its assembler and its linker are untried.
- **The proofs** in `proofs/` are of a model of the rules, and not of the Haskell. Nothing keeps
  the two in step but the fuzzers in `proofs/fuzz/`, which aren't part of `stack test`.

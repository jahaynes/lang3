# Memory problems

What's wrong or missing in arenas, most important first. As of 2026-12-29, on Linux x86-64. The rules
themselves are in `memory-rules.md`.

## 1. Only an arena frees anything

There are no linear types, so nothing is freed on its own. What's replaced stays until its arena is
freed:

| | Bytes that stay |
|---|---|
| Each insert into a `Map` that has 100 things in it | about 330 |
| Each element of a stream, when it's folded | 16 or more |
| Each `Map.contains`, or `Set.contains` | 16 |

So a loop that keeps one map, or reads its input as one long stream, needs more memory the longer it
runs. Until there's more, `copy` what's kept into a new arena now and then. That only works where the
program's shape allows it, as an arena goes with a block.

The stream's 16 bytes are the `More` that its step gives. Inlining could avoid it, but the arenas that
`map` uses are only taken out after that (`Optimisation/IdleArenas.hs`), which is too late.

Linear types did free these, but what the checker allowed had too many holes. The last version is
on the branch `pause-linearity`.

## 2. Wasm never frees anything

Arenas are checked, but do nothing when the program runs. Every arena is the one heap, which can only
grow, up to 4GB. `assertEmpty` can't check anything there, so it fails and says so.

To fix it, make arenas out of chunks of the heap, which go back to be used again. There's only one memory,
so an arena can't have 1GB of addresses to itself as it does natively. See `Core.Allocator` in `lang3.mjs`.

The interpreters don't free arenas either. That matters less, as they're for testing.

## 3. Not checked

- **arm64 and wasm**: see `memory-status.md` for what was last run.
- **The proof** in `proofs/` is of a model of the rules, and not of the Haskell. Nothing keeps the two in
  step but the fuzzer in `proofs/fuzz/`, which isn't part of `stack test`.

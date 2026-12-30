# Memory problems

What's wrong or missing in arenas, most important first. All of it is about today's compiler, and not the
design in `proofs/core/`, except where that's named. As of 2026-12-30, on Linux x86-64 unless it says. Examples
of the rules are in `RulesTest`.

## 1. Only an arena frees anything

Nothing in the standard library is linear yet, so nothing there is freed on its own. What's replaced stays
until its arena is freed:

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

### Spare copies in a loop

If a loop makes each key in its own arena, the checker refuses to put the key in a map outside unless it's
copied. But the copy is made in the map's arena, and stays there even if the map has that key already:

    step m =
        @tmp
        let k = L.reverse @tmp (key @tmp ())
        M.insertWith (+) (copy k) 1 m

With a list of 3 as the key, each repeat leaves 72 bytes for the spare copy, as well as the map's own nodes
(measured on arm64 macOS). Nothing warns of it. To avoid it, copy only a key that's new:

        if M.contains @tmp k m then M.adjust (\v. v + 1) k m else M.insert (copy k) 1 m

### What's planned

Linear types did free what's replaced, but what the checker allowed had too many holes. The last version is
on the branch `pause-linearity`. `proofs/core/` proves a new design for them. The first part of it is in the compiler (see
`next.md`), but the standard library doesn't use it yet:

- A `linear Map` would free each node as it's replaced. An ordinary one would still leave them.
- The spare copies would still stay if the keys are ordinary, and still without a warning.

## 2. Wasm never frees anything

Arenas are checked, but do nothing when the program runs. Every arena is the one heap, which can only
grow, up to 4GB. `assertEmpty` can't check anything there, so it fails and says so.

To fix it, make arenas out of chunks of the heap, which go back to be used again. There's only one memory,
so an arena can't have 1GB of addresses to itself as it does natively. See `Core.Allocator` in `lang3.mjs`.

The interpreters don't free arenas either. That matters less, as they're for testing.

## 3. Not checked

- **x86-64**: how it allocates and frees what's linear has been assembled, but never run. See `next.md`.
- **The rules aren't proved.** The proof in `proofs/core/` is of the design that's to replace them. What
  tests the checker is `stack test`, and the fuzzer in `proofs/fuzz/`, which isn't part of it.

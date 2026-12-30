# Memory problems

What's wrong or missing in arenas, most important first. All of it is about today's compiler, and not the
design in `proofs/core/`, except where that's named. As of 2026-12-30, on Linux x86-64 unless it says. Examples
of the rules are in `RulesTest`.

## 1. Only an arena frees anything

The standard library only uses linear lists, for what it makes on the way to a list or a sort. Nothing else there
is freed on its own. What's replaced stays until its arena is freed:

| | Bytes that stay |
|---|---|
| Each insert into a `Map` that has 100 things in it | about 330 |
| Each line from `S.lines`, when it's folded | a copy of what the last stage gives, which is nothing for an Int or `()` |
| Each element of any other stream | what its stages make |
| Each element that `S.take` counts | 24 to 40 |
| Each `Map.contains`, or `Set.contains` | 16 |

So a loop that keeps one map, or keeps something of each line, needs more memory the longer it
runs. Until there's more, `copy` what's kept into a new arena now and then. That only works where the
program's shape allows it, as an arena goes with a block.

`S.lines` and `S.generate` give each element an arena, which `map` and `filter` use, and only a copy of what the last stage
gives leaves it. So these need no more memory for a long input than for a short one:

    S.lines |> S.filter wanted |> S.iter putLine
    S.lines |> map B.length |> S.fold (\n k. n + k) 0

But `S.lines |> S.fold f x` keeps a copy of every line, as f is taken to keep all that it's given. `map` each to what's wanted
of it first. Where that can't be done, write the loop, with an arena for each line:

    count n =
        @line
        case getLine @line () of
            Nothing -> n
            Just l -> count (n + B.length l)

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
on the branch `pause-linearity`. `proofs/core/` proves a new design for them. Most of it is in the compiler (see
`next.md`), but there's no linear `Map` yet:

- A `linear Map` would free each node as it's replaced. An ordinary one would still leave them.
- The spare copies would still stay if the keys are ordinary, and still without a warning.

## 2. Wasm never frees anything

Arenas are checked, but do nothing when the program runs. Every arena is the one heap, which can only
grow, up to 4GB. `assertEmpty` can't check anything there, so it fails and says so.

To fix it, make arenas out of chunks of the heap, which go back to be used again. There's only one memory,
so an arena can't have 1GB of addresses to itself as it does natively. See `Core.Allocator` in `lang3.mjs`.

The interpreters don't free arenas either. That matters less, as they're for testing.

## 3. Not checked

- **The checker isn't proved, only the rules it follows.** `TypeSystem/Reach.hs` and `TypeSystem/Linear.hs` are
  written from the rules proved in `proofs/core/`, by hand. What tests that they follow them is `stack test`, and the
  fuzzers in `proofs/fuzz/`, which aren't part of it: `Fuzz` for arenas, and `Linear` for linear types. On 2026-12-30
  `Linear` found that something ordinary could be given something linear by `Bx @t x`, or by a constructor used as a
  function, and never free it. Both are refused now.
- **The optimisations were written before linear types, and aren't proved.** `Linear` found the inliner leaving out an
  `open` and not what it frees. An `open` now only goes when the constructor is written where it's opened. `native.sh` also
  compares native code, with and without inlining, with what the interpreter gives, for programs from `Linear` and
  `Fuzz`, and counts the linear cells left.

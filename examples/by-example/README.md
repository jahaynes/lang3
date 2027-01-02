# lang3 by example

The programs from the doc ["lang3 by example"](https://claude.ai/artifact/KKjXbZqeSy7JofS88TGvqA), as ones that run.

    LANG3_STDLIB=/path/to/lang3-stdlib ./run.sh

That builds them somewhere temporary, and compares what each prints with `expected/`. What's in `refused/` has to fail to compile, with the error there.
`Lists`, `Tree`, `Heap`, `Roads` and `Files` are what several examples share, and `Show` prints. Files and
arrays are the library's.

    ./build.sh                  # builds them all into build/
    ./build.sh 17-huffman       # or just some
    build/17-huffman            # from this folder, as some read data/
    ./clean.sh                  # removes what was built

All of these take the `l3c` on `PATH`, or the one that `L3C` says.

Written on 2026-12-30, and brought up to date on 2026-12-31 for the new collection classes. The times are from the 30th.

## What differs from the doc

These are the changes:

| Where | Change | Why |
|---|---|---|
| `Tree.l3` | `contains` and `lookupOr` say `Any k` | without it they refuse the linear keys that the doc's long loop goes on to use |
| `10`, `11`, `12` | the library's `foldl`, `map` and `traverse`, in place of `foldl` and `mapOpen` | the library's work on linear lists now |
| `11` | `Nearest` and `Stack` are a `linear newtype` each, around the heap and the list | a bare `Empty` is taken as an ordinary heap: see 1 below. They cost nothing |
| `05`, `12`, `15` | the library's files, and no `stillOpen` | `System.Linear.File` has them now. An open file has linear memory, which the last line of each would show |
| `14` | the library's `A.make`, `A.get`, `A.set` and `A.free` | `Collections.Array` has them now |
| `20` | `further` is gone | `Cons @tmp x xs` works, though the doc says that it doesn't |

## What to change

The design:

1. **`Empty` and `Nil` are ordinary unless something says otherwise**, even if only the linear kind has the instance
   that's needed. The error is "no such instance", for the ordinary one, and doesn't mention that there's a linear one.
   There's no way to give an expression a type, so it takes a function with a signature, or a `linear newtype` around it.
2. **An array needs its own way to be freed**, `A.free`, as what's declared linear can't have `drop`. It should have `Drop`,
   as a `linear List` of what's in it has.
3. **The quiet leak is real.** In `13`, copying a key at each step leaves 160,000 bytes after 10,000 steps, with 10
   different keys. Copying only new ones leaves 160, and linear keys leave none. Nothing warns about the first.

The compiler:

4. **`case` on something linear says "Unification fail", of ordinary and linear**, which should say to use `view` or `open`.
5. **A foreign function can't take or give a linear type, or one of any type.** So the library's files and
   arrays keep an address in an `Int`, with a newtype around it.

The standard library:

6. **The doc's `TreeSet`** can be a `linear Map a ()`, from `Collections.Linear.Map`, which is balanced. That was added on
   2027-01-01, and the examples still use `Tree.l3`, which isn't.
7. **It has no** `mod`, `range`, `member`, linear `reverse` or `foldOpen`.

## What's slow

- **The doc's `sort` takes 4 times as long as the library's**: 1.1 s and 0.26 s for 1,000,000 numbers. `split` takes
  every other cell, which scatters them. Splitting at the middle takes 0.55 s.
- **`Tree` isn't balanced.** Counting 20,000 keys that are in order takes 1.6 s, and 1,000,000 in no order, of 1,000
  different ones, 0.08 s.
- **`sort`, `range` and others use stack for each element.** It's no trouble in practice: the stack is 1 GB, and `range` was
  fine with 20,000,000.
- The heap, Dijkstra's search and the tree's counts leave next to nothing in the arena, however long they run.

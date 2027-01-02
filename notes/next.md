# Next

As of 2027-01-01, on `any-linear`. What's wrong is in `memory-problems.md`.

## 0. Start here

Written on 2026-12-30, to carry on from another computer. lang3 is on `any-linear` and lang3-stdlib on `strip-linear`.
Each needs the other as it was on that day: the compiler and the stdlib changed together.

**The aim:** bring lang3, then lang3-stdlib, in line with the design doc, "lang3 memory feature matrix"
(https://claude.ai/artifact/LyHspVKNKGcd5owePL4z3w), as far as `proofs/core/` proves it sound. The doc comes first, then
the compiler, then the stdlib. Breaking changes are fine. John makes the commits and branches.

**Check that it works there:**

    export LANG3_STDLIB=/path/to/lang3-stdlib
    stack test                          # 959 in compiler-lib, 159 in interpreters, 220 in codegen
    proofs/check.sh                     # Lean
    proofs/fuzz/run.sh Linear 1 20      # and Fuzz, for arenas: a line with FAULT is a bug
    L3C=/path/to/l3c proofs/fuzz/native.sh Linear 1 20    # and Fuzz
    L3C=/path/to/l3c proofs/fuzz/examples.py    # the proofs' examples, given to the compiler
    proofs/fuzz/planted.sh              # each has some faults, but for Contain

Linear's seeds up to about 30,000 have been used in places, so start higher to find something new. To make a program
with a fault smaller, build `Shrink.hs` as `run.sh` builds the others, and give it the file.

**To do:** "Left to do" comes first. Then section 1 for the proofs, and 2 and 3 for the compiler and the stdlib.

### Done on 2027-01-01

`git status` says what isn't committed yet. What's in lang3 and in lang3-stdlib need each other, so commit them together.

The second part:

- **`Collections.Linear.Map`**, for a `linear Map`, which frees what it replaces. It's the same type as `Collections.Map`'s, whose
  constructors are exported for it. What only views a map stays in `Collections.Map`, and is now for both kinds, with keys
  and values that can be linear: `lookup` (ordinary values only), `contains`, `size`, `foldKeys` and the new `foldBoth`. Counting
  100,000 lines of 100 different words holds 6,400 bytes, and leaves 16 in the arena. `remove` gives back what the key had, so a
  map can be of files. Its test compares it with an ordinary one after each of some thousands of random changes.
- `Map.contains`, and so `Set.contains`, leaves nothing now. It left 16 bytes each time.
- `examples/number-lines.l3` uses `Collections.Linear.Stream`, so each line is freed before the next, as it says.
- `Collections.Linear.Stream` has `unfold`, `generate` and `bracket`. There won't be a `foldCopy` for `Collections.Stream`: its result
  has to be ordinary, so each copy of it would stay. The linear stream's does that job, and leaves nothing if the result is linear.
- `S.pieces`, `S.piecesFrom` and `Buffer.pieces` cut up Bytes, anything read in parts, and the input. The program gives the size of
  the next piece, so what a line or a word is isn't the library's business. `toolkit/take7` is made of it. A piece has to fit in
  memory about five times over, so it's for small ones. `take8` holds no line at all: it's made of
  `Collections.Cursor`, a linear place in the input that carries a result with it, and `Collections.Out`, for what's put. `take6` was the
  first go at that. `O.finish`, of what's in memory, takes about five times as much memory as it gives.
  `take9` is made of `Collections.Edit`: steps as values, joined with `<>`, that can't be connected wrongly. It takes about a third longer
  than `take8`, for asking whether each byte is in reach.
- `Buffer.sift` and `take5` are gone: `Collections.Cursor` and `take8` do that job, and can put and change bytes too. `sift` took 12 to
  20% less time than `take8` when all of a line was kept, and about 17% more when most was skipped, but for short lines.
  What it had that `Cursor` hasn't is a state to decide by, while still writing a run at once. That could be a `copyWhile` with a state:
  `copyScan : ((s, Word, Word) -> s, s -> Bool, s, Word, Cursor Out) ->IO Cursor Out`, where next is given the byte before too. Tried in `take8`,
  on 100MB: 0.56s and not 0.64s for long lines kept whole, but 0.67s and not 0.58s for three words of short ones. So it's to be
  added when something needs it, such as copying up to a quote that isn't escaped, and not for speed.
- Found with those, and not done: `putLine` flushes after each line, which is most of the time of a program that prints a lot, and
  `Core.Bytes.byteAt` takes two calls.
- **Arrays are read and written by instructions**, `ReadElement` and `WriteElement`, on every target and in the machines'
  interpreters. In lang3 they're `primitive loadByte` and so on, in `Core/Memory.l3`: see `arrayPrimitives` in
  `Core/Primitive.hs`. To all that comes before code generation they're foreign functions, so nothing is moved past a write.
  Programs that go by the byte take 5 to 25% less time. An array is a length and then its elements, as `Bytes` are.
- **Arrays and `linear Bytes` have one allocator**, in `Core.c` and `Core.linux-x86_64.s`, which says how it works. It replaces
  `malloc`, and the linear heap isn't held to 1 GB any more. Against before: many small arrays 0.15 s, not 0.33; gathering 64 MB
  0.08 s and 137 MB, not 0.41 s and 337 MB. Arrays alone need no C of their own now.
- **An array has room for more than its length.** `A.push` and `A.append` fill it, and `A.withRoom` and `A.reserve` make it. Nothing
  that hasn't been set can be read, so nothing is cleared: only `A.make n 0` fills with zeros, and not if the pages are fresh.
- **The x86-64 code for both has only been run in an emulator, on a Mac.** It gave what the Mac did for `take8`, `take9`, and tests of
  arrays and of the allocator. Codegen's tests on Linux still have to be run, and its speed measured.
- An instance's method that takes only the ordinary kind of a `view` now gets the error that mentions `view`. `instanceSigs`
  had renamed the variable that says so.
- The online docs have `linear Bytes`, and `view T` for any T, and `isVowel` takes `Bytes`.
- All the tests pass on a Mac (arm64), and so do `examples.py`, `loops.py`, and `native.sh` for `Linear` and `Fuzz`.

The first part:

- **`linear Bytes`.** `B.toLinear` makes them, and `drop` frees them, by `Core.Bytes.release`, which `Specialise.hs` puts in.
  They have `Copy`, `Eq` and `Ord`. They're in the linear heap: see `l3_block` in `Core.c` and
  `Core.linux-x86_64.s`.
- **`Collections.Linear.Stream`**, whose lines are linear Bytes. A stream is a state and a step from it, so its type doesn't
  have the result's, and elements, state and result can all be linear. The state is in the type, and each `take`, `append`
  and `flatMap` adds to it. Counting 100,000 lines of 100 different words holds 5,600 bytes, and 35MB with
  `Collections.Stream` and a `Map`. It's about as fast.
- **`view T` is of either kind, for any data type T, and Bytes**: in any function's signature, a method's and a foreign
  function's. A tree's children are then of the tree's kind. It's rules 12 and 17 in `proofs/core/README.md`, and proved:
  `view_either`, and `lookAny`, which had to be made more general. In the compiler it's `eitherKind` in `Core/Module.hs`.
- In lang3-stdlib, in the first part: `Collections/Linear/Stream.l3` is new, and `Core/Bytes.l3`, `Copy.l3`, `Eq.l3`, `Ord.l3` and `IO.l3` changed.

What `view T` being of either kind refuses, that it didn't before:

- Giving it to what looks for an ordinary one, as `isVowel` does in a `Set Bytes`. Its parameter has to be `Bytes`, and not a view.
- Giving a tree's children to a function of a `view List (Rose Int)`, which is of ordinary trees. Take a `Rose Int`, and not a view.
- `fold`, of Foldable, on what might be either, as each kind of list has its own instance. `List.foldl` is for both.

### Left to do

0. **The rest of `Collections/memory.c`**, so that input and output through arrays work on every target with no C to link. Speed comes first, and wasm
   only mustn't be ruled out: assume that it will free memory one day.
   - `O.finish` could give its array as `linear Bytes` with no copy. `release` works out a block's size from the length of
     what's in it, so the block would first have to be made that size, and the elements start 16 bytes later in an array.
   - Reading the input into an array, and writing part of one, as functions of each runtime. `putLine` and `Collections.Out`
     have to stay in order, so they'd share a buffer.
   - `Core.Bytes.byteAt` could be `loadByte`, as the layout is the same.
1. **`view T` inside a function's type**, as in `(view List a -> Int) -> Int`, is only of the ordinary one. For either, what it's
   given would have to be polymorphic, and only top levels are. It goes with section 1.

Not proved: that the host's functions only look at the Bytes that they view, and that the compiler does as the design says.

**Decided on 2026-12-31:** the collection classes, in https://claude.ai/artifact/VBVFFdWwydFnLUE5EHYzNF, which the
compiler, the stdlib and `proofs/core/Infer.lean` now follow. `map` is pure, `traverse` is for functions with effects, and
`Any a` in a class's method goes by the container (`anyElement` in `TypeSystem/Types.hs`, and `own` in the proof). What let
`f{e}` be a type with nowhere to keep an effect, `TypeSystem/Slots.hs`, is gone.

**Decided on 2026-12-30:**

- The dataflow pass is gone, and inlining (`Inline.hs`, `WithoutClosures.hs` and `IdleArenas.hs`) stays.
  Since 2026-12-31 it makes a linear constructor where it's used (`moved` in `Inline.hs`), so one that's opened in the same
  turn of a loop is never made.
- `Optimisation/LoopState.hs`, new on 2026-12-31, gives a loop the fields of a constructor that it takes apart each time, so a
  stream's state isn't made for each element: `take`, `map`, `filter` and `fold` are the loop that would be written by hand.
  `l3c --no-loop-state` leaves it out. With two takes, only the first one's count is done. What's ordinary is left alone if
  the loop needs it whole. `proofs/fuzz/loops.py 1 200` tests it, as `Fuzz` and `Linear` don't make such loops.
  A linear constructor only counts if it's written in the call: one that's named and viewed first would never be freed.
  That making ordinary state again is safe is proved, of a model of it, in `proofs/core/Moved.lean`.
- `data` or `newtype` starts a type's definition, after `linear` if it's always linear: `linear newtype File = File Int`.
  A newtype costs nothing: `Optimisation/Unwrap.hs` takes it off, in values and in types, after everything's checked. One
  that's made from itself stays as `data`. `l3c --no-unwrap` leaves them all. The proof has no newtypes, as to the checker one is `data`.
- The doc doesn't have `Dup` as a class any more. A type is ordinary or it isn't, as in the compiler. The proof still
  calls that `Cap.dup`.
- A `let` that uses itself has to be written as a function, `let f n = ..`, as in the proof. `let xs = Cons 1 xs` and
  `let f = g (\y. f y)` are errors (`TypeSystem/RecursiveValues.hs`).

## 1. Add to the core language what it leaves out

`proofs/core/` proves a design with effects, arenas, linear types and classes together. Its README has the
rules, and all that's left out. Top-level values, as the compiler has them, and groups of local functions
that use each other were added on 2026-12-30. A program can't write such a group yet: `parseBinding` in
`Parse/Expression.hs` only makes a `let` of one binding, though what comes after the parser takes more. What's left:

- local functions that are polymorphic. The compiler doesn't have them either: a `let`'s names are monomorphic

## 2. Fit lang3 to it

The checker, the language and the standard library, in this order. Breaking changes are fine.

1. **Linear types: done.** `linear` at a use or on a declaration, `open`, `view` and `case`, `Any`,
   `Drop`, `drop`, instances for linear types, contexts on a class's methods, `view (a -> b)` that captures views, one
   `view List a` for both kinds, pairs of up to five, and copies that the compiler writes (`TypeSystem/Copies.hs`) all
   work from the parser to native code. `TypeSystem/Linear.hs` checks them by the rules of `proofs/core/Check.lean`.
   It's written to follow them, and isn't itself proved. A linear thing can have at most 62 fields.
   A lambda can say which parameters it views, `\(view x). size x`, and so can `let f (view x) = ...`. With
   `let view f = \n. size x + n` it can have views in it. What it views is the proof's `lend`: it can't be used up until
   the end of the block that f is in, so using it up afterwards takes a block of its own for f.
2. **The standard library's temporary lists are linear now**, in `Collections.List` and the merge sort. Streams
   pass linear cells between their stages. `List`, `Maybe` and `Map` have linear instances of `Functor`,
   `Traverse` and `Foldable`, so a `linear List` can be of files. `Collections.Linear.Map` makes a
   `linear Map`.
3. **Arenas: done.** `TypeSystem/Reach.hs` has the proved rule for leaving one, in place of the old rules and of
   `sealed`, which is gone. What each function keeps is recorded for each module, and an error names the function that's
   called. It isn't itself proved either. `proofs/fuzz/Fuzz.hs` tests it, and finds each of nine faults put in it on
   purpose. `Linear.hs` there does the same for linear types, and finds twelve of
   thirteen. It misses one where another check refuses the same programs: that what's ordinary holds nothing linear.

## 3. Smaller things

- **Local functions that use each other**, which John would like, but not in a hurry. A `let` has only ever had one binding.
  It needs syntax, and `parseBinding` in `Parse/Expression.hs` to make a `Let` of several. Inference, `Reach.hs` and
  the code generator take several already, though no program has tested that, and `HasTy.group` in the proof has the rule.
  Top-level functions can already call each other, without using up the stack.
- **`S.fold` keeps every element that it's given**: `Collections.Linear.Stream` is for when that matters. And `S.iterate`'s
  stages have no arena. `S.lines` and `S.generate` keep only what comes out of the last stage. See `memory-problems.md`.
- **To decide: should declaring a type `linear` always rule out `Drop`?** It does now. That's right for a `File`, but a type
  that only holds memory, like an array, then needs a function of its own to free it: see `free` in the
  library's `Collections/Array.l3`.
- **Wasm never frees anything**, linear things included. Put off on purpose. See `memory-problems.md`.

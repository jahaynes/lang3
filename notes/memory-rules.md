# Memory rules

What the checkers accept and refuse, by example. Each rule has a number, so that code, tests
and proofs can refer to it.

**Every example here is a test.** `TypeSystem.RulesTest` checks that each one that says
`works` is accepted, and that each one that says `refused` is, with that in its error. To
change a rule, change it here first.

What's missing or broken is in `memory-problems.md`.

| | | Checked by |
|---|---|---|
| **A** | Arenas: nothing that's needed can be in one that's been freed | `TypeSystem/Reach.hs` |
| **V** | `view`: only looks at a parameter | `TypeSystem/Reach.hs` |
| **S** | `sealed`: a function that gives nothing of its own | `TypeSystem/Reach/Promises.hs` |
| **M** | Where those two words can go | `TypeSystem/Marks.hs` |

The examples share these.

```
-- before every example
import Collections.List (List(..)) qualified as L
import Collections.Map (Map) qualified as M

Node = End | Node Int Node
Box a = Box a

look : view Node -> Int
look n = case n of
    End -> 0
    Node k _ -> k
```

## A. Arenas

`@tmp` on a line of its own makes an arena, which is freed when its block ends. `f @tmp x`
has what `f` allocates go there.

### A1. A block can't give back anything that's in its arena

```
-- works: a number has nothing in it
f : Int -> Int
f n =
    @tmp
    L.length (L.reverse @tmp (Cons n Nil))
```
```
-- works: the copy isn't in @tmp
f : Int -> List Int
f n =
    @tmp
    copy (L.reverse @tmp (Cons n Nil))
```
```
-- works: the cells are new, and the elements were there before
f : List Bytes -> List Bytes
f xs =
    @tmp
    L.filter (\_. True) (L.reverse @tmp xs)
```
```
-- refused: may still need what's in @tmp
f : Int -> List Int
f n =
    @tmp
    L.reverse @tmp (Cons n Nil)
```

### A2. Nor hide it in something else

```
-- refused: may still need what's in @tmp
f : Int -> Box (List Int)
f n =
    @tmp
    let xs = L.reverse @tmp (Cons n Nil)
    Box xs
```
```
-- refused: may still need what's in @tmp
f : Int -> (Int -> Int)
f n =
    @tmp
    let xs = L.reverse @tmp (Cons n Nil)
    \k. k + L.length xs
```

### A3. What a function makes goes in the arena that it's called in, wherever the function was

```
-- works
Make a = Make (Int -> a)
run : Make a -> a
run m = case m of
    Make g -> g 1
f : Make (List Int) -> Int
f m =
    @tmp
    L.length (run @tmp m)
```
```
-- works: it's called in the caller's
Make a = Make (Int -> a)
run : Make a -> a
run m = case m of
    Make g -> g 1
f : Make (List Int) -> List Int
f m = run m
```
```
-- refused: may still need what's in @tmp
Make a = Make (Int -> a)
run : Make a -> a
run m = case m of
    Make g -> g 1
f : Make (List Int) -> List Int
f m =
    @tmp
    run @tmp m
```
```
-- refused: may still need what's in @tmp
Make a = Make (sealed (Int -> a))
run : Make a -> a
run m = case m of
    Make g -> g 1
f : Make (List Int) -> List Int
f m =
    @tmp
    run @tmp m
```
```
-- refused: may still need what's in @tmp
Make a = Make (Int -> a)
run : (Int -> Make a) -> a
run h = case h 1 of
    Make g -> g 1
f : (Int -> Make a) -> a
f h =
    @tmp
    run @tmp h
```

What it gives could have what it was given in it as well, however many functions are in between.

```
-- refused: may still need what's in @tmp
twice : (Int -> (Int -> a)) -> a
twice g = (g 1) 1
f : (List Int -> a) -> a
f h =
    @tmp
    let xs = L.reverse @tmp (Cons 1 Nil)
    twice (\_. \_. h xs)
```

## V. view

### V1. view a: the result has nothing of it

```
-- refused: can only view x
f : view a -> Box a
f x = Box x
```

### V2. view List a: the result has none of its cells, but can have its elements

```
-- works
first : view List a -> Maybe a
first xs = case xs of
    Nil -> Nothing
    Cons x _ -> Just x
```
```
-- refused: can only view xs
rest : view List a -> List a
rest xs = case xs of
    Nil -> Nil
    Cons _ xt -> xt
```

### V3. A function that's relied on to view has to

```
-- works
total : view List Int -> Int
total xs = L.length xs
app : (view List Int -> a) -> a
app g =
    @tmp
    g (L.reverse @tmp (Cons 1 Nil))
f : () -> Int
f () = app total
```
```
-- refused: this function can only view
keep : List Int -> List Int
keep xs = xs
app : (view List Int -> a) -> a
app g =
    @tmp
    g (L.reverse @tmp (Cons 1 Nil))
f : () -> List Int
f () = app keep
```

It's still so if the function that relies on it comes out of an `if`, or is named by a pattern.

```
-- refused: this function can only view
keep : List Int -> List Int
keep xs = xs
app : (view List Int -> a) -> a
app g =
    @tmp
    g (L.reverse @tmp (Cons 1 Nil))
f : Bool -> List Int
f b =
    let h = if b then app else app
    h keep
```
```
-- refused: this function can only view
keep : List Int -> List Int
keep xs = xs
app : (view List Int -> a) -> a
app g =
    @tmp
    g (L.reverse @tmp (Cons 1 Nil))
f : () -> List Int
f () = case app of
    h -> h keep
```

And for one that's in a data type.

```
-- refused: this function can only view
Looker = Looker (view List Int -> List Int)
keep : List Int -> List Int
keep xs = xs
f : () -> Looker
f () = Looker keep
```

### V4. A class's view binds its instances

```
-- refused: can only view
Name = Name Bytes
instance Copy Name
    copy n = n
```

## S. sealed

### S1. What a sealed function gives can't come from what it captured

```
-- works
Gen a = Gen (sealed (Int -> a))
g : Int -> Gen Int
g k = Gen (\n. n + k)
```
```
-- refused: has to be sealed
Gen a = Gen (sealed (Int -> a))
g : List Int -> Gen (List Int)
g xs = Gen (\n. xs)
```

## M. Where the words can go

Anywhere that one wouldn't be checked, or would do nothing, is refused.

| | Goes on | |
|---|---|---|
| `view` | a parameter, or a type variable inside one | `view List a`, `List (view a)` |
| `sealed` | a function that's a parameter, a result or a field | `sealed (a -> b)` |

### M1. view is only for parameters

```
-- refused: view only goes on a function's parameter
f : List a -> view List a
f xs = xs
```
```
-- refused: view only goes on a function's parameter
Ref a = Ref (view a)
```
```
-- refused: inside one it only goes on a type variable
f : List (view List a) -> Int
f xs = 3
```
```
-- refused: view is forgotten on a function inside another type
f : (List (view Node -> Int), view Node) -> Int
f gs n = 3
```

A data type of its own does it.

```
-- works
Looker = Looker (view Node -> Int)
f : (List Looker, view Node) -> Int
f ls n = case ls of
    Nil -> 0
    Cons l lt -> case l of
        Looker g -> g n + f lt n
```

### M2. sealed is only for functions, and not inside another type

Callers believe `sealed`, and nothing checks what's put in a `List`. Before this was refused, it
let what's in a freed arena be used.

```
-- refused: sealed only goes on a function
f : sealed Int -> Int
f n = n
```
```
-- refused: sealed can't go inside another type
f : List (sealed (Int -> List Int)) -> List Int
f gs = case gs of
    Cons g _ -> g 1
    Nil -> Nil
```

### M3. Two together need brackets

```
-- works
f : view (sealed (Int -> Int)) -> Int
f g = g 1
```
```
-- refused: sealed needs brackets here
f : view sealed (Int -> Int) -> Int
f g = 3
```

## How sure we are

The proof is of a small model of the checker, written by hand. Nothing ties it to the
Haskell but the fuzzer, which runs what the checker accepts, and looks for uses of what's been
freed.

The last three examples in A3 used to be accepted, and crash. The proof was right, as in the model
what any call gives can be in the allocator in use (`Gives`). The Haskell is finer, to accept more:
it works out from the types which things could be new. That's where the mistakes were, and where to
look for others.

| | Proved for the model | Fuzzed |
|---|---|---|
| A, V1, V2 | `Arena.safety` | `Fuzz` |
| S | `Arena.safety` | `Fuzz` |
| M2, inside another type | `Arena.leaks_unchecked` | `Fuzz` |
| The rest of M | no | no |
| Everything else | no | only by chance |

`leaks_unchecked` and `leaks_faults` are the old mistake in M2: a seal that's relied on, but not
checked, lets a program pass that goes wrong. The model says that every seal that's relied on has to
be checked (`Fits.sealed`). That `Marks.hs` refuses every place where it wouldn't be isn't proved.

To see that the fuzzer can find mistakes, these were put in the checker on purpose. Each was
found in under a minute by 4 to 6 processes, but often by few of the seeds, so a short run that finds
nothing says little:

| Mistake | Found by | Seeds |
|---|---|---|
| `sealed` inside another type is accepted (M2) | `Fuzz` | 2 of 32 |
| `checkSealed` isn't done (S1) | `Fuzz` | 6 of 32 |
| What a sealed function in a data type makes is missed (A3) | `Fuzz` | 2 of 32 |
| What a function makes is missed, if another function gives it (A3) | `Fuzz` | 2 of 32 |
| So is what it gives of what it has (A3) | `Fuzz` | 2 of 32 |

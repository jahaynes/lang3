# Memory rules

What the checkers accept and refuse, by example. Each rule has a number, so that code, tests
and proofs can refer to it.

**Every example here is a test.** `TypeSystem.RulesTest` checks that each one that says
`works` is accepted, and that each one that says `refused` is, with that in its error. To
change a rule, change it here first.

What's missing or broken is in `memory-problems.md`. Which library functions work on linear
elements is in `data-structure-summary.md`.

| | | Checked by |
|---|---|---|
| **A** | Arenas: nothing that's needed can be in one that's been freed | `TypeSystem/Reach.hs` |
| **L** | Linear values are used up exactly once | `TypeSystem/Linear.hs` |
| **V** | `view`: only looks at a parameter | both |
| **O** | `once`: a type variable that could be linear | `TypeSystem/Linear.hs` |
| **S** | `sealed`: a function that gives nothing of its own | `TypeSystem/Reach/Promises.hs` |
| **M** | Where those three words can go | `TypeSystem/Marks.hs` |

The examples share these. A `Node` is linear, and a `Box` is whatever's in it.

```
-- before every example
import Collections.List (List(..)) qualified as L
import Collections.Map (Map) qualified as M

linear Node = End | Node Int Node
Box a = Box a
Two a = Two a a

look : view Node -> Int
look n = view n of
    End -> 0
    Node k _ -> k

free : Node -> ()
free n = open n of
    End -> ()
    Node _ rest -> free rest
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
run m = view m of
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
run m = view m of
    Make g -> g 1
f : Make (List Int) -> List Int
f m = run m
```
```
-- refused: may still need what's in @tmp
Make a = Make (Int -> a)
run : Make a -> a
run m = view m of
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
run m = view m of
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
run h = view h 1 of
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

## L. Linear values

`linear` before a type has its objects freed one at a time, by `open`. `view x of` looks
without freeing.

### L1. Use it up exactly once

Giving it to a function, putting it in something, returning it, `open` and `leave` all use it
up.

```
-- works
f : Node -> Int
f n = open n of
    End -> 0
    Node k rest ->
        free rest
        k
```
```
-- works: leave gives it to its arena, to free later
f : Node -> ()
f n = leave n
```
```
-- refused: never used up
f : Node -> Int
f n = 3
```
```
-- refused: already been used up
f : Node -> Two Node
f n = Two n n
```

### L2. Look at it as often as you like, but only before that

```
-- works
f : Node -> Int
f n =
    let k = look n + look n
    free n
    k
```
```
-- refused: already been used up
f : Node -> Int
f n =
    free n
    look n
```

### L3. Every path has to agree

```
-- works
f : (Bool, Node) -> ()
f b n = if b then free n else leave n
```
```
-- refused: by some of these alternatives, but not by others
f : (Bool, Node) -> Int
f b n =
    let u = if b then free n else ()
    3
```
```
-- works: a path that ends the program doesn't count
import Core.Error (fail)
f : (Bool, Node) -> ()
f b n = if b then free n else fail "no"
```
```
-- refused: may not be evaluated
eat : Node -> Bool
eat n =
    free n
    True
f : (Bool, Node) -> Bool
f b n = b && eat n
```

### L4. What holds something linear is linear

```
-- works
f : Node -> List Node
f n = Cons n Nil
```
```
-- refused: already been used up
f : List Node -> Two (List Node)
f xs = Two xs xs
```
```
-- works: a List Int isn't
f : List Int -> Two (List Int)
f xs = Two xs xs
```

### L5. Functions can look at one from outside, but not use it up

They could be called twice. A function that looks at one can't be used after it's gone.

```
-- works
f : Node -> Int
f n =
    let g = \k. k + look n
    let r = g 1 + g 2
    free n
    r
```
```
-- refused: a function can only view n
f : Node -> (() -> ())
f n = \u. free n
```
```
-- refused: still needed
f : Node -> Int
f n =
    let g = \k. k + look n
    free n
    g 1
```
```
-- refused: a function can't hold something linear
add : (Node, Int) -> Node
add n k = Node k n
f : Node -> (Int -> Node)
f n = add n
```

### L6. open is only for something linear that's yours, and names all that's linear in it

```
-- refused: only something linear can be opened
f : List Int -> Int
f xs = open xs of
    Nil -> 0
    Cons x _ -> x
```
```
-- refused: only viewed here
f : view Node -> Int
f n = open n of
    End -> 0
    Node k rest ->
        free rest
        k
```
```
-- refused: _ would forget it
f : Node -> Int
f n = open n of
    End -> 0
    Node k _ -> k
```

### L7. It has to have a name to be looked at

```
-- refused: nothing would use it up
f : Int -> Int
f k = look (Node k End)
```
```
-- works
f : Int -> Int
f k =
    let n = Node k End
    let r = look n
    free n
    r
```

### L8. It can't be a top-level value, or part of itself

A constructor with no fields is fine anywhere, as there's nothing to free.

```
-- works
none : Node
none = End
```
```
-- refused: a top-level value can be used any number of times
one : Node
one = Node 1 End
```
```
-- refused: can't refer to itself
f : Int -> Node
f k =
    let n = Node k n
    n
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
first xs = view xs of
    Nil -> Nothing
    Cons x _ -> Just x
```
```
-- refused: can only view xs
rest : view List a -> List a
rest xs = view xs of
    Nil -> Nil
    Cons _ xt -> xt
```

### V3. A function that views isn't one that uses up, or the other way round

```
-- works
f : (Node -> (), Node) -> ()
f g n = g n
h : Node -> ()
h n = f free n
```
```
-- refused: doesn't treat its linear arguments as it needs to
f : (Node -> Int, Node) -> Int
f g n = g n
h : Node -> Int
h n = f look n
```
```
-- refused: doesn't treat its linear arguments as it needs to
f : (view Node -> (), Node) -> ()
f g n =
    g n
    free n
h : Node -> ()
h n = f free n
```

It's the same for a function that's in a data type.

```
-- works
Looker = Looker (view Node -> Int)
f : (Looker, Node) -> Int
f l n = view l of
    Looker g ->
        let k = g n + g n
        free n
        k
h : Node -> Int
h n = f (Looker look) n
```
```
-- refused: doesn't treat its linear arguments as it needs to
Looker = Looker (view Node -> Int)
total : Node -> Int
total n =
    free n
    1
h : () -> Looker
h () = Looker total
```
```
-- refused: never used up
Looker = Looker (view Node -> Int)
f : (Looker, Node) -> Int
f l n = view l of
    Looker g -> g n
```

A function that comes out of an `if`, a `case` or a block is only known by its type without marks, so
one that views can't, unless where it's going says that it views.

```
-- works
app : (view Node -> Int, Node) -> Int
app g n =
    let k = g n
    free n
    k
f : (Bool, Node) -> Int
f b n = app (if b then look else look) n
```
```
-- refused: doesn't treat its linear arguments as it needs to
f : (Bool, Node) -> Int
f b n = (if b then look else look) n
```
```
-- refused: doesn't treat its linear arguments as it needs to
f : (Maybe Int, Node) -> Int
f m n =
    let g = view m of
            Nothing -> look
            Just _ -> look
    g n
```
```
-- refused: doesn't treat its linear arguments as it needs to
f : Node -> Int
f n =
    let g =
            let k = 1
            look
    g n
```

Nor can one that relies on being given one that views. This one would read n after it's freed.

```
-- refused: doesn't treat its linear arguments as it needs to
eat : Node -> Int
eat n =
    free n
    1
both : (view Node -> Int, Node) -> Int
both g n =
    let u = g n
    let k = look n
    free n
    k + u
f : (Bool, Node) -> Int
f b n =
    let h = if b then both else both
    h eat n
```

It's the same for one that a pattern names. The first of these would never free n, and the second would
read it after it's freed.

```
-- refused: doesn't treat its linear arguments as it needs to
f : Node -> Int
f n = view look of
    g -> g n
```
```
-- refused: doesn't treat its linear arguments as it needs to
eat : Node -> Int
eat n =
    free n
    1
both : (view Node -> Int, Node) -> Int
both g n =
    let u = g n
    let k = look n
    free n
    k + u
f : Node -> Int
f n = view both of
    h -> h eat n
```

It can't be given to something that takes just any `a`, as the `view` would be lost there. That's
so for a parameter and for what's in a data type.

```
-- refused: doesn't treat its linear arguments as it needs to
f : (view Node -> Int) -> ()
f g = leave g
```
```
-- refused: doesn't treat its linear arguments as it needs to
Looker = Looker (view Node -> Int)
f : Looker -> ()
f l = view l of
    Looker g -> leave g
```

### V4. A class's view binds its instances

```
-- refused: can only view
Name = Name Bytes
instance Copy Name
    copy n = n
```

### V5. view List a works on linear elements if the body only looks

That's worked out from the body, so it's not promised. For a promise, see O3.

```
-- works
count : view List a -> Int
count xs = view xs of
    Nil -> 0
    Cons _ xt -> 1 + count xt
f : view List Node -> Int
f ns = count ns
```

## O. once

### O1. A generic function needs it to be given something linear

```
-- works
pass : once a -> a
pass x = x
f : Node -> Node
f n = pass n
```
```
-- refused: its type doesn't say that it's used just once
pass : a -> a
pass x = x
f : Node -> Node
f n = pass n
```
```
-- refused: its type doesn't say that it's used just once
pass x = x
f : Node -> Node
f n = pass n
```

### O2. Then it has to keep rules L1 to L8 for everything of that type

One `once` is for the whole signature.

```
-- refused: already been used up
f : once a -> Two a
f x = Two x x
```
```
-- refused: y is linear, but it's never used up
f : (once a, a) -> a
f x y = x
```

### O3. view List (once a) promises to only look, whatever a is

```
-- works
count : view List (once a) -> Int
count xs = view xs of
    Nil -> 0
    Cons _ xt -> 1 + count xt
f : view List Node -> Int
f ns = count ns
```
```
-- refused: only viewed here
eat : List (once a) -> ()
eat xs = open xs of
    Nil -> ()
    Cons x xt ->
        leave x
        eat xt
count : view List (once a) -> ()
count xs = eat xs
```

What it gives can still need what it looked at, if its type says so to whoever calls it. An `a` could
be a function, which could look at anything beside it.

```
-- works
Beside k a = Beside k a
get : view Beside (once k) a -> a
get b = view b of
    Beside _ x -> x
f : Node -> Int
f n =
    let b = Beside n 2
    let k = get b
    open b of
        Beside m _ -> free m
    k
```
```
-- refused: is still needed here
Beside k a = Beside k a
get : view Beside (once k) a -> a
get b = view b of
    Beside _ x -> x
f : (Node, Int -> Int) -> Int
f n g =
    let b = Beside n g
    let h = get b
    open b of
        Beside m _ -> free m
    h 1
```

### O4. In an instance, it goes in the head

If an instance has it, its superclass's instance has to as well.

```
-- works
instance Drop a => Drop (Box (once a))
    drop b = open b of
        Box x -> drop x
f : Box (List (Map Int Int)) -> ()
f b = drop b
```
```
-- refused: marked once where the instance is written
instance Drop a => Drop (Box a)
    drop b = ()
f : Box (Map Int Int) -> ()
f b = drop b
```
```
-- refused: so its superclass's instance
class Act f
    act : f a -> f a
class Act f => More f
    more : f a -> f a
Fn r a = Fn (r -> Int)
instance Act (Fn r)
    act g = g
instance More (Fn (once r))
    more g = g
```

### O5. A class's own variable doesn't need it

It's allowed there, as in `drop : once a -> ()`, but changes nothing.

```
-- works
class Size a
    size : a -> Int
instance Size Node
    size n =
        free n
        1
f : Node -> Int
f n = size n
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
| `once` | a type variable, in a signature or an instance's head | `once a`, `List (once a)` |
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
f ls n = view ls of
    Nil -> 0
    Cons l lt -> view l of
        Looker g -> g n + f lt n
```

### M2. once is only for type variables, and not in data types

```
-- refused: once only goes on a type variable
f : once List a -> List a
f xs = xs
```
```
-- refused: once doesn't go in a data type
Fn a = Fn (once a -> Int)
```

### M3. sealed is only for functions, and not inside another type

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
f gs = view gs of
    Cons g _ -> g 1
    Nil -> Nil
```

### M4. Two together need brackets

```
-- works
f : view (once a) -> Int
f x = 3
```
```
-- refused: once needs brackets here
f : view once a -> Int
f x = 3
```

## What the rules don't say

They're about what's safe. What's freed is another matter: `once` has no effect on that, and
using something up doesn't always free it. See `memory-problems.md`.

## How sure we are

The proofs are of small models of the checkers, written by hand. Nothing ties them to the
Haskell but the fuzzers, which run what the checkers accept, and look for uses of what's been
freed.

The last three examples in A3 used to be accepted, and crash. The proof was right, as in the model
what any call gives can be in the allocator in use (`Gives`). The Haskell is finer, to accept more:
it works out from the types which things could be new. That's where the mistakes were, and where to
look for others.

| | Proved for the model | Fuzzed |
|---|---|---|
| A, V1, V2 | `Arena.safety` | `Fuzz`, `Both` |
| V3 | no | `Both` |
| L1, L2, L4 to L6 | `Linear.safety` | `Both`, `linear.py` |
| A and L together | `Both.safety` | `Both` |
| O1 to O3 | `Linear.generic_safety` | `Both` |
| S | `Arena.safety` | `Fuzz` |
| M3, inside another type | `Arena.leaks_unchecked` | `Fuzz` |
| The rest of M | no | no |
| Everything else | no | only by chance |

`leaks_unchecked` and `leaks_faults` are the old mistake in M3: a seal that's relied on, but not
checked, lets a program pass that goes wrong. The model says that every seal that's relied on has to
be checked (`Fits.sealed`). That `Marks.hs` refuses every place where it wouldn't be isn't proved.

To see that the fuzzers can find mistakes, these were put in the checker on purpose. Each was
found in under a minute by 4 to 6 processes, but often by few of the seeds, so a short run that finds
nothing says little:

| Mistake | Found by | Seeds |
|---|---|---|
| `sealed` inside another type is accepted (M3) | `Fuzz` | 2 of 32 |
| `checkSealed` isn't done (S1) | `Fuzz` | 6 of 32 |
| What a sealed function in a data type makes is missed (A3) | `Fuzz` | 2 of 32 |
| What a function makes is missed, if another function gives it (A3) | `Fuzz` | 2 of 32 |
| So is what it gives of what it has (A3) | `Fuzz` | 2 of 32 |
| `sameMarks` isn't done (V3) | `Both` | 5 of 36 |
| What's put in a field isn't checked to keep its `view` (V3) | `Both` | 3 of 36 |

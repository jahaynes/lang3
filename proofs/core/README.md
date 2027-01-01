# A core for lang3: effects, arenas and linear types together

`./check.sh` checks it all in under a minute. It needs only Lean 4 (4.37.1).

| File | |
|---|---|
| `Language.lean` | Types, terms, an evaluator that faults on any misuse of memory, and the typing rules |
| `Soundness.lean` | `safety`: what's well typed never faults, leaks nothing linear, and does no IO if it's pure. `top_once`: a top-level value is only made once |
| `Moved.lean` | A call's ordinary arguments can be made again in the arena that it's called in, as `Optimisation/LoopState.hs` does. `moved_safe`: that never faults or leaks. `moved_same`: it gives the same, and says the same. It's of a model of that pass, and not of its code |
| `Check.lean` | A checker that runs. `accepted_safe`: what it accepts is safe |
| `Infer.lean` | Hindley-Milner inference in front of the checker. Not proved: the checker looks at what it gives |
| `Examples.lean` | Programs that are accepted and refused, some of them run without the checker to show the fault |
| `Algorithms.lean` | Sorts, trees, a heap, Dijkstra's search and others, mostly with linear data, run to check their answers |

## Rules that the proof needed

1. **What a call views has to be there after the call has used up the rest.** `f (view x) x` is refused.
2. **A function that captures a view has a type of its own**, a local one. It can only be viewed, and has none of
   `Dup`, `Drop` and `Copy`. So `view` does make a difference for functions. Without that, `back : Dup a => view a -> a`
   would let one out.
3. **`open` is for what's linear, `view` for anything, and `case` for what's ordinary**. `open x of` uses x up and
   frees its cell, and what was in it is owned: `open_linear`. `view x of` leaves x, and what's in it is viewed. What's in
   something ordinary is ordinary, so it can be kept. A view can't be opened. `case` is only in inference, which refuses
   it for what's linear or might be, and then it's a `view`. So the rules and the proof don't have it.
4. **Where a cell is goes by its type.** Something linear is never in an arena: `VT.linear`. Any data type T has a linear
   twin, `linear T`, as if it were declared again, with the same constructors: `twins_same`. Where T has itself inside it,
   `linear T` has itself, and so are any types that it's inside there: a `linear Tree` has its children in a `linear List`.
   What it's of is left alone, so a `linear List (List Int)` has ordinary lists in it. Inference works out which of the two
   a constructor makes: it's the linear one if it's opened, and otherwise the ordinary one if nothing says.
   **An ordinary value only holds ordinary values**: `VT.pure`, and `run_pure` for whatever any expression gives. It's
   asked of what's put in it, not of its type, so `List File` is a type that only has an empty list.
   **A type variable is ordinary, unless its signature says `Any a`**: `plain_dup`, `plain_at`. An `Any a` has to be used
   once on each path, can't be put in something ordinary, and takes `Drop a` to drop: `use_once`, `not_ignored`,
   `any_not_held`, `any_drop`. Neither is inferred. **So is a class's own `a`**, unless it's `class Any a =>`, and then only
   something ordinary can have an instance: `class_plain`. An `Any a` that has such a class is ordinary too, as it has to be.
   `class Functor f` is for ordinary types of ordinary things, and `class Any f => LFunctor f`, with
   `lmap : (Any a, Any b) => (a ->e b, f a) ->e f b`, is for linear ones, of anything.
   **One class for both** is made out of two of those, in inference: `own` in `SMethod`, and `Source.expand`. In
   `class Any f => Functor f`, with `map : (Any a, Any b) => (a -> b, f a) -> f b`, a and b can be linear where f is, and
   not for a `List`, or for an f that could be either. The checker sees two ordinary classes, so the proof covers it as it is.
5. **Leaving an arena** goes by the type of what's given (nothing ordinary in it), or by what its last line uses. A
   copy will do, and so will anything from outside the block, or a call that keeps nothing from inside it. So will a
   lambda, if all that it captures could leave and it doesn't name the block's arena: its type wouldn't say, but it can
   be seen. An `Int` never needs an arena, even one that was matched out of something there.
   **A call keeps an argument if that may be in what it gives.** For a top level that's called by its name, that's seen
   from its body, by this same rule: `HasTy.call`. For anything else, which is a method, a parameter or a lambda, it's every
   argument, as its body isn't known. It can't go by types: a `view a`, even with `Any a`, can be given back by an instance
   for `List Int`, or by a function that it was given to. Inference finds the fewest that will do, and the checker checks them.
   So a change to a function's body can make a call to it be refused, with its type the same.
6. **`error` can leave anything unused**, as nothing comes after it.
7. **`copy` only views what it copies.** So a block that copies something linear has to drop the original as well.
8. **`Dup` extends `Drop`**, for type variables as well.
9. **An instance's method is checked against the class's type**, for every type that the instance is for. A caller knows
   only that type. So an instance can't drop, use up or do what the class doesn't say.
10. **Something linear can hold something plain.** The plain part stays in its arena, and outlives the cell.
11. **A class can extend others**, and `Drop`, `Dup` and `Copy`. `Ord a =>` is short for `(Ord a, Eq a) =>`, and an
    instance has to have what its class extends, by what it asks for and other instances. `DT.enough`: whoever has the
    short one has the long one. So dictionaries need nothing inside them for it, and classes that extend each other do no
    harm. Safety doesn't depend on any of this.
12. **`view List a` in a signature is a view of a `List a` or of a `linear List a`.** It's short for a type variable f that's
    either (`Cap.kind`), and a `view f a`. `lookAny` is the rule for matching on one, and `HasTy.sub` makes it a `look` once
    it's known which it is. That's always so when it's run, so `run` has nothing to do for it. f has no `Dup`, `Drop` or
    `Copy`: `either_nothing`. So the list can't be kept, dropped or copied, and what was made in an arena can't be taken for
    something linear. With `Any a` as well, one `length` is for ordinary lists, linear ones, and lists of files.
    **It isn't only for lists**: it's for any ordinary data type. `view_either` says that a body that's checked once with a
    `view T` is right for both.
    What has itself inside another type, as a tree has in its list of children, has that linear too when it's linear itself.
    So `lookAny` asks that a body is right for each of the two, with the same code. The checker checks it twice:
    `ATm.each`, and `lookAll`. For a list, or what doesn't have itself in it (`twins_kind`), the two are the same.
    **It's so in a class's method as well**, where the list is a type variable of the method's own. So an instance has to be
    right for either.
    `view List (Tree a)` is of either kind of list, but of ordinary trees. So a tree's children can go to a
    function for a list of anything, as `List.foldl` is, but not to one that says that. Nor to a class's method, as
    Foldable's `fold`: there's an instance for each kind of list, and nothing says which it is.
    What takes a `view a` to look for it among others, as a set's `contains` does, can't be given one. A plain `a` is ordinary,
    so a `view a` can be kept, and a linear one would then be freed while it's still used: `giveBack`, in `Examples.lean`.
    So its parameter is `Bytes`, and not `view Bytes`. What's ordinary can be shared, so that costs nothing.
13. **`(a, b)` needs no rules.** It's a data type with one constructor, `Pair a b`, that's ordinary unless it's written
    `linear (a, b)`. So a function that gives a linear value and what's left of another can give both in one.
14. **A pattern inside a pattern is a match inside a match.** `open` opens all of them, so each has to be linear. Which arm
    it is has to be found by looking, before any of the inner ones are opened, as another arm may want them whole.
15. **A top-level value is made the first time it's used, in arena 0, and kept.** Arena 0 is never freed, so what's kept can
    be used from anywhere, and a block can give it back: `HasTy.top`. It has to be pure, as nothing says when it's made, and
    ordinary, as it can be used twice. It's made once for each of the dictionaries that it's given, whatever types it's
    used at, and is right for them all: `TopOk`. After that it stays as it was: `top_once`. One that needs its own value
    to be made is an error, and not a fault.
16. **Local functions that use each other are made together, and share what they capture**: `HasTy.group`. So if any of them
    needs something in an arena, none of them can leave it, and if one may capture views then they all may, and are all
    local. In memory they'd refer to each other. Here a function has the code of its whole group instead, and a call gives it
    all of them, so no value has itself in it. Only the code differs between them, so they're all there or none is.

17. **`linear Bytes` need no rules.** As far as memory goes, `Bytes` are a data type with an Int in it: one object, with
    nothing in it that's anywhere else. So they have a linear twin as anything does, with `Drop` and `Copy`, and it can leave an
    arena. `view Bytes` is of either, as for a list.

`../fuzz/examples.py` gives every example here to the real compiler too, and says where it doesn't agree. The few places
where it's known not to are listed there, with why.

A lambda's marks (which parameters it views, and whether it may capture views) come from the type of what it's given to,
or are written.

## What isn't in it

- An error for a data type that's declared ordinary with something linear in it. It can't be made, but it can be declared
- `view T` being for either kind inside a function's type, as in `(view List a -> Int) -> Int`. That's of the ordinary one. What
  it's given would have to be polymorphic itself, and only top levels are
- Giving a function that takes an `a` to what wants one that takes a `view a`, where `a` is ordinary. A lambda will do
- One function that maps over both ordinary lists and files, and gives a list of the same kind. A class can: see rule 4. `copy` doesn't turn a type into its linear twin
- `List File` having Dup. Its only value could be shared safely, but its type says it can't be, or dropped if it's of files
- An ordinary value that's dropped on one path and not on another. The checker refuses it, and the typing rules don't
- Using an ordinary value after `drop`. The checker and the typing rules refuse it, and the compiler doesn't. It's harmless,
  as dropping something ordinary does nothing
- The allocator. Here a freed cell's number is never used again, so that nothing uses a freed cell is what's proved. That the
  allocator can then give its memory to another is taken for granted
- Freeing an arena before a tail call
- An `Int` that's too big. Here they're unbounded, and in the compiler that ends the program, as `error` does
- C functions, the host's own for Bytes, and the primitives for arrays, whose address is only an `Int` here. The compiler believes a `view` on one's parameter, so C that gives back or keeps
  what it only views is unsafe
- Giving a function only some of its arguments
- `Cons @tmp x xs`, which puts a constructor's cell in an arena
- That a type whose constructors have no fields, like `Bool`, uses no memory, and so can always leave an arena
- Data types with more or fewer than two constructors, and patterns inside patterns. Both are written out as what they come to
- Default methods, and instances of `Drop`, `Dup` and `Copy` that aren't the compiler's.
  Nothing stops two instances for one type
- `Any f, Num (f a) =>` doesn't come with the `Dup` that `Any a, Num a =>` does, as that can only be asked of type variables
- Dictionaries as values. Here they're known when a program is compiled, as when each function is specialised
- Kinds: `Int Int` is a type, with nothing in it
- Local polymorphism: only top levels are polymorphic
- Mutable references. One that could hold something ordinary would break rule 5
- That inference finds a type whenever there is one
- Effects are compared as lists, not sets, when they're inside another type. That can only refuse too much
- The Haskell compiler

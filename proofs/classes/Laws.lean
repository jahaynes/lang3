/-! # Do the collection classes make sense?

    A model of what the instances compute, not of lang3's types: Signatures.lean has those.
    An effect is a `Prog`: a program that says things, in order. `a ->e b` is `α → Prog β`. -/

variable {α β γ : Type}

/-- What was said, and the result. -/
abbrev Prog (α : Type) := List String × α

namespace Prog
def ret (x : α) : Prog α := ([], x)
def andThen (p : Prog α) (f : α → Prog β) : Prog β := (p.1 ++ (f p.2).1, (f p.2).2)
def say (s : String) : Prog Unit := ([s], ())

@[simp] theorem ret_then (x : α) (f : α → Prog β) : (ret x).andThen f = f x := by simp [ret, andThen]
@[simp] theorem then_ret (p : Prog α) : p.andThen ret = p := by simp [ret, andThen]
@[simp] theorem then_then (p : Prog α) (f : α → Prog β) (g : β → Prog γ) :
    (p.andThen f).andThen g = p.andThen fun x => (f x).andThen g := by simp [andThen, List.append_assoc]
end Prog
open Prog

/-! ## Functor and Traversable, for what's here now

    `map` takes pure functions, and is List.map. `traverse : (a ->e b, f a) ->e f b` runs the effects now, in order. -/

def traverse (f : α → Prog β) : List α → Prog (List β)
  | [] => ret []
  | x :: xs => (f x).andThen fun y => (traverse f xs).andThen fun ys => ret (y :: ys)

/-- So map needs no code of its own: `map f xs = traverse f xs`. -/
theorem traverse_pure (f : α → β) (xs : List α) : traverse (fun x => ret (f x)) xs = ret (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [traverse, ih]

/-- A map can be joined to a traverse after it, or before it. -/
theorem map_traverse (f : α → β) (g : β → Prog γ) (xs : List α) : traverse g (xs.map f) = traverse (fun x => g (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [traverse, ih]
theorem traverse_map (f : α → Prog β) (g : β → γ) (xs : List α) :
    ((traverse f xs).andThen fun ys => ret (ys.map g)) = traverse (fun x => (f x).andThen fun y => ret (g y)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [traverse, ← ih, then_then, ret_then, List.map_cons]

def tell (s : String) (x : Nat) : Prog Nat := (say (s ++ toString x)).andThen fun _ => ret x

/-- Two traverses can't: all of the first's effects come before the second's. -/
theorem traverse_order : (traverse (tell "f") [1, 2]).andThen (traverse (tell "g")) ≠ traverse (fun x => (tell "f" x).andThen (tell "g")) [1, 2] := by
  intro h
  have : ["f1", "f2", "g1", "g2"] = ["f1", "g1", "f2", "g2"] := congrArg Prod.fst h
  exact absurd this (by decide)

/-- One for each, whatever the effects do: so nothing linear is lost, or used twice. -/
theorem traverse_length (f : α → Prog β) (xs : List α) : (traverse f xs).2.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [traverse, andThen, ret] using ih

/-- How to write it, so that it doesn't use the stack: what's done is kept in reverse. -/
def traverseOnto (f : α → Prog β) (done : List β) : List α → Prog (List β)
  | [] => ret done.reverse
  | x :: xs => (f x).andThen fun y => traverseOnto f (y :: done) xs
theorem traverseOnto_eq (f : α → Prog β) (xs : List α) (done : List β) :
    traverseOnto f done xs = (traverse f xs).andThen fun ys => ret (done.reverse ++ ys) := by
  induction xs generalizing done with
  | nil => simp [traverseOnto, traverse]
  | cons x xs ih => simp [traverseOnto, traverse, ih]
theorem traverse_tail (f : α → Prog β) (xs : List α) : traverseOnto f [] xs = traverse f xs := by
  simp [traverseOnto_eq]

/-- `tryTraverse : (a ->e Maybe b, List a) ->e Maybe (List b)` -/
def tryTraverse (f : α → Prog (Option β)) : List α → Prog (Option (List β))
  | [] => ret (some [])
  | x :: xs => (f x).andThen fun
    | none => ret none
    | some y => (tryTraverse f xs).andThen fun r => ret (r.map (y :: ·))
/-- Nothing after the first Nothing is run. -/
theorem tryTraverse_stops (f : α → Prog (Option β)) (x : α) (xs ys : List α) (h : (f x).2 = none) :
    tryTraverse f (x :: xs) = tryTraverse f (x :: ys) := by
  have : ∀ zs, tryTraverse f (x :: zs) = ((f x).1, none) := by
    intro zs; simp [tryTraverse, andThen, h, ret]
  rw [this, this]
/-- If none fail, it's traverse. -/
theorem tryTraverse_all (f : α → Prog β) (xs : List α) :
    tryTraverse (fun x => (f x).andThen fun y => ret (some y)) xs = (traverse f xs).andThen fun ys => ret (some ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [tryTraverse, traverse, ih]

/-! ## The same, for what waits

    A stream, or a parser, is what it does when run with a function for each element. -/

def Later (α : Type) := (α → Prog Unit) → Prog Unit

namespace Later
def map (f : α → β) (s : Later α) : Later β := fun k => s fun x => k (f x)
/-- S.traverse : (a ->e b, Stream e a) -> Stream e b -/
def traverse (f : α → Prog β) (s : Later α) : Later β := fun k => s fun x => (f x).andThen k
def pure (x : α) : Later α := fun k => k x
def bind (s : Later α) (f : α → Later β) : Later β := fun k => s fun x => f x k
def begin : List α → Later α
  | [] => fun _ => ret ()
  | x :: xs => fun k => (k x).andThen fun _ => begin xs k

/-- The same laws: map is traverse with a pure function, so it needs no code of its own here either. -/
theorem traverse_pure (f : α → β) (s : Later α) : s.traverse (fun x => ret (f x)) = s.map f := by funext k; simp [traverse, map]
theorem map_traverse (f : α → β) (g : β → Prog γ) (s : Later α) : (s.map f).traverse g = s.traverse fun x => g (f x) := rfl
theorem traverse_map (f : α → Prog β) (g : β → γ) (s : Later α) : (s.traverse f).map g = s.traverse fun x => (f x).andThen fun y => ret (g y) := by
  funext k; simp [traverse, map]
/-- And one more, that lists don't have: two traverses are one. It's why a stream's stages can be fused. -/
theorem traverse_traverse (f : α → Prog β) (g : β → Prog γ) (s : Later α) : (s.traverse f).traverse g = s.traverse fun x => (f x).andThen g := by
  funext k; simp [traverse]

example : (((begin [1, 2]).traverse (tell "f")).traverse (tell "g") fun _ => ret ()).1 = ["f1", "g1", "f2", "g2"] := by decide
example : ((_root_.traverse (tell "f") [1, 2]).andThen (_root_.traverse (tell "g"))).1 = ["f1", "f2", "g1", "g2"] := by decide

/-- What's mapped is the same whether it's before or after the stream is begun. -/
theorem begin_map (f : α → β) (xs : List α) : begin (xs.map f) = (begin xs).map f := by
  funext k
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, begin, ih, map]

/-! ### Monad: pure functions, as for map -/
theorem pure_bind (x : α) (f : α → Later β) : (pure x).bind f = f x := rfl
theorem bind_pure (s : Later α) : s.bind pure = s := rfl
theorem bind_assoc (s : Later α) (f : α → Later β) (g : β → Later γ) : (s.bind f).bind g = s.bind fun x => (f x).bind g := rfl
/-- A >>= whose function has effects is a traverse, and then a >>= that hasn't. So nothing is lost. -/
def bindE (s : Later α) (f : α → Prog (Later β)) : Later β := fun k => s fun x => (f x).andThen fun t => t k
theorem bindE_eq (s : Later α) (f : α → Prog (Later β)) : s.bindE f = (s.traverse f).bind id := by funext k; simp [bindE, traverse, bind]
end Later

/-! ## Monad, for what's here now

    With pure functions, List's and Maybe's laws are those that everyone knows. -/

theorem list_assoc (xs : List α) (f : α → List β) (g : β → List γ) : (xs.flatMap f).flatMap g = xs.flatMap fun x => (f x).flatMap g :=
  List.flatMap_assoc ..
theorem maybe_assoc (m : Option α) (f : α → Option β) (g : β → Option γ) : (m.bind f).bind g = m.bind fun x => (f x).bind g := by cases m <;> rfl

/-- One with effects, which runs f on each element and joins what it gives. -/
def bindE (xs : List α) (f : α → Prog (List β)) : Prog (List β) := match xs with
  | [] => ret []
  | x :: xs => (f x).andThen fun ys => (bindE xs f).andThen fun zs => ret (ys ++ zs)
/-- It's a traverse and then a >>= too, with the effects in the same order. -/
theorem bindE_eq (xs : List α) (f : α → Prog (List β)) : bindE xs f = (traverse f xs).andThen fun yss => ret (yss.flatMap id) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bindE, traverse, ih]
/-- If Monad took functions with effects, its third law would fail for a List. -/
theorem bindE_order : bindE [1, 2] (fun x => (tell "f" x).andThen fun y => bindE [y] fun z => (tell "g" z).andThen fun w => ret [w]) ≠
    (bindE [1, 2] fun x => (tell "f" x).andThen fun y => ret [y]).andThen fun n => bindE n fun z => (tell "g" z).andThen fun w => ret [w] := by
  intro h
  have : ["f1", "g1", "f2", "g2"] = ["f1", "f2", "g1", "g2"] := congrArg Prod.fst h
  exact absurd this (by decide)

/-! ## Set isn't a Functor

    A set of what an Ord can tell apart. Mapping can make two elements the same, so it has to look
    for those, which takes an Ord of what it makes: `Functor`'s map isn't given one. -/

def mapSet [DecidableEq β] (f : α → β) (s : List α) : List β := (s.map f).eraseDups

/-- Without that, what it gives isn't a set. -/
example : ([1, 2, 3].map (· / 2)).Nodup → False := by decide
example : mapSet (· / 2) [1, 2, 3] = [0, 1] := by decide

/-- And with an Ord that calls different things equal, mapping twice isn't mapping once. Here one
    only looks at a pair's first half. -/
structure Loose where (key : Nat) (rest : Nat)
def looseSet (s : List Loose) : List Loose := s.foldr (fun x out => if out.any (·.key == x.key) then out else x :: out) []
example : ((looseSet ([1, 2].map fun n => ⟨0, n⟩)).map (·.rest)).length = 1 ∧ ([1, 2].map fun n => (Loose.mk 0 n).rest).length = 2 := by decide

#print axioms traverse_map
#print axioms traverse_tail
#print axioms tryTraverse_all
#print axioms bindE_eq
#print axioms Later.traverse_traverse
#print axioms Later.begin_map
#print axioms Later.bindE_eq

import Laws

/-! # The laws again, for Stream and Parser as the library has them

`Later` in Laws.lean leaves out that a stream can stop early, and that a parser can fail. These are copied from
Collections/Stream.l3 and Parser/Parser.l3, a line for a line, so if those change then so should this. What's left out is
arenas, where each cell is, and the streams that aren't from a list. -/

variable {α β γ δ ρ : Type}
open Prog

inductive Got (β : Type) where | skip | yield (y : β) | reached (g : Got β)
inductive State (ρ : Type) where | more (r : ρ) | counting (k : Nat) (st : State ρ) | stopped (st : State ρ)

def State.isStopped : State ρ → Bool
  | .stopped _ => true
  | _ => false

def Stream' (β ρ α : Type) := (α → Prog (Got β)) → (State ρ → Got β → Prog (State ρ)) → State ρ → Prog (State ρ)

namespace Stream'

def traverse (f : α → Prog γ) (s : Stream' β ρ α) : Stream' β ρ γ := fun stage sink st => s (fun x => (f x).andThen stage) sink st
def map (f : α → γ) (s : Stream' β ρ α) : Stream' β ρ γ := s.traverse fun x => ret (f x)
def join (s t : Stream' β ρ α) : Stream' β ρ α := fun stage sink st =>
  (s stage sink st).andThen fun next => if next.isStopped then ret next else t stage sink next
def empty : Stream' β ρ α := fun _ _ st => ret st

def loopList (stage : α → Prog (Got β)) (sink : State ρ → Got β → Prog (State ρ)) (st : State ρ) : List α → Prog (State ρ)
  | [] => ret st
  | x :: xt => (stage x).andThen fun got => (sink st got).andThen fun next => if next.isStopped then ret next else loopList stage sink next xt
def begin (xs : List α) : Stream' β ρ α := fun stage sink st => loopList stage sink st xs

def count (k : Nat) (st : State ρ) : State ρ := if k ≤ 1 || st.isStopped then .stopped st else .counting (k - 1) st
def counting (sink : State ρ → Got β → Prog (State ρ)) (st : State ρ) : Got β → Prog (State ρ)
  | .reached g => match st with
    | .counting k inner => (sink inner g).andThen fun st => ret (count k st)
    | st => ret st
  | _ => ret st
def uncount : State ρ → State ρ
  | .counting _ inner | .stopped inner => inner
  | .more r => .more r
def take (n : Nat) (s : Stream' β ρ α) : Stream' β ρ α := fun stage sink st =>
  if n ≤ 0 then ret st else (s (fun x => (stage x).andThen fun g => ret (.reached g)) (counting sink) (.counting n st)).andThen fun st => ret (uncount st)

def each (f : State ρ → β → Prog (State ρ)) (st : State ρ) : Got β → Prog (State ρ)
  | .yield y => f st y
  | _ => ret st
def bind (s : Stream' α ρ α) (f : α → Prog (Stream' β ρ γ)) : Stream' β ρ γ := fun stage sink st =>
  s (fun x => ret (.yield x)) (each fun st x => (f x).andThen fun t => t stage sink st) st

def unwrap : State ρ → ρ
  | .more r => r
  | .counting _ inner | .stopped inner => unwrap inner
def fold (f : ρ → α → Prog ρ) (z : ρ) (s : Stream' α ρ α) : Prog ρ :=
  (s (fun x => ret (.yield x)) (each fun st x => (f (unwrap st) x).andThen fun r => ret (.more r)) (.more z)).andThen fun st => ret (unwrap st)
def «end» (s : Stream' α (List α) α) : Prog (List α) := (fold (fun xs x => ret (x :: xs)) [] s).andThen fun xs => ret xs.reverse

/-! ## Functor and traverse -/

theorem map_id (s : Stream' β ρ α) : s.map id = s := by funext _ _ _; simp [map, traverse]
theorem map_map (f : α → γ) (g : γ → δ) (s : Stream' β ρ α) : (s.map f).map g = s.map fun x => g (f x) := by
  funext _ _ _; simp [map, traverse]
/-- Two stages are one, whatever effects they have, and wherever it's stopped. -/
theorem traverse_traverse (f : α → Prog γ) (g : γ → Prog δ) (s : Stream' β ρ α) : (s.traverse f).traverse g = s.traverse fun x => (f x).andThen g := by
  funext _ _ _; simp [traverse]

/-! ## Semigroup and Monoid -/

theorem join_assoc (s t u : Stream' β ρ α) : (s.join t).join u = s.join (t.join u) := by
  funext stage sink st
  simp only [join, then_then]
  congr 1; funext next
  cases h : next.isStopped <;> simp [h]
theorem join_empty (s : Stream' β ρ α) : s.join empty = s := by
  funext stage sink st; simp only [join, empty, ite_self]; exact then_ret _
/-- A stream is never run from a state that's stopped: each that runs one looks first. -/
theorem empty_join (s : Stream' β ρ α) (stage sink) {st : State ρ} (h : st.isStopped = false) : empty.join s stage sink st = s stage sink st := by
  simp [join, empty, h]
theorem begin_append (xs ys : List α) (stage sink) : ∀ {st : State ρ}, st.isStopped = false →
    (begin (xs ++ ys) : Stream' β ρ α) stage sink st = (begin xs).join (begin ys) stage sink st := by
  induction xs with
  | nil => intro st h; simp [begin, join, loopList, h]
  | cons x xt ih =>
    intro st h
    simp only [begin, join, loopList, List.cons_append, then_then] at ih ⊢
    congr 1; funext got; congr 1; funext next
    cases h' : next.isStopped
    · simpa [h'] using ih h'
    · simp [h']

/-! ## >>=, whose function can have effects, as a stream runs it when it gets to that element -/

theorem bind_assoc (s : Stream' α ρ α) (f : α → Prog (Stream' γ ρ γ)) (g : γ → Prog (Stream' β ρ δ)) :
    (s.bind f).bind g = s.bind fun x => (f x).andThen fun t => ret (t.bind g) := by
  funext _ _ _; simp [bind]

/-! ## fold, end and take -/

theorem fold_begin (f : ρ → α → Prog ρ) (xs : List α) (z : ρ) : (begin xs).fold f z = xs.foldl (fun p x => p.andThen fun r => f r x) (ret z) := by
  have out : ∀ (xs : List α) (p : Prog ρ), xs.foldl (fun p x => p.andThen fun r => f r x) p = p.andThen fun r => xs.foldl (fun p x => p.andThen fun r => f r x) (ret r) := by
    intro xs
    induction xs with
    | nil => intro p; simp
    | cons x xt ih => intro p; simp only [List.foldl_cons, ret_then]; rw [ih, then_then]; congr 1; funext r; rw [ih (f r x)]
  induction xs generalizing z with
  | nil => simp [fold, begin, loopList, unwrap]
  | cons x xt ih =>
    simp only [fold, begin] at ih ⊢
    rw [List.foldl_cons, ret_then, out]
    simp only [loopList, each, unwrap, ret_then, then_then, State.isStopped, Bool.false_eq_true, ↓reduceIte, ih]

/-- What `end` does from a state, with a stage that has effects and a take in front. -/
theorem taking (f : α → Prog β) (xs : List α) : ∀ (n : Nat) (ys : List β),
    (loopList (fun x => (f x).andThen fun y => (ret (.yield y)).andThen fun g => ret (.reached g))
      (counting (each fun st x => (ret (x :: unwrap st)).andThen fun r => ret (State.more r))) (.counting (n + 1) (.more ys)) xs).andThen
        (fun st => ret (unwrap (uncount st))) = (_root_.traverse f (xs.take (n + 1))).andThen fun zs => ret (zs.reverse ++ ys) := by
  induction xs with
  | nil => intro n ys; simp [loopList, _root_.traverse, uncount, unwrap]
  | cons x xt ih =>
    intro n ys
    simp only [loopList, ret_then, then_then, counting, each, unwrap, count, State.isStopped, Bool.or_false, decide_eq_true_eq, List.take_succ_cons, _root_.traverse]
    congr 1; funext y
    cases n with
    | zero => simp [uncount, unwrap, _root_.traverse]
    | succ n => simpa [State.isStopped] using ih n (y :: ys)

/-- So take gives the first n, and nothing is run for any after those. -/
theorem end_take (f : α → Prog β) (xs : List α) (n : Nat) : ((((begin xs).traverse f).take n).end) = _root_.traverse f (xs.take n) := by
  cases n with
  | zero => simp [«end», fold, take, unwrap, _root_.traverse]
  | succ n =>
    have := congrArg (fun p => p.andThen fun xs => ret xs.reverse) (taking f xs n [])
    simp only [then_then, ret_then, List.append_nil, List.reverse_reverse, then_ret] at this
    simpa [«end», fold, take, traverse, begin] using this
end Stream'

/-! ## Parser -/

/-- E is what was expected furthest on, and S is the input that's left. -/
def Parser' (E S ρ α : Type) := E → S → (α → E → S → Prog ρ) → (E → Prog ρ) → (α → E → S → Prog ρ) → (E → Prog ρ) → Prog ρ

namespace Parser'
variable {E S : Type}
def traverse (f : α → Prog β) (p : Parser' E S ρ α) : Parser' E S ρ β := fun e s took stuck ok no =>
  p e s (fun x e rest => (f x).andThen fun y => took y e rest) stuck (fun x e rest => (f x).andThen fun y => ok y e rest) no
def map (f : α → β) (p : Parser' E S ρ α) : Parser' E S ρ β := p.traverse fun x => ret (f x)
def pure (x : α) : Parser' E S ρ α := fun e s _ _ ok _ => ok x e s
def bind (p : Parser' E S ρ α) (f : α → Parser' E S ρ β) : Parser' E S ρ β := fun e s took stuck ok no =>
  p e s (fun x e rest => f x e rest took stuck took stuck) stuck (fun x e rest => f x e rest took stuck ok no) no
def or (p q : Parser' E S ρ α) : Parser' E S ρ α := fun e s took stuck ok no => p e s took stuck ok fun e => q e s took stuck ok no
def try' (p : Parser' E S ρ α) : Parser' E S ρ α := fun e s took _ ok no => p e s took no ok no

theorem map_id (p : Parser' E S ρ α) : p.map id = p := by funext _ _ _ _ _ _; simp [map, traverse]
theorem map_map (f : α → β) (g : β → γ) (p : Parser' E S ρ α) : (p.map f).map g = p.map fun x => g (f x) := by
  funext _ _ _ _ _ _; simp [map, traverse]
theorem traverse_traverse (f : α → Prog β) (g : β → Prog γ) (p : Parser' E S ρ α) : (p.traverse f).traverse g = p.traverse fun x => (f x).andThen g := by
  funext _ _ _ _ _ _; simp [traverse]
theorem pure_bind (x : α) (f : α → Parser' E S ρ β) : (pure x).bind f = f x := rfl
theorem bind_pure (p : Parser' E S ρ α) : p.bind pure = p := rfl
theorem bind_assoc (p : Parser' E S ρ α) (f : α → Parser' E S ρ β) (g : β → Parser' E S ρ γ) : (p.bind f).bind g = p.bind fun x => (f x).bind g := rfl
/-- As Core/Monad.l3 says: to use one with effects, traverse first. -/
theorem map_bind (p : Parser' E S ρ α) (f : α → β) : p.map f = p.bind fun x => pure (f x) := by
  funext _ _ _ _ _ _; simp [map, traverse, bind, pure]
theorem or_assoc (p q r : Parser' E S ρ α) : (p.or q).or r = p.or (q.or r) := rfl
theorem try_try (p : Parser' E S ρ α) : p.try'.try' = p.try' := rfl
end Parser'

/-! ## List, whose >>= is two folds -/

theorem bind_list (xs : List α) (f : α → List β) : (xs.foldl (fun ys x => (f x).foldl (fun zs y => y :: zs) ys) []).reverse = xs.flatMap f := by
  have inner : ∀ (as bs : List β), as.foldl (fun zs y => y :: zs) bs = as.reverse ++ bs := by
    intro as; induction as with
    | nil => simp
    | cons a t ih => intro bs; simp [ih]
  have outer : ∀ (xs : List α) (ys : List β), xs.foldl (fun ys x => (f x).foldl (fun zs y => y :: zs) ys) ys = (xs.flatMap f).reverse ++ ys := by
    intro xs; induction xs with
    | nil => simp
    | cons x t ih => intro ys; rw [List.foldl_cons, ih, inner, List.flatMap_cons, List.reverse_append, List.append_assoc]
  rw [outer, List.append_nil, List.reverse_reverse]
theorem list_pure_bind (x : α) (f : α → List β) : [x].flatMap f = f x := by simp
theorem list_bind_pure (xs : List α) : (xs.flatMap fun x => [x]) = xs := by simp

#print axioms Stream'.join_assoc
#print axioms Stream'.bind_assoc
#print axioms Stream'.fold_begin
#print axioms Stream'.end_take
#print axioms Parser'.bind_assoc
#print axioms bind_list

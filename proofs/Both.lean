/-
  Arenas and linear values in one program.

  Arena.lean says nothing of nodes being freed one at a time, and Linear.lean nothing of
  arenas. Here's a language with both, where using anything that either has freed is a
  fault. `arena` and `linear` are a program as each of those sees it. Neither kind of
  freeing changes what's evaluated, so whatever goes wrong here goes wrong in one of
  those, and a program that passes both checks is safe.
-/
import Arena
import Linear
namespace Both
open Arena (Val)

/-- As in Arena.lean, with `open`, and with which constructors are linear. -/
inductive Tm
  | var (i : Nat) | lit (z : Int) | add (a b : Tm)
  | lam (caps acaps : List Nat) (body : Tm)
  | app (f a : Tm)
  | appAt (k : Nat) (f a : Tm)
  | con (lin tag : Bool) (a b : Tm)
  | case (opening : Bool) (e ifT ifF : Tm)
  | lett (e b : Tm)
  | arena (b : Tm)
  | arenaTail (e f a : Tm)
  /-- A top level that's a function, by its body. -/
  | top (body : Tm)

inductive Obj
  | con (lin tag : Bool) (a b : Val)
  | clo (arenas : List Nat) (env : List Val) (body : Tm)

structure St where
  objs : List (Nat × Obj)
  next : Nat
  dead : List Nat
  freed : List Nat

inductive Res
  | timeout | fault | ok (s : St) (v : Val)

def Res.andThen (r : Res) (f : St → Val → Res) : Res :=
  match r with
  | .timeout => .timeout
  | .fault => .fault
  | .ok s v => f s v

def St.alive (s : St) (α : Nat) : Prop := α < s.next ∧ α ∉ s.dead
instance (s : St) (α : Nat) : Decidable (s.alive α) := inferInstanceAs (Decidable (_ ∧ _))

def alloc (s : St) (α : Nat) (o : Obj) : Res :=
  if s.alive α then .ok { s with objs := s.objs ++ [(α, o)] } (.loc s.objs.length) else .fault

/-- Anything that's used has to be in an arena that's still there, and not opened. -/
def eval : Nat → St → Nat → List Nat → List Val → Tm → Res
  | 0, _, _, _, _, _ => .timeout
  | j + 1, s, cur, as, env, e => match e with
    | .var i => match env[i]? with
      | some v => .ok s v
      | none => .fault
    | .lit z => .ok s (.int z)
    | .add a b => (eval j s cur as env a).andThen fun s v => (eval j s cur as env b).andThen fun s w =>
        match v, w with
        | .int x, .int y => .ok s (.int (x + y))
        | _, _ => .fault
    | .lam caps acaps body => alloc s cur (.clo (acaps.map (as.getD · 0)) (caps.map (env.getD · (.int 0))) body)
    | .app f a => (eval j s cur as env f).andThen fun s vf => (eval j s cur as env a).andThen fun s va => call j s cur vf va
    | .appAt k f a => match as[k]? with
      | none => .fault
      | some α => (eval j s cur as env f).andThen fun s vf => (eval j s cur as env a).andThen fun s va => call j s α vf va
    | .con l t a b => (eval j s cur as env a).andThen fun s v => (eval j s cur as env b).andThen fun s w => alloc s cur (.con l t v w)
    | .case o e t f => (eval j s cur as env e).andThen fun s v => match v with
      | .int _ => .fault
      | .loc l => match s.objs[l]? with
        | some (α, .con _ tag x y) =>
            if s.alive α ∧ l ∉ s.freed then eval j { s with freed := if o then l :: s.freed else s.freed } cur as (x :: y :: env) (if tag then t else f) else .fault
        | _ => .fault
    | .lett e b => (eval j s cur as env e).andThen fun s v => eval j s cur as (v :: env) b
    | .arena b => (eval j { s with next := s.next + 1 } cur (as ++ [s.next]) env b).andThen fun s' v => .ok { s' with dead := s.next :: s'.dead } v
    | .arenaTail e f a => (eval j { s with next := s.next + 1 } cur (as ++ [s.next]) env e).andThen fun s₁ v =>
        (eval j s₁ cur (as ++ [s.next]) (v :: env) f).andThen fun s₂ vf => (eval j s₂ cur (as ++ [s.next]) (v :: env) a).andThen fun s₃ va =>
          call j { s₃ with dead := s.next :: s₃.dead } cur vf va
    | .top b => eval j s cur [] [] (.lam [] [] b)
where
  call (j : Nat) (s : St) (cur : Nat) (f a : Val) : Res := match f with
    | .int _ => .fault
    | .loc l => match s.objs[l]? with
      | some (α, .clo as env body) => if s.alive α ∧ l ∉ s.freed then eval j s cur as (a :: .loc l :: env) body else .fault
      | _ => .fault

/-! ## As Arena.lean sees it, where nothing's opened -/

def Tm.arenas : Tm → Arena.Tm
  | .var i => .var i
  | .lit z => .lit z
  | .add a b => .add a.arenas b.arenas
  | .lam caps acaps b => .lam caps acaps b.arenas
  | .app f a => .app f.arenas a.arenas
  | .appAt k f a => .appAt k f.arenas a.arenas
  | .con _ t a b => .con t a.arenas b.arenas
  | .case _ e t f => .case e.arenas t.arenas f.arenas
  | .lett e b => .lett e.arenas b.arenas
  | .arena b => .arena b.arenas
  | .arenaTail e f a => .arenaTail e.arenas f.arenas a.arenas
  | .top b => .top (.lam [] [] b.arenas)

def Obj.arenas : Obj → Arena.Obj
  | .con _ t a b => .con t a b
  | .clo as env b => .clo as env b.arenas

def St.arenas (s : St) : Arena.St := ⟨s.objs.map fun (α, o) => (α, o.arenas), s.next, s.dead⟩

/-! ## As Linear.lean sees it, where there's only one arena

  It numbers variables from the outside in: ρ is what each variable is there, and n is
  how many there are. -/

/-- In a function: its argument, itself, and what it captures. -/
def inFun (m : Nat) : List Nat := (m + 1) :: 0 :: List.range' 1 m

def Tm.linear (ρ : List Nat) (n : Nat) : Tm → Linear.Tm
  | .var i => .var (ρ.getD i n)
  | .lit z => .lit z
  | .add a b => .add (a.linear ρ n) (b.linear ρ n)
  | .lam caps _ b => .lam (caps.map (ρ.getD · n)) (b.linear (inFun caps.length) (caps.length + 2))
  | .app f a | .appAt _ f a => .app (f.linear ρ n) (a.linear ρ n)
  | .con l t a b => .con l t (a.linear ρ n) (b.linear ρ n)
  | .case true e t f => .opened (e.linear ρ n) (t.linear (n :: (n + 1) :: ρ) (n + 2)) (f.linear (n :: (n + 1) :: ρ) (n + 2))
  | .case false e t f => .viewed (e.linear ρ n) (t.linear (n :: (n + 1) :: ρ) (n + 2)) (f.linear (n :: (n + 1) :: ρ) (n + 2))
  | .lett e b => .lett (e.linear ρ n) (b.linear (n :: ρ) (n + 1))
  | .arena b => b.linear ρ n
  | .arenaTail e f a => .lett (e.linear ρ n) (.app (f.linear (n :: ρ) (n + 1)) (a.linear (n :: ρ) (n + 1)))
  | .top b => .lam [] (b.linear (inFun 0) 2)

def value : Val → Linear.Val
  | .int z => .int z
  | .loc l => .loc l

def Obj.linear : Obj → Linear.Obj
  | .con l t a b => .con l t (value a) (value b)
  | .clo _ env b => .clo (env.map value) (b.linear (inFun env.length) (env.length + 2))

def St.linear (s : St) : Linear.St := ⟨s.objs.map fun (_, o) => o.linear, s.freed⟩

/-! ## Neither changes what's evaluated -/

/-- With longer to run, a program does the same. -/
theorem more {code} : ∀ {j j' s env e}, Linear.eval code j s env e ≠ .timeout → j ≤ j' → Linear.eval code j' s env e = Linear.eval code j s env e := by
  intro j
  induction j with
  | zero => intro j' s env e h; exact absurd rfl h
  | succ j ih =>
    intro j' s env e h hj
    obtain ⟨j', rfl⟩ : ∃ k, j' = k + 1 := ⟨j' - 1, by omega⟩
    have hj : j ≤ j' := by omega
    have step : ∀ {r r' : Linear.Res} {f f' : Linear.St → Linear.Val → Linear.Res}, r.andThen f ≠ .timeout → (r ≠ .timeout → r' = r) →
        (∀ s v, f s v ≠ .timeout → f' s v = f s v) → r'.andThen f' = r.andThen f := by
      intro r r' f f' h h1 h2
      cases r with
      | timeout => exact absurd rfl h
      | fault => rw [h1 (by simp)]; rfl
      | ok s v => rw [h1 (by simp)]; exact h2 s v h
    cases e with
    | var | lit | top | lam => rfl
    | add a b =>
      simp only [Linear.eval] at h ⊢
      exact step h (fun h => ih h hj) fun s v h => step h (fun h => ih h hj) fun _ _ _ => rfl
    | con l t a b =>
      simp only [Linear.eval] at h ⊢
      exact step h (fun h => ih h hj) fun s v h => step h (fun h => ih h hj) fun _ _ _ => rfl
    | lett e b =>
      simp only [Linear.eval] at h ⊢
      exact step h (fun h => ih h hj) fun s v h => ih h hj
    | app f x =>
      simp only [Linear.eval] at h ⊢
      refine step h (fun h => ih h hj) fun s vf h => step h (fun h => ih h hj) fun s vx h => ?_
      cases vf with
      | int => rfl
      | top g => exact ih h hj
      | loc l =>
        simp only at h ⊢
        split
        · rfl
        · rename_i hf; simp only [hf, ite_false] at h
          split
          · rename_i ho; simp only [ho] at h; exact ih h hj
          · rfl
    | opened e t f =>
      simp only [Linear.eval] at h ⊢
      refine step h (fun h => ih h hj) fun s v h => ?_
      cases v with
      | int | top => rfl
      | loc l =>
        simp only [Linear.look] at h ⊢
        split
        · rfl
        · rename_i hf; simp only [hf, ite_false] at h
          split
          · rename_i ho; simp only [ho] at h; exact ih h hj
          · rfl
    | viewed e t f =>
      simp only [Linear.eval] at h ⊢
      refine step h (fun h => ih h hj) fun s v h => ?_
      cases v with
      | int | top => rfl
      | loc l =>
        simp only [Linear.look] at h ⊢
        split
        · rfl
        · rename_i hf; simp only [hf, ite_false] at h
          split
          · rename_i ho; simp only [ho] at h; exact ih h hj
          · rfl

/-- What something comes to, when it's run for long enough. -/
def Runs (l : Nat → Linear.Res) (r : Linear.Res) : Prop := ∃ j, ∀ j', j ≤ j' → l j' = r

/-- What both of them make of a result. -/
def Same (a : Arena.Res) (l : Nat → Linear.Res) : Res → Prop
  | .timeout => True
  | .fault => (∃ k, a = .fault k) ∨ Runs l .fault
  | .ok s v => (∃ k, a = .ok s.arenas v k) ∧ Runs l (.ok s.linear (value v))

theorem Same.andThen {a l r} {f : St → Val → Res} {fa : Arena.St → Val → Arena.Res} {fl : Nat → Linear.St → Linear.Val → Linear.Res} (h : Same a l r)
    (h' : ∀ s v, Same (fa s.arenas v) (fun j => fl j s.linear (value v)) (f s v)) : Same (a.andThen fa) (fun j => (l j).andThen (fl j)) (r.andThen f) := by
  cases r with
  | timeout => trivial
  | fault =>
    rcases h with ⟨k, rfl⟩ | ⟨j, h⟩
    · exact .inl ⟨k, rfl⟩
    · exact .inr ⟨j, fun j' hj => by show (l j').andThen _ = _; rw [h j' hj]; rfl⟩
  | ok s v =>
    obtain ⟨⟨k, rfl⟩, j, h⟩ := h
    have := h' s v
    have late : ∀ {x}, Runs (fun j => fl j s.linear (value v)) x → Runs (fun j => (l j).andThen (fl j)) x := fun ⟨i, hi⟩ =>
      ⟨max i j, fun j' hj => by show (l j').andThen _ = _; rw [h j' (by omega)]; exact hi j' (by omega)⟩
    simp only [Res.andThen, Arena.Res.andThen]
    cases hf : f s v with
    | timeout => trivial
    | fault =>
      rw [hf] at this
      rcases this with ⟨k', h1⟩ | h1
      · exact .inl ⟨k + k', by rw [h1]⟩
      · exact .inr (late h1)
    | ok s' v' =>
      rw [hf] at this
      obtain ⟨⟨k', h1⟩, h2⟩ := this
      exact ⟨⟨k + k', by rw [h1]⟩, late h2⟩

/-- It can be run for one step more. -/
theorem Same.later {a l r} (h : Same a (fun j => l (j + 1)) r) : Same a l r := by
  have late : ∀ {x}, Runs (fun j => l (j + 1)) x → Runs l x := fun ⟨i, hi⟩ => ⟨i + 1, fun j hj => by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact hi k (by omega)⟩
  cases r with
  | timeout => trivial
  | fault => exact h.imp id late
  | ok => exact ⟨h.1, late h.2⟩

theorem Same.tick {a l r} (h : Same a l r) : Same a.tick l r := by
  cases r with
  | timeout => trivial
  | fault => exact h.imp (fun ⟨k, h⟩ => ⟨k + 1, by rw [h]; rfl⟩) id
  | ok => exact ⟨h.1.imp' (· + 1) (fun k h => by rw [h]; rfl), h.2⟩

theorem Same.now {s : St} {v : Val} {k} : Same (.ok s.arenas v k) (fun _ => .ok s.linear (value v)) (.ok s v) := ⟨⟨k, rfl⟩, 0, fun _ _ => rfl⟩

/-- Something wrong with an arena, or that isn't of its type. -/
theorem Same.wrong {l k} : Same (.fault k) l .fault := .inl ⟨k, rfl⟩

/-- The same variables, where Linear.lean has them. -/
structure Vars (ρ : List Nat) (env : List Val) (env' : List Linear.Val) : Prop where
  len : ρ.length = env.length
  same : ∀ (i : Nat) v, env[i]? = some v → env'[ρ.getD i env'.length]? = some (value v)

theorem getD_in {xs : List Nat} {i a b : Nat} (h : i < xs.length) : xs.getD i a = xs.getD i b := by simp [List.getD, h]

theorem Vars.cons {ρ env env' v} (h : Vars ρ env env') : Vars (env'.length :: ρ) (v :: env) (env' ++ [value v]) := by
  refine ⟨by simp [h.len], fun i w hi => ?_⟩
  cases i with
  | zero => simp at hi; subst hi; simp
  | succ i =>
    simp only [List.getElem?_cons_succ] at hi
    have hlt : i < ρ.length := by rw [h.len]; exact Linear.getElem?_lt hi
    have := h.same i w hi
    rw [List.getD_cons_succ, getD_in (b := env'.length) hlt, List.getElem?_append_left (Linear.getElem?_lt this)]; exact this

theorem Vars.two {ρ env env' v w} (h : Vars ρ env env') : Vars (env'.length :: (env'.length + 1) :: ρ) (v :: w :: env) (env' ++ [value v, value w]) := by
  refine ⟨by simp [h.len], fun i u hi => ?_⟩
  match i with
  | 0 => simp at hi; subst hi; simp
  | 1 => simp at hi; subst hi; simp
  | i + 2 =>
    simp only [List.getElem?_cons_succ] at hi
    have hlt : i < ρ.length := by rw [h.len]; exact Linear.getElem?_lt hi
    have := h.same i u hi
    rw [List.getD_cons_succ, List.getD_cons_succ, getD_in (b := env'.length) hlt, List.getElem?_append_left (Linear.getElem?_lt this)]; exact this

theorem Vars.inside {env : List Val} {a f : Val} : Vars (inFun env.length) (a :: f :: env) (value f :: env.map value ++ [value a]) := by
  refine ⟨by simp [inFun], fun i u hi => ?_⟩
  match i with
  | 0 => simp at hi; subst hi; simp [inFun]
  | 1 => simp at hi; subst hi; simp [inFun]
  | i + 2 =>
    simp only [List.getElem?_cons_succ] at hi
    have hlt := Linear.getElem?_lt hi
    have : (inFun env.length).getD (i + 2) (value f :: env.map value ++ [value a]).length = i + 1 := by
      simp [inFun, List.getD, hlt, Nat.add_comm]
    rw [this]
    simp only [List.cons_append, List.getElem?_cons_succ]
    rw [List.getElem?_append_left (by simpa using hlt)]; simp [hi]

theorem alloc_same {s : St} {α : Nat} {o : Obj} : Same (Arena.alloc s.arenas α o.arenas) (fun _ => Linear.alloc s.linear o.linear) (alloc s α o) := by
  have : s.arenas.alive α ↔ s.alive α := Iff.rfl
  simp only [alloc, Arena.alloc, this]
  split
  · refine ⟨⟨0, by simp [St.arenas]⟩, 0, fun _ _ => by simp [Linear.alloc, St.linear, value]⟩
  · exact .wrong

/-- What `Linear.eval` does with a function and its argument. -/
def lcall (code : Nat → Linear.Tm) (j : Nat) (s : Linear.St) (vf vx : Linear.Val) : Linear.Res := match vf with
  | .top f => Linear.eval code j s [vf, vx] (code f)
  | .loc l => if l ∈ s.freed then .fault else match s.objs[l]? with
    | some (.clo env' b) => Linear.eval code j s (vf :: env' ++ [vx]) b
    | _ => .fault
  | _ => .fault

theorem St.arenas_at (s : St) (l : Nat) : s.arenas.objs[l]? = (s.objs[l]?).map fun (α, o) => (α, o.arenas) := by simp [St.arenas]
theorem St.linear_at (s : St) (l : Nat) : s.linear.objs[l]? = (s.objs[l]?).map fun (_, o) => o.linear := by simp [St.linear]

theorem same {code} : ∀ j {s cur as env ρ env'} {e : Tm}, Vars ρ env env' →
    Same (Arena.eval j s.arenas cur as env e.arenas) (fun i => Linear.eval code i s.linear env' (e.linear ρ env'.length)) (eval j s cur as env e) := by
  intro j
  induction j with
  | zero => intro s cur as env ρ env' e _; simp only [eval, Same]
  | succ j ih =>
    have called : ∀ {s α f a}, Same (Arena.eval.call j s.arenas α f a) (fun i => lcall code i s.linear (value f) (value a)) (eval.call j s α f a) := by
      intro s α f a
      cases f with
      | int => simp only [Arena.eval.call, eval.call]; exact .wrong
      | loc l =>
        simp only [value, Arena.eval.call, eval.call, lcall, St.arenas_at, St.linear_at]
        cases ho : s.objs[l]? with
        | none => exact .wrong
        | some o =>
          obtain ⟨β, o⟩ := o
          cases o with
          | con => exact .wrong
          | clo as env b =>
            by_cases ha : s.alive β
            · by_cases hf : l ∈ s.freed
              · simp only [ha, hf, not_true_eq_false, and_false, ite_false]
                exact .inr ⟨0, fun _ _ => ite_eq_left (show l ∈ s.linear.freed from hf)⟩
              · simp only [Option.map_some, Obj.arenas, Obj.linear, ha, hf, not_false_eq_true, and_true, ite_true]
                rw [ite_eq_left (show s.arenas.alive β from ha)]
                have hf' : ¬ l ∈ s.linear.freed := hf
                simp only [hf', ite_false]
                have := (ih (s := s) (cur := α) (as := as) (e := b) (Vars.inside (env := env) (a := a) (f := .loc l))).tick
                have len : (value (.loc l) :: env.map value ++ [value a]).length = env.length + 2 := by simp
                rw [len] at this
                exact this
            · simp only [Option.map_some, Obj.arenas, ha, false_and, ite_false]
              rw [ite_eq_right (show ¬ s.arenas.alive β from ha)]; exact .wrong
    intro s cur as env ρ env' e hv
    cases e with
    | var i =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      cases h : env[i]? with
      | none => exact .wrong
      | some v => simp only [hv.same i v h]; exact .now
    | lit z =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      exact Same.now (v := .int z)
    | add a b =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      refine (ih hv).andThen fun s v => (ih hv).andThen fun s w => ?_
      cases v with
      | loc => exact .wrong
      | int => cases w with
        | loc => exact .wrong
        | int => exact .now (k := 0)
    | lam caps acaps b =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      have := alloc_same (s := s) (α := cur) (o := .clo (acaps.map (as.getD · 0)) (caps.map (env.getD · (.int 0))) b)
      have hcaps : (caps.map (env.getD · (.int 0))).map value = (caps.map (ρ.getD · env'.length)).map (env'.getD · (.int 0)) := by
        simp only [List.map_map]
        refine List.map_congr_left fun i _ => ?_
        simp only [Function.comp, List.getD]
        cases h : env[i]? with
        | some v => have := hv.same i v h; simp only [List.getD] at this; simp [this]
        | none =>
          have : ρ[i]? = none := by rw [List.getElem?_eq_none_iff] at h ⊢; rw [hv.len]; exact h
          simp [this, value]
      simp only [Obj.arenas, Obj.linear, hcaps, List.length_map] at this
      exact this
    | app f a =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      exact (ih hv).andThen fun s vf => (ih hv).andThen fun s va => called
    | appAt k f a =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      cases h : as[k]? with
      | none => exact .wrong
      | some α => exact (ih hv).andThen fun s vf => (ih hv).andThen fun s va => called
    | con l t a b =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      exact (ih hv).andThen fun s v => (ih hv).andThen fun s w => alloc_same (o := .con l t v w)
    | lett e b =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      refine (ih hv).andThen fun s v => ?_
      have := ih (s := s) (cur := cur) (as := as) (e := b) (hv.cons (v := v))
      simpa using this
    | arena b =>
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear]
      have := (ih (s := { s with next := s.next + 1 }) (cur := cur) (as := as ++ [s.next]) (e := b) hv).andThen (f := fun s' v => .ok { s' with dead := s.next :: s'.dead } v)
        (fa := fun s' v => .ok (Arena.free s' s.next) v 0) (fl := fun _ s v => .ok s v) (fun s v => ⟨⟨0, rfl⟩, 0, fun _ _ => rfl⟩)
      have same : ∀ r : Linear.Res, r.andThen (fun s v => .ok s v) = r := fun r => by cases r <;> rfl
      simp only [same] at this
      exact this
    | arenaTail e f a =>
      apply Same.later
      simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
      refine (ih (s := { s with next := s.next + 1 }) hv).andThen fun s₁ v => ?_
      apply Same.later
      simp only [Linear.eval]
      have hv' := hv.cons (v := v)
      have len : (env' ++ [value v]).length = env'.length + 1 := by simp
      have hf := fun (s : St) as e => ih (s := s) (cur := cur) (as := as) (e := e) hv'
      simp only [len] at hf
      exact (hf _ _ _).andThen fun s₂ vf => (hf _ _ _).andThen fun s₃ va => called (s := { s₃ with dead := s.next :: s₃.dead })
    | top b =>
      simp only [Arena.eval, eval, Tm.arenas]
      have := ih (s := s) (cur := cur) (as := []) (ρ := []) (env := []) (env' := []) (e := .lam [] [] b) ⟨rfl, fun i v h => by simp at h⟩
      have alone : (fun i => Linear.eval code i s.linear env' (Tm.linear ρ env'.length (.top b))) = fun i => Linear.eval code i s.linear [] (Tm.linear [] 0 (.lam [] [] b)) := by
        funext i; cases i <;> rfl
      rw [alone]; exact this
    | case o e t f =>
      apply Same.later
      have parts : ∀ (s : St) v, Same (match v with
          | .int _ => .fault 0
          | .loc l => match s.arenas.objs[l]? with
            | some (α, .con tag x y) => if s.arenas.alive α then (Arena.eval j s.arenas cur as (x :: y :: env) (if tag then t.arenas else f.arenas)).tick else .fault 0
            | _ => .fault 0)
          (fun i => Linear.look s.linear (value v) fun l tag x y => Linear.eval code i { s.linear with freed := if o then l :: s.linear.freed else s.linear.freed } (env' ++ [x, y])
            (if tag then t.linear (env'.length :: (env'.length + 1) :: ρ) (env'.length + 2) else f.linear (env'.length :: (env'.length + 1) :: ρ) (env'.length + 2)))
          (match v with
          | .int _ => .fault
          | .loc l => match s.objs[l]? with
            | some (α, .con _ tag x y) =>
                if s.alive α ∧ l ∉ s.freed then eval j { s with freed := if o then l :: s.freed else s.freed } cur as (x :: y :: env) (if tag then t else f) else .fault
            | _ => .fault) := by
        intro s v
        cases v with
        | int => exact .wrong
        | loc l =>
          simp only [value, Linear.look, St.arenas_at, St.linear_at]
          cases ho : s.objs[l]? with
          | none => exact .wrong
          | some p =>
            obtain ⟨β, p⟩ := p
            cases p with
            | clo => exact .wrong
            | con lin tag x y =>
              by_cases ha : s.alive β
              · by_cases hf : l ∈ s.freed
                · simp only [ha, hf, not_true_eq_false, and_false, ite_false]
                  exact .inr ⟨0, fun _ _ => ite_eq_left (show l ∈ s.linear.freed from hf)⟩
                · simp only [Option.map_some, Obj.arenas, Obj.linear, ha, hf, not_false_eq_true, and_true, ite_true]
                  rw [ite_eq_left (show s.arenas.alive β from ha)]
                  have hf' : ¬ l ∈ s.linear.freed := hf
                  simp only [hf', ite_false]
                  have len : (env' ++ [value x, value y]).length = env'.length + 2 := by simp
                  have := fun e => (ih (s := { s with freed := if o then l :: s.freed else s.freed }) (cur := cur) (as := as) (e := e) (hv.two (v := x) (w := y))).tick
                  simp only [len] at this
                  cases tag with
                  | true => exact this t
                  | false => exact this f
              · simp only [Option.map_some, Obj.arenas, ha, false_and, ite_false]
                rw [ite_eq_right (show ¬ s.arenas.alive β from ha)]; exact .wrong
      cases o with
      | true =>
        simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
        exact (ih hv).andThen parts
      | false =>
        simp only [Arena.eval, eval, Tm.arenas, Tm.linear, Linear.eval]
        exact (ih hv).andThen parts

/-- One arena, and nothing in it. -/
def start : St := ⟨[], 1, [], []⟩

/-- A program that passes both never uses anything that's in a freed arena, or that's
    been opened, however long it runs. -/
theorem safety {A : Arena.Sig} {R : Arena.Rules} {L : Linear.Sig} {code} {e : Tm} {τ H r G} (hR : Arena.Fits R A) (ha : Arena.Checks A R [] 0 e.arenas τ H)
    (hL : L.Ok) (hP : Linear.Program L code) (hl : Linear.Checks L [] [] (e.linear [] 0) r G) : ∀ j, eval j start 0 [] [] e ≠ .fault := by
  intro j hf
  have := same (code := code) j (s := start) (cur := 0) (as := []) (env := []) (env' := []) (ρ := []) (e := e) ⟨rfl, fun i v h => by simp at h⟩
  rw [hf] at this
  rcases this with ⟨k, h⟩ | ⟨i, h⟩
  · exact Arena.safety hR ha j k h
  · exact Linear.safety hL hP hl i (h i (Nat.le_refl _))

/-! ## That it says something -/

def node : Tm := .con true true (.lit 1) (.lit 2)

/-- Opened twice, and looked at once its arena's been freed: each goes wrong, -/
def twice : Tm := .lett node (.lett (.case true (.var 0) (.lit 0) (.lit 0)) (.case true (.var 1) (.lit 0) (.lit 0)))
def late : Tm := .case false (.arena (.appAt 0 (.lam [] [] node) (.lit 0))) (.var 0) (.var 0)
theorem twice_faults : eval 9 start 0 [] [] twice = .fault := by simp [twice, node, eval, alloc, start, St.alive, Res.andThen]
theorem late_faults : eval 9 start 0 [] [] late = .fault := by simp [late, node, eval, eval.call, alloc, start, St.alive, Res.andThen]

/-- and this doesn't, and passes both: it's made in an arena, and opened there. -/
def opens : Tm := .arena (.case true node (.var 0) (.var 0))

def nodes : Linear.Sig where
  fields _ _ := (.int, .int)
  linear _ := true
  linVar _ := false
  flat _ := true
  top _ := .fn false false false .int .int

theorem opens_checks : (∃ H, Arena.Checks Arena.plain Arena.plain.rules [] 0 opens.arenas .int H) ∧ ∃ r G, Linear.Checks nodes [] [] (opens.linear [] 0) r G := by
  constructor
  · have none : Arena.Closed Arena.plain (fun _ => False) := ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ h => h.elim⟩
    have looked : Arena.Checks Arena.plain Arena.plain.rules [] 1 (.case (.con true (.lit 1) (.lit 2)) (.var 0) (.var 0)) .int _ :=
      .case (d := 0) (.con (d := 0) (t := true) .lit .lit) (.var rfl) (.var rfl)
    exact ⟨_, .arena (.only looked none (.inl rfl)) (fun _ _ h => h.1)⟩
  · refine ⟨⟨.int, false, [], []⟩, [], .opened (d := 0) (r := ⟨.data 0, true, [], []⟩) (r₂ := fun _ => ⟨.int, false, [], []⟩) (G₁ := []) (G₂ := fun _ => [])
      (.con (S := nodes) (d := 0) (D := []) .lit .lit rfl rfl rfl rfl (by simp) (by simp)) rfl rfl rfl (fun b => ?_) (fun b => ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩) (by simp) (by simp)⟩
    cases b <;> exact .var rfl rfl (by simp [Linear.Usable])

end Both

#print axioms Both.safety
#print axioms Both.opens_checks

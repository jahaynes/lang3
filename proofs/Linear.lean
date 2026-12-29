/-
  Memory safety of linear values, as TypeSystem.Linear checks it.

  `open` matches on something linear and frees its node there and then, so what has to
  be shown is that nothing else can still get to it. That could be another variable, or
  a function that views something it captured, wherever that function has got to: in
  data, or given back by another function. Functions are lambdas and top levels, which
  can be recursive.
-/
namespace Linear

/-- A function's type says if it uses its argument up (`own`), and what its result could
    still need: the argument itself (`keep`), or only what's in it (`inner`). That's
    what TypeSystem.Reach's keptBy finds: a view List a -> a gives what's in it. -/
inductive Ty
  | int | var (a : Nat) | data (d : Nat) | fn (own keep inner : Bool) (a b : Ty)
  deriving DecidableEq

/-- Variables are numbered from the outside in, so that a number means the same
    variable throughout its scope. -/
inductive Tm
  | var (i : Nat) | lit (z : Int) | add (a b : Tm) | top (f : Nat)
  /-- Its variables are: 0, which is itself, what it captures, its argument. -/
  | lam (caps : List Nat) (body : Tm)
  | app (f x : Tm)
  | con (lin tag : Bool) (a b : Tm)
  | lett (e b : Tm)
  | opened (e ifT ifF : Tm)
  | viewed (e ifT ifF : Tm)

inductive Val
  | int (z : Int) | loc (l : Nat) | top (f : Nat)

inductive Obj
  | con (lin tag : Bool) (x y : Val)
  | clo (env : List Val) (body : Tm)

structure St where
  objs : List Obj
  freed : List Nat

inductive Res
  | timeout | fault | ok (s : St) (v : Val)

def Res.andThen (r : Res) (f : St → Val → Res) : Res :=
  match r with
  | .timeout => .timeout
  | .fault => .fault
  | .ok s v => f s v

/-- Any use of what's been freed is a fault, and so is freeing it again. -/
def look (s : St) (v : Val) (f : Nat → Bool → Val → Val → Res) : Res := match v with
  | .loc l => if l ∈ s.freed then .fault else match s.objs[l]? with
    | some (.con _ t x y) => f l t x y
    | _ => .fault
  | _ => .fault

def alloc (s : St) (o : Obj) : Res := .ok { s with objs := s.objs ++ [o] } (.loc s.objs.length)

def eval (code : Nat → Tm) : Nat → St → List Val → Tm → Res
  | 0, _, _, _ => .timeout
  | j + 1, s, env, e => match e with
    | .var i => match env[i]? with
      | some v => .ok s v
      | none => .fault
    | .lit z => .ok s (.int z)
    | .add a b => (eval code j s env a).andThen fun s x => (eval code j s env b).andThen fun s y => match x, y with
        | .int m, .int n => .ok s (.int (m + n))
        | _, _ => .fault
    | .top f => .ok s (.top f)
    | .lam caps b => alloc s (.clo (caps.map (env.getD · (.int 0))) b)
    | .app f x => (eval code j s env f).andThen fun s vf => (eval code j s env x).andThen fun s vx => match vf with
        | .top f => eval code j s [vf, vx] (code f)
        | .loc l => if l ∈ s.freed then .fault else match s.objs[l]? with
          | some (.clo env' b) => eval code j s (vf :: env' ++ [vx]) b
          | _ => .fault
        | _ => .fault
    | .con lin t a b => (eval code j s env a).andThen fun s x => (eval code j s env b).andThen fun s y =>
        alloc s (.con lin t x y)
    | .lett e b => (eval code j s env e).andThen fun s v => eval code j s (env ++ [v]) b
    | .opened e t f => (eval code j s env e).andThen fun s v => look s v fun l tag x y =>
        eval code j { s with freed := l :: s.freed } (env ++ [x, y]) (if tag then t else f)
    | .viewed e t f => (eval code j s env e).andThen fun s v => look s v fun _ tag x y =>
        eval code j s (env ++ [x, y]) (if tag then t else f)

/-! ## The checker's judgement -/

/-- `Local`, and what's known of a result. If it's linear, `own` is whether it's to be
    used up. `deps` is `reaches`, with what it's part of or is itself: what mustn't be
    used up while it's needed. `inner` is `within`: the same of what's in it. -/
structure Entry where
  ty : Ty
  own : Bool
  deps : List Nat
  inner : List Nat

structure Sig where
  fields : Nat → Bool → Ty × Ty
  /-- Which types are linear: at least those that have something linear in a field. -/
  linear : Nat → Bool
  /-- Which type variables could stand for something linear. -/
  linVar : Nat → Bool
  /-- Which types can't have a function in them. A type variable's isn't one. -/
  flat : Nat → Bool
  top : Nat → Ty

def Sig.isLin (S : Sig) : Ty → Bool
  | .data d => S.linear d
  | .var a => S.linVar a
  | _ => false

def Sig.isFlat (S : Sig) : Ty → Bool
  | .int => true
  | .data d => S.flat d
  | .var _ => false
  | .fn .. => false

structure Sig.Ok (S : Sig) : Prop where
  holds : ∀ d t, S.linear d = false → S.isLin (S.fields d t).1 = false ∧ S.isLin (S.fields d t).2 = false
  flat : ∀ d t, S.flat d = true → S.isFlat (S.fields d t).1 = true ∧ S.isFlat (S.fields d t).2 = true

/-- Neither it, nor what it depends on, has been used up. -/
def Usable (G : List Nat) (i : Nat) (e : Entry) : Prop := i ∉ G ∧ ∀ d ∈ e.deps, d ∉ G

/-- What's given to be kept, or given back: if it's linear, it's its holder's. -/
def Sig.Whole (S : Sig) (r : Entry) : Prop := r.own = S.isLin r.ty

/-- What's known of a result outside of a scope that had these variables as well. It
    can't need any of them that was owned. -/
structure Leaves (Γ Δ : List Entry) (r r' : Entry) (G G' : List Nat) : Prop where
  ty : r'.ty = r.ty
  own : r'.own = r.own
  deps : ∀ x ∈ r.deps, x < Γ.length → x ∈ r'.deps
  inner : ∀ x ∈ r.inner, x < Γ.length → x ∈ r'.inner
  within : ∀ x ∈ r'.inner, x ∈ r'.deps
  owned : ∀ (k : Nat) δ, Δ[k]? = some δ → δ.own = true → Γ.length + k ∉ r.deps ∧ Γ.length + k ∉ r.inner
  gone : ∀ i ∈ G, i < Γ.length → i ∈ G'

/-- A part of something that's viewed. -/
def Sig.part (S : Sig) (r : Entry) (τ : Ty) : Entry := ⟨τ, false, if S.isLin τ then r.deps else r.inner, r.inner⟩

/-- A function itself, and what it captures, seen from inside it: it can only view that. -/
def captured (σ : Ty) (τs : List Ty) : List Entry := ⟨σ, false, [], []⟩ :: τs.map (⟨·, false, [], []⟩)

/-- Its argument, where n is the argument's own number. -/
def param (S : Sig) (n : Nat) (own : Bool) (a : Ty) : Entry := ⟨a, own, if !own && S.isLin a then [n, 0] else [0], [0]⟩

/-- What a function's result needs of its argument is no more than its type says. -/
def Keeps (S : Sig) (n : Nat) (own keep inner : Bool) (b : Ty) (r : Entry) : Prop :=
  r.ty = b ∧ S.Whole r ∧ (n ∈ r.deps ∨ n ∈ r.inner → own = false ∧ keep = true) ∧ (0 ∈ r.deps ∨ 0 ∈ r.inner → inner = true)

/-- `Checks S Γ G e r G'`: with G used up before, G' has been after, and it gives an r. -/
inductive Checks (S : Sig) : List Entry → List Nat → Tm → Entry → List Nat → Prop
  | lit {Γ G z} : Checks S Γ G (.lit z) ⟨.int, false, [], []⟩ G
  | add {Γ G G₁ G₂ a b ra rb} : Checks S Γ G a ra G₁ → Checks S Γ G₁ b rb G₂ → ra.ty = .int → rb.ty = .int → Checks S Γ G (.add a b) ⟨.int, false, [], []⟩ G₂
  | top {Γ G f} : Checks S Γ G (.top f) ⟨S.top f, false, [], []⟩ G
  /-- What's ordinary, or someone else's. -/
  | var {Γ G i e} : Γ[i]? = some e → e.own = false → Usable G i e → Checks S Γ G (.var i) e G
  /-- Looking at something, -/
  | look {Γ G i e} : Γ[i]? = some e → e.own = true → Usable G i e → Checks S Γ G (.var i) ⟨e.ty, false, i :: e.deps, e.inner⟩ G
  /-- and using it up. -/
  | take {Γ G i e} : Γ[i]? = some e → e.own = true → Usable G i e → i ∉ e.inner → Checks S Γ G (.var i) ⟨e.ty, true, e.inner, e.inner⟩ (i :: G)
  /-- `D` is all that it captures, and what that needs. -/
  | lam {Γ G D caps body own keep inner a b r G'} {τs : List Ty} : τs.length = caps.length →
      (∀ (k i : Nat) τ, caps[k]? = some i → τs[k]? = some τ → ∃ e, Γ[i]? = some e ∧ e.ty = τ ∧ Usable G i e ∧
        (e.own = true → i ∈ D) ∧ (∀ d ∈ e.deps, d ∈ D) ∧ (∀ d ∈ e.inner, d ∈ D)) →
      (∀ d ∈ D, d ∉ G ∧ d < Γ.length) → (own = true → S.isLin a = true) →
      Checks S (captured (.fn own keep inner a b) τs ++ [param S (caps.length + 1) own a]) [] body r G' → Keeps S (caps.length + 1) own keep inner b r →
      Checks S Γ G (.lam caps body) ⟨.fn own keep inner a b, false, D, D⟩ G
  /-- Its result could need what the function does, and what that says it could keep of
      its argument, unless there's nowhere in it for a function. -/
  | app {Γ G G₁ G₂ D f x own keep inner a b rf rx} : Checks S Γ G f rf G₁ → rf.ty = .fn own keep inner a b → 
      Checks S Γ G₁ x rx G₂ → rx.ty = a → rx.own = own →
      (∀ d ∈ rf.deps ++ rx.deps ++ rx.inner, d ∉ G₂) →
      (S.isFlat b = false → (∀ d ∈ rf.inner, d ∈ D) ∧ (keep = true → ∀ d ∈ rx.deps, d ∈ D) ∧ (inner = true → ∀ d ∈ rx.inner, d ∈ D)) →
      (∀ d ∈ D, d ∉ G₂ ∧ d < Γ.length) →
      Checks S Γ G (.app f x) ⟨b, S.isLin b, D, D⟩ G₂
  | con {Γ G G₁ G₂ D t a b d ra rb} : Checks S Γ G a ra G₁ → Checks S Γ G₁ b rb G₂ →
      ra.ty = (S.fields d t).1 → rb.ty = (S.fields d t).2 → S.Whole ra → S.Whole rb →
      (∀ x ∈ ra.inner ++ rb.inner, x ∈ D) → (∀ d ∈ D, d ∉ G₂ ∧ d < Γ.length) →
      Checks S Γ G (.con (S.linear d) t a b) ⟨.data d, S.linear d, D, D⟩ G₂
  | lett {Γ G G₁ G₂ G₃ e b r r₂ r₃} : Checks S Γ G e r G₁ → Checks S (Γ ++ [r]) G₁ b r₂ G₂ →
      Leaves Γ [r] r₂ r₃ G₂ G₃ → (∀ i ∈ G₁, i ∈ G₃) → (∀ d ∈ r₃.deps ++ r₃.inner, d ∉ G₃ ∧ d < Γ.length) → Checks S Γ G (.lett e b) r₃ G₃
  /-- Its parts are then owned, if they're linear, and it's gone. -/
  | opened {Γ G G₁ G₃ e d t f r r₃} {r₂ : Bool → Entry} {G₂ : Bool → List Nat} : Checks S Γ G e r G₁ → r.ty = .data d → S.linear d = true → r.own = true →
      (∀ b, Checks S (Γ ++ [⟨(S.fields d b).1, S.isLin (S.fields d b).1, r.inner, r.inner⟩, ⟨(S.fields d b).2, S.isLin (S.fields d b).2, r.inner, r.inner⟩]) G₁ (if b then t else f) (r₂ b) (G₂ b)) →
      (∀ b, Leaves Γ [⟨(S.fields d b).1, S.isLin (S.fields d b).1, r.inner, r.inner⟩, ⟨(S.fields d b).2, S.isLin (S.fields d b).2, r.inner, r.inner⟩] (r₂ b) r₃ (G₂ b) G₃) →
      (∀ i ∈ G₁, i ∈ G₃) → (∀ d ∈ r₃.deps ++ r₃.inner, d ∉ G₃ ∧ d < Γ.length) → Checks S Γ G (.opened e t f) r₃ G₃
  /-- Its parts can be looked at for as long as it's still there, and what's ordinary
      for longer. -/
  | viewed {Γ G G₁ G₃ e d t f r r₃} {r₂ : Bool → Entry} {G₂ : Bool → List Nat} : Checks S Γ G e r G₁ → r.ty = .data d → r.own = false →
      (∀ b, Checks S (Γ ++ [S.part r (S.fields d b).1, S.part r (S.fields d b).2]) G₁ (if b then t else f) (r₂ b) (G₂ b)) →
      (∀ b, Leaves Γ [S.part r (S.fields d b).1, S.part r (S.fields d b).2] (r₂ b) r₃ (G₂ b) G₃) →
      (∀ i ∈ G₁, i ∈ G₃) → (∀ d ∈ r₃.deps ++ r₃.inner, d ∉ G₃ ∧ d < Γ.length) → Checks S Γ G (.viewed e t f) r₃ G₃

/-- Every top level is what its type says. -/
def Program (S : Sig) (code : Nat → Tm) : Prop := ∀ f, ∃ own keep inner a b r G', S.top f = .fn own keep inner a b ∧
  (own = true → S.isLin a = true) ∧ Checks S (captured (S.top f) [] ++ [param S 1 own a]) [] (code f) r G' ∧ Keeps S 1 own keep inner b r

/-! ## What a value is -/

/-- `Is S s τ v O V`: a value of a type that's all there. If it's linear, O is its nodes,
    each of them got to one way. V is the nodes that functions in it could view. -/
inductive Is (S : Sig) (s : St) : Ty → Val → List Nat → List Nat → Prop
  | int {z} : Is S s .int (.int z) [] []
  | top {f} : Is S s (S.top f) (.top f) [] []
  | lin {d l t x y A B V W} : S.linear d = true → s.objs[l]? = some (.con true t x y) → l ∉ s.freed →
      Is S s (S.fields d t).1 x A V → Is S s (S.fields d t).2 y B W →
      l ∉ A → l ∉ B → (∀ k ∈ A, k ∉ B) → Is S s (.data d) (.loc l) (l :: (A ++ B)) (V ++ W)
  | ord {d l t x y V W} : S.linear d = false → s.objs[l]? = some (.con false t x y) →
      Is S s (S.fields d t).1 x [] V → Is S s (S.fields d t).2 y [] W → Is S s (.data d) (.loc l) [] (V ++ W)
  | clo {l env body own keep inner a b r G' V} {τs : List Ty} {O W : Nat → List Nat} : s.objs[l]? = some (.clo env body) →
      env.length = τs.length → (∀ (k : Nat) τ v, τs[k]? = some τ → env[k]? = some v → Is S s τ v (O k) (W k)) →
      (∀ (k : Nat), k < τs.length → (∀ n ∈ O k, n ∈ V) ∧ (∀ n ∈ W k, n ∈ V)) →
      (∀ n ∈ V, n < s.objs.length) → (own = true → S.isLin a = true) →
      Checks S (captured (.fn own keep inner a b) τs ++ [param S (τs.length + 1) own a]) [] body r G' → Keeps S (τs.length + 1) own keep inner b r →
      Is S s (.fn own keep inner a b) (.loc l) [] V

/-- Only nodes of linear types are ever freed. -/
def St.ok (s : St) : Prop := ∀ l ∈ s.freed, ∃ t x y, s.objs[l]? = some (.con true t x y)

theorem getElem?_lt {α} {xs : List α} {i : Nat} {x} (h : xs[i]? = some x) : i < xs.length := by
  rcases Nat.lt_or_ge i xs.length with h' | h'
  · exact h'
  · rw [List.getElem?_eq_none h'] at h; cases h

theorem Is.lt {S s τ v O V} (h : Is S s τ v O V) : (∀ l ∈ O, l < s.objs.length) ∧ (∀ l ∈ V, l < s.objs.length) := by
  induction h with
  | int | top => exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | lin _ hc _ _ _ _ _ _ iha ihb =>
    constructor
    · intro k hk
      simp only [List.mem_cons, List.mem_append] at hk
      rcases hk with rfl | hk | hk
      · exact getElem?_lt hc
      · exact iha.1 k hk
      · exact ihb.1 k hk
    · intro k hk; rcases List.mem_append.mp hk with hk | hk
      · exact iha.2 k hk
      · exact ihb.2 k hk
  | ord _ _ _ _ iha ihb =>
    refine ⟨fun _ h => (nomatch h), fun k hk => ?_⟩
    rcases List.mem_append.mp hk with hk | hk
    · exact iha.2 k hk
    · exact ihb.2 k hk
  | clo _ _ _ _ h => exact ⟨fun _ h => (nomatch h), h⟩

/-- What isn't linear has no nodes of its own, -/
theorem Is.ordinary {S : Sig} {s τ v O V} (h : Is S s τ v O V) (hτ : S.isLin τ = false) : O = [] := by
  cases h with
  | lin hl => simp [Sig.isLin, hl] at hτ
  | int | top | ord | clo => rfl

/-- and what can't have a function in it views nothing. -/
theorem Is.nothing {S : Sig} {s τ v O V} (hS : S.Ok) (hP : ∀ f, S.isFlat (S.top f) = false) (h : Is S s τ v O V) (hτ : S.isFlat τ = true) : V = [] := by
  induction h with
  | int => rfl
  | top => simp [hP] at hτ
  | @lin d l t _ _ _ _ _ _ _ _ _ _ _ _ _ _ iha ihb => rw [iha (hS.flat d t hτ).1, ihb (hS.flat d t hτ).2]; rfl
  | @ord d l t _ _ _ _ _ _ _ _ iha ihb => rw [iha (hS.flat d t hτ).1, ihb (hS.flat d t hτ).2]; rfl
  | clo => simp [Sig.isFlat] at hτ

theorem Is.number {S : Sig} {s v O V} (hP : ∀ f, S.isFlat (S.top f) = false) (h : Is S s .int v O V) : ∃ z, v = .int z := by
  generalize hτ : Ty.int = τ at h
  cases h with
  | int => exact ⟨_, rfl⟩
  | @top f => have := hP f; rw [← hτ] at this; simp [Sig.isFlat] at this
  | lin | ord | clo => cases hτ

/-- From s to s', only what's in X has been freed. -/
structure Step (X : Nat → Prop) (s s' : St) : Prop where
  objs : ∀ (l : Nat) c, s.objs[l]? = some c → s'.objs[l]? = some c
  len : s.objs.length ≤ s'.objs.length
  freed : ∀ l ∈ s'.freed, l ∈ s.freed ∨ X l
  ok : s.ok → s'.ok

theorem Step.refl {X} (s : St) : Step X s s := ⟨fun _ _ h => h, Nat.le_refl _, fun _ h => .inl h, id⟩

theorem Step.trans {X Y Z : Nat → Prop} {a b c} (h : Step X a b) (h' : Step Y b c) (hX : ∀ l, X l → Z l) (hY : ∀ l, Y l → Z l) : Step Z a c := by
  refine ⟨fun l x y => h'.objs l x (h.objs l x y), Nat.le_trans h.len h'.len, fun l hl => ?_, h'.ok ∘ h.ok⟩
  rcases h'.freed l hl with x | x
  · rcases h.freed l x with y | y
    · exact .inl y
    · exact .inr (hX l y)
  · exact .inr (hY l x)

theorem Is.step {S X s s' τ v O V} (h : Is S s τ v O V) (hs : Step X s s') (hO : ∀ l ∈ O, ¬ X l) (hV : ∀ l ∈ V, ¬ X l) : Is S s' τ v O V := by
  induction h with
  | int => exact .int
  | top => exact .top
  | @lin d l t x y A B V W hl hc hf _ _ h1 h2 h3 iha ihb =>
    refine .lin hl (hs.objs _ _ hc) (fun h => ?_) (iha (fun k hk => hO k (by simp [hk])) (fun k hk => hV k (by simp [hk])))
      (ihb (fun k hk => hO k (by simp [hk])) (fun k hk => hV k (by simp [hk]))) h1 h2 h3
    rcases hs.freed _ h with h | h
    · exact hf h
    · exact hO l (by simp) h
  | ord hl hc _ _ iha ihb =>
    exact .ord hl (hs.objs _ _ hc) (iha (fun _ h => (nomatch h)) (fun k hk => hV k (by simp [hk])))
      (ihb (fun _ h => (nomatch h)) (fun k hk => hV k (by simp [hk])))
  | clo hc hlen _ hin hlt ha hb hk ih =>
    refine .clo (hs.objs _ _ hc) hlen (fun k τ v h h' => ih k τ v h h' ?_ ?_) hin (fun n hn => Nat.lt_of_lt_of_le (hlt n hn) hs.len) ha hb hk
    · exact fun l hl => hV l ((hin k (getElem?_lt h)).1 l hl)
    · exact fun l hl => hV l ((hin k (getElem?_lt h)).2 l hl)

/-! ## Soundness -/

/-- The nodes of each variable, and those that functions in it could view. -/
structure Where where
  os : Nat → List Nat
  vs : Nat → List Nat

/-- What may have been freed, or be in what's given: what's new, or was in something
    that's been used up since. -/
def Spent (Γ : List Entry) (w : Where) (G G' : List Nat) (s : St) (l : Nat) : Prop :=
  s.objs.length ≤ l ∨ ∃ (j : Nat) (e : Entry), Γ[j]? = some e ∧ e.own = true ∧ Usable G j e ∧ j ∈ G' ∧ l ∈ w.os j

/-- What something could need that says it depends on D. -/
def Needs (Γ : List Entry) (w : Where) (G D : List Nat) (s : St) (l : Nat) : Prop :=
  s.objs.length ≤ l ∨ ∃ (i : Nat) (e : Entry), Γ[i]? = some e ∧ Usable G i e ∧
    ((l ∈ w.os i ∧ (e.own = true → i ∈ D) ∧ ∀ d ∈ e.deps, d ∈ D) ∨ (l ∈ w.vs i ∧ ∀ d ∈ e.inner, d ∈ D))

/-- Each variable that can be used is all there, and what's owned is apart from
    everything that doesn't depend on it. -/
structure Inv (S : Sig) (Γ : List Entry) (G : List Nat) (w : Where) (s : St) (env : List Val) : Prop where
  within : ∀ (i : Nat) e, Γ[i]? = some e → ∀ d ∈ e.inner, d ∈ e.deps
  bound : ∀ (i : Nat) e, Γ[i]? = some e → ∀ d ∈ e.deps, d < Γ.length
  len : env.length = Γ.length
  ok : s.ok
  good : ∀ (i : Nat) e, Γ[i]? = some e → Usable G i e → ∃ v, env[i]? = some v ∧ Is S s e.ty v (w.os i) (w.vs i)
  apart : ∀ (i j : Nat) e e', Γ[i]? = some e → Γ[j]? = some e' → Usable G i e → Usable G j e' → e'.own = true → i ≠ j → j ∉ e.deps →
    ∀ l ∈ w.os i, l ∉ w.os j
  unseen : ∀ (i j : Nat) e e', Γ[i]? = some e → Γ[j]? = some e' → Usable G i e → Usable G j e' → e'.own = true → j ∉ e.inner →
    ∀ l ∈ w.vs i, l ∉ w.os j

theorem Usable.mono {G G' i e} (hG : ∀ i ∈ G, i ∈ G') (h : Usable G' i e) : Usable G i e :=
  ⟨fun x => h.1 (hG _ x), fun d hd x => h.2 d hd (hG _ x)⟩

/-- What doesn't depend on something owned needs none of it. -/
theorem Inv.clear {S Γ G w s env D l j e} (h : Inv S Γ G w s env) (hl : Needs Γ w G D s l) (hj : Γ[j]? = some e)
    (hu : Usable G j e) (hown : e.own = true) (hD : j ∉ D) : l ∉ w.os j := by
  intro hlj
  rcases hl with hn | ⟨i, e', hi, hu', ⟨hl, ho, hd⟩ | ⟨hl, hd⟩⟩
  · obtain ⟨v, _, hv⟩ := h.good j e hj hu
    exact absurd (hv.lt.1 l hlj) (Nat.not_lt.mpr hn)
  · refine h.apart i j e' e hi hj hu' hu hown (fun hij => ?_) (fun x => hD (hd j x)) l hl hlj
    subst hij; rw [hi] at hj; cases hj
    exact hD (ho hown)
  · exact h.unseen i j e' e hi hj hu' hu hown (fun x => hD (hd j x)) l hl hlj

/-- What depends only on what's still there needs nothing that's been spent. -/
theorem Inv.unspent {S Γ G G₁ G₂ w s s₁ env D l} (h : Inv S Γ G w s env) (hG : ∀ i ∈ G, i ∈ G₁)
    (hl : Needs Γ w G D s l) (hlt : l < s₁.objs.length) (hD : ∀ d ∈ D, d ∉ G₂) : ¬ Spent Γ w G₁ G₂ s₁ l := by
  rintro (hn | ⟨j, e', hj, hown, hju, hj₂, hlj⟩)
  · exact absurd hlt (Nat.not_lt.mpr hn)
  · exact h.clear hl hj (hju.mono hG) hown (fun x => hD j x hj₂) hlj

/-- A variable needs what it says it does. -/
theorem Needs.var {Γ w G s i e} (hi : Γ[i]? = some e) (hu : Usable G i e) :
    (∀ l ∈ w.os i, Needs Γ w G (i :: e.deps) s l) ∧ (e.own = false → ∀ l ∈ w.os i, Needs Γ w G e.deps s l) ∧ (∀ l ∈ w.vs i, Needs Γ w G e.inner s l) :=
  ⟨fun l hl => .inr ⟨i, e, hi, hu, .inl ⟨hl, fun _ => List.mem_cons_self, fun _ h => List.mem_cons_of_mem _ h⟩⟩,
   fun ho l hl => .inr ⟨i, e, hi, hu, .inl ⟨hl, (fun h => absurd h (by simp [ho])), fun _ h => h⟩⟩,
   fun l hl => .inr ⟨i, e, hi, hu, .inr ⟨hl, fun _ h => h⟩⟩⟩

theorem Needs.mono {Γ w G D D' s l} (h : Needs Γ w G D s l) (hD : ∀ d ∈ D, d ∈ D') : Needs Γ w G D' s l := by
  rcases h with h | ⟨i, e, hi, hu, ⟨a, b, c⟩ | ⟨a, b⟩⟩
  · exact .inl h
  · exact .inr ⟨i, e, hi, hu, .inl ⟨a, hD _ ∘ b, fun d h => hD d (c d h)⟩⟩
  · exact .inr ⟨i, e, hi, hu, .inr ⟨a, fun d h => hD d (b d h)⟩⟩

theorem Needs.before {Γ w G G₁ D s s₁ l} (h : Needs Γ w G₁ D s₁ l) (hG : ∀ i ∈ G, i ∈ G₁) (hl : s.objs.length ≤ s₁.objs.length) : Needs Γ w G D s l := by
  rcases h with h | ⟨i, e, hi, hu, h⟩
  · exact .inl (Nat.le_trans hl h)
  · exact .inr ⟨i, e, hi, hu.mono hG, h⟩

theorem Spent.more {Γ w G G₁ G₂ s l} (h : Spent Γ w G G₁ s l) (hG : ∀ i ∈ G₁, i ∈ G₂) : Spent Γ w G G₂ s l := by
  rcases h with h | ⟨j, e, a, b, c, d, f⟩
  · exact .inl h
  · exact .inr ⟨j, e, a, b, c, hG _ d, f⟩

theorem Spent.before {Γ w G G₁ G₂ s s₁ l} (h : Spent Γ w G₁ G₂ s₁ l) (hG : ∀ i ∈ G, i ∈ G₁) (hl : s.objs.length ≤ s₁.objs.length) : Spent Γ w G G₂ s l := by
  rcases h with h | ⟨j, e, a, b, c, d, f⟩
  · exact .inl (Nat.le_trans hl h)
  · exact .inr ⟨j, e, a, b, c.mono hG, d, f⟩

theorem Inv.freed {S Γ G G' w s s' env X} (h : Inv S Γ G w s env) (hG : ∀ i ∈ G, i ∈ G') (hs : Step X s s')
    (hX : ∀ (i : Nat) e, Γ[i]? = some e → Usable G' i e → (∀ l ∈ w.os i, ¬ X l) ∧ (∀ l ∈ w.vs i, ¬ X l)) : Inv S Γ G' w s' env := by
  refine ⟨h.within, h.bound, h.len, hs.ok h.ok, fun i e hi hu => ?_,
    fun i j e e' hi hj hu hj' => h.apart i j e e' hi hj (hu.mono hG) (hj'.mono hG),
    fun i j e e' hi hj hu hj' => h.unseen i j e e' hi hj (hu.mono hG) (hj'.mono hG)⟩
  obtain ⟨v, hv, ho⟩ := h.good i e hi (hu.mono hG)
  exact ⟨v, hv, ho.step hs (hX i e hi hu).1 (hX i e hi hu).2⟩

theorem Inv.free {S Γ G G' w s env i e} (h : Inv S Γ G w s env) (hG : ∀ i ∈ G, i ∈ G') (hi : Γ[i]? = some e) (hu : Usable G' i e) :
    (∀ l ∈ w.os i, ¬ Spent Γ w G G' s l) ∧ (∀ l ∈ w.vs i, ¬ Spent Γ w G G' s l) := by
  obtain ⟨v, _, hv⟩ := h.good i e hi (hu.mono hG)
  constructor <;> intro l hl
  · refine h.unspent (fun _ h => h) ((Needs.var hi (hu.mono hG)).1 l hl) (hv.lt.1 l hl) (fun d hd => ?_)
    rcases List.mem_cons.mp hd with rfl | hd
    · exact hu.1
    · exact hu.2 d hd
  · exact h.unspent (fun _ h => h) ((Needs.var hi (hu.mono hG)).2.2 l hl) (hv.lt.2 l hl) (fun d hd => hu.2 d (h.within i e hi d hd))

theorem Inv.step {S Γ G G' w s s' env} (h : Inv S Γ G w s env) (hG : ∀ i ∈ G, i ∈ G')
    (hs : Step (Spent Γ w G G' s) s s') : Inv S Γ G' w s' env := h.freed hG hs fun _ _ hi hu => h.free hG hi hu

/-- What evaluating something has to come to. -/
def Post (S : Sig) (Γ : List Entry) (w : Where) (G G' : List Nat) (s : St) (r : Entry) : Res → Prop
  | .timeout => True
  | .fault => False
  | .ok s' v => Step (Spent Γ w G G' s) s s' ∧ ∃ O V, Is S s' r.ty v O V ∧ (∀ l ∈ V, Needs Γ w G r.inner s l) ∧
      (r.own = false → ∀ l ∈ O, Needs Γ w G r.deps s l) ∧ (r.own = true → (∀ l ∈ O, Spent Γ w G G' s l) ∧ ∀ l ∈ O, l ∉ V)

def Where.more (w : Where) (n : Nat) (A V : List Nat) : Where := ⟨fun i => if i = n then A else w.os i, fun i => if i = n then V else w.vs i⟩

theorem more_new {w n A V} : (Where.more w n A V).os n = A ∧ (Where.more w n A V).vs n = V := by simp [Where.more]
theorem more_old {w n A V i} (h : i < n) : (Where.more w n A V).os i = w.os i ∧ (Where.more w n A V).vs i = w.vs i := by
  simp [Where.more, Nat.ne_of_lt h]

theorem getElem?_snoc {α} {Γ : List α} {a e : α} {i : Nat} (h : (Γ ++ [a])[i]? = some e) :
    (i < Γ.length ∧ Γ[i]? = some e) ∨ (i = Γ.length ∧ a = e) := by
  rcases Nat.lt_or_ge i Γ.length with h' | h'
  · rw [List.getElem?_append_left h'] at h; exact .inl ⟨h', h⟩
  · rw [List.getElem?_append_right h'] at h
    match hk : i - Γ.length with
    | 0 => rw [hk] at h; simp at h; exact .inr ⟨by omega, h⟩
    | k + 1 => rw [hk] at h; simp at h

/-- With one more variable. -/
theorem Inv.more {S Γ G w s env r x A V} (h : Inv S Γ G w s env) (hx : Is S s r.ty x A V)
    (hin : ∀ d ∈ r.inner, d ∈ r.deps) (hb : ∀ d ∈ r.deps, d < Γ.length)
    (hold : r.own = true → ∀ (i : Nat) e, Γ[i]? = some e → Usable G i e → (∀ l ∈ w.os i, l ∉ A) ∧ ∀ l ∈ w.vs i, l ∉ A)
    (hself : r.own = true → ∀ l ∈ V, l ∉ A)
    (hA : ∀ (j : Nat) e, Γ[j]? = some e → Usable G j e → e.own = true → j ∉ r.deps → ∀ l ∈ A, l ∉ w.os j)
    (hV : ∀ (j : Nat) e, Γ[j]? = some e → Usable G j e → e.own = true → j ∉ r.inner → ∀ l ∈ V, l ∉ w.os j) :
    Inv S (Γ ++ [r]) G (w.more Γ.length A V) s (env ++ [x]) := by
  refine ⟨fun i e hi => ?_, fun i e hi d hd => ?_, by simp [h.len], h.ok, fun i e hi hu => ?_, fun i j e e' hi hj hu hu' hown hij hd => ?_,
    fun i j e e' hi hj hu hu' hown hd => ?_⟩
  · rcases getElem?_snoc hi with ⟨_, hi⟩ | ⟨_, rfl⟩
    · exact h.within i e hi
    · exact hin
  · rw [List.length_append]
    rcases getElem?_snoc hi with ⟨_, hi⟩ | ⟨_, rfl⟩
    · exact Nat.lt_of_lt_of_le (h.bound i e hi d hd) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (hb d hd) (Nat.le_add_right _ _)
  · rcases getElem?_snoc hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
    · obtain ⟨v, hv, ho⟩ := h.good i e hi hu
      exact ⟨v, by rw [List.getElem?_append_left (by rw [h.len]; exact hlt)]; exact hv, by rw [(more_old hlt).1, (more_old hlt).2]; exact ho⟩
    · exact ⟨x, by simp [← h.len], by rw [more_new.1, more_new.2]; exact hx⟩
  · rcases getElem?_snoc hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩ <;> rcases getElem?_snoc hj with ⟨hlt', hj⟩ | ⟨rfl, rfl⟩
    · rw [(more_old hlt).1, (more_old hlt').1]; exact h.apart i j e e' hi hj hu hu' hown hij hd
    · rw [(more_old hlt).1, more_new.1]; exact (hold hown i e hi hu).1
    · rw [more_new.1, (more_old hlt').1]; exact hA j e' hj hu' hown hd
    · exact absurd rfl hij
  · rcases getElem?_snoc hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩ <;> rcases getElem?_snoc hj with ⟨hlt', hj⟩ | ⟨rfl, rfl⟩
    · rw [(more_old hlt).2, (more_old hlt').1]; exact h.unseen i j e e' hi hj hu hu' hown hd
    · rw [(more_old hlt).2, more_new.1]; exact (hold hown i e hi hu).2
    · rw [more_new.2, (more_old hlt').1]; exact hV j e' hj hu' hown hd
    · rw [more_new.2, more_new.1]; exact hself hown

/-- What's always so of a result. -/
structure Good (Γ : List Entry) (G G' : List Nat) (r : Entry) : Prop where
  grows : ∀ i ∈ G, i ∈ G'
  within : ∀ d ∈ r.inner, d ∈ r.deps
  bound : ∀ d ∈ r.deps, d < Γ.length
  live : ∀ d ∈ r.deps, d ∉ G'

theorem Checks.good {S Γ G e r G'} (h : Checks S Γ G e r G') (hin : ∀ (i : Nat) e, Γ[i]? = some e → ∀ d ∈ e.inner, d ∈ e.deps)
    (hb : ∀ (i : Nat) e, Γ[i]? = some e → ∀ d ∈ e.deps, d < Γ.length) : Good Γ G G' r := by
  induction h with
  | lit | top => exact ⟨fun _ h => h, fun _ h => h, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | add _ _ _ _ iha ihb => exact ⟨fun i h => (ihb hin hb).grows i ((iha hin hb).grows i h), fun _ h => h, fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  | var hi _ hu => exact ⟨fun _ h => h, hin _ _ hi, hb _ _ hi, hu.2⟩
  | look hi _ hu =>
    refine ⟨fun _ h => h, fun d h => List.mem_cons_of_mem _ (hin _ _ hi d h), fun d h => ?_, fun d h => ?_⟩
    · rcases List.mem_cons.mp h with rfl | h
      · exact getElem?_lt hi
      · exact hb _ _ hi d h
    · rcases List.mem_cons.mp h with rfl | h
      · exact hu.1
      · exact hu.2 d h
  | take hi _ hu hni =>
    refine ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => h, fun d h => hb _ _ hi d (hin _ _ hi d h), fun d h h' => ?_⟩
    rcases List.mem_cons.mp h' with rfl | h'
    · exact hni h
    · exact hu.2 d (hin _ _ hi d h) h'
  | lam _ _ hD _ _ _ _ => exact ⟨fun _ h => h, fun _ h => h, fun d h => (hD d h).2, fun d h => (hD d h).1⟩
  | app _ _ _ _ _ _ _ hD ihf ihx => exact ⟨fun i h => (ihx hin hb).grows i ((ihf hin hb).grows i h), fun _ h => h, fun d h => (hD d h).2, fun d h => (hD d h).1⟩
  | con _ _ _ _ _ _ _ hD iha ihb => exact ⟨fun i h => (ihb hin hb).grows i ((iha hin hb).grows i h), fun _ h => h, fun d h => (hD d h).2, fun d h => (hD d h).1⟩
  | lett _ _ hl hG hD ihe _ => exact ⟨fun i h => hG i ((ihe hin hb).grows i h), hl.within, fun d h => (hD d (by simp [h])).2, fun d h => (hD d (by simp [h])).1⟩
  | opened _ _ _ _ _ hl hG hD ihe _ => exact ⟨fun i h => hG i ((ihe hin hb).grows i h), (hl true).within, fun d h => (hD d (by simp [h])).2, fun d h => (hD d (by simp [h])).1⟩
  | viewed _ _ _ _ hl hG hD ihe _ => exact ⟨fun i h => hG i ((ihe hin hb).grows i h), (hl true).within, fun d h => (hD d (by simp [h])).2, fun d h => (hD d (by simp [h])).1⟩

/-- A scope's own variables, as what's outside it sees them. -/
structure Scope (Γ Δ : List Entry) (w w' : Where) (G G₁ : List Nat) (s : St) : Prop where
  old : ∀ i, i < Γ.length → w'.os i = w.os i ∧ w'.vs i = w.vs i
  new : ∀ (k : Nat) δ, Δ[k]? = some δ → (δ.own = true → ∀ l ∈ w'.os (Γ.length + k), Spent Γ w G G₁ s l) ∧
    (δ.own = false → ∀ l ∈ w'.os (Γ.length + k), Needs Γ w G δ.deps s l) ∧ (∀ l ∈ w'.vs (Γ.length + k), Needs Γ w G δ.inner s l) ∧
    (∀ d ∈ δ.deps, d < Γ.length) ∧ ∀ d ∈ δ.inner, d < Γ.length

theorem split {Γ Δ : List Entry} {i : Nat} {e} (h : (Γ ++ Δ)[i]? = some e) : (i < Γ.length ∧ Γ[i]? = some e) ∨ ∃ k, i = Γ.length + k ∧ Δ[k]? = some e := by
  rcases Nat.lt_or_ge i Γ.length with h' | h'
  · rw [List.getElem?_append_left h'] at h; exact .inl ⟨h', h⟩
  · rw [List.getElem?_append_right h'] at h; exact .inr ⟨_, (Nat.add_sub_cancel' h').symm, h⟩

theorem Needs.leave {Γ Δ w w' G G₁ s s₁ D D' l} (h : Needs (Γ ++ Δ) w' G₁ D s₁ l) (sc : Scope Γ Δ w w' G G₁ s) (hG : ∀ i ∈ G, i ∈ G₁)
    (hl : s.objs.length ≤ s₁.objs.length) (hb : ∀ (i : Nat) e, Γ[i]? = some e → (∀ d ∈ e.deps, d < Γ.length) ∧ ∀ d ∈ e.inner, d < Γ.length)
    (hD : ∀ x ∈ D, x < Γ.length → x ∈ D') (hown : ∀ (k : Nat) δ, Δ[k]? = some δ → δ.own = true → Γ.length + k ∉ D) : Needs Γ w G D' s l := by
  rcases h with h | ⟨i, e, hi, hu, h⟩
  · exact .inl (Nat.le_trans hl h)
  · rcases split hi with ⟨hlt, hi⟩ | ⟨k, rfl, hk⟩
    · rw [(sc.old i hlt).1, (sc.old i hlt).2] at h
      refine .inr ⟨i, e, hi, hu.mono hG, ?_⟩
      rcases h with ⟨a, b, c⟩ | ⟨a, b⟩
      · exact .inl ⟨a, fun o => hD i (b o) hlt, fun d hd => hD d (c d hd) ((hb i e hi).1 d hd)⟩
      · exact .inr ⟨a, fun d hd => hD d (b d hd) ((hb i e hi).2 d hd)⟩
    · obtain ⟨_, n1, n2, b1, b2⟩ := sc.new k e hk
      rcases h with ⟨a, b, c⟩ | ⟨a, b⟩
      · cases ho : e.own with
        | true => exact absurd (b ho) (hown k e hk ho)
        | false => exact (n1 ho l a).mono fun d hd => hD d (c d hd) (b1 d hd)
      · exact (n2 l a).mono fun d hd => hD d (b d hd) (b2 d hd)

theorem Spent.leave {Γ Δ w w' G G₁ G₂ G₃ s s₁ l} (h : Spent (Γ ++ Δ) w' G₁ G₂ s₁ l) (sc : Scope Γ Δ w w' G G₁ s) (hG : ∀ i ∈ G, i ∈ G₁)
    (hl : s.objs.length ≤ s₁.objs.length) (h₂ : ∀ i ∈ G₂, i < Γ.length → i ∈ G₃) (h₁ : ∀ i ∈ G₁, i ∈ G₃) : Spent Γ w G G₃ s l := by
  rcases h with h | ⟨j, e, hj, hown, hu, hj₂, hl'⟩
  · exact .inl (Nat.le_trans hl h)
  · rcases split hj with ⟨hlt, hj⟩ | ⟨k, rfl, hk⟩
    · rw [(sc.old j hlt).1] at hl'
      exact .inr ⟨j, e, hj, hown, hu.mono hG, h₂ j hj₂ hlt, hl'⟩
    · exact ((sc.new k e hk).1 hown l hl').more h₁

theorem Post.leave {S Γ Δ w w' G G₁ G₂ G₃ s s₁ r₂ r₃ res env} (h : Post S (Γ ++ Δ) w' G₁ G₂ s₁ r₂ res) (hi : Inv S Γ G w s env)
    (sc : Scope Γ Δ w w' G G₁ s) (hG : ∀ i ∈ G, i ∈ G₁) (h₁ : ∀ i ∈ G₁, i ∈ G₃) (st : Step (Spent Γ w G G₃ s) s s₁)
    (hl : Leaves Γ Δ r₂ r₃ G₂ G₃) : Post S Γ w G G₃ s r₃ res := by
  cases res with
  | timeout => trivial
  | fault => exact h
  | ok s₂ v =>
    obtain ⟨st₂, O, V, hv, hV, hO, hO'⟩ := h
    have hb : ∀ (i : Nat) e, Γ[i]? = some e → (∀ d ∈ e.deps, d < Γ.length) ∧ ∀ d ∈ e.inner, d < Γ.length :=
      fun i e h => ⟨hi.bound i e h, fun d hd => hi.bound i e h d (hi.within i e h d hd)⟩
    have sp : ∀ l, Spent (Γ ++ Δ) w' G₁ G₂ s₁ l → Spent Γ w G G₃ s l := fun l h => h.leave sc hG st.len hl.gone h₁
    refine ⟨st.trans st₂ (fun _ => id) sp, O, V, by rw [hl.ty]; exact hv, fun l h => ?_, fun ho l h => ?_, fun ho => ?_⟩
    · exact (hV l h).leave sc hG st.len hb hl.inner (fun k δ hk ho => (hl.owned k δ hk ho).2)
    · exact (hO (by rw [← hl.own]; exact ho) l h).leave sc hG st.len hb hl.deps (fun k δ hk ho => (hl.owned k δ hk ho).1)
    · have := hO' (by rw [← hl.own]; exact ho)
      exact ⟨fun l h => sp l (this.1 l h), this.2⟩

/-- Naming a result. -/
theorem Inv.bind {S Γ G G₁ w s s₁ env r x A V} (h : Inv S Γ G w s env) (g : Good Γ G G₁ r) (st : Step (Spent Γ w G G₁ s) s s₁)
    (hx : Is S s₁ r.ty x A V) (hV : ∀ l ∈ V, Needs Γ w G r.inner s l) (hA : r.own = false → ∀ l ∈ A, Needs Γ w G r.deps s l)
    (hA' : r.own = true → (∀ l ∈ A, Spent Γ w G G₁ s l) ∧ ∀ l ∈ A, l ∉ V) :
    Inv S (Γ ++ [r]) G₁ (w.more Γ.length A V) s₁ (env ++ [x]) ∧ Scope Γ [r] w (w.more Γ.length A V) G G₁ s := by
  constructor
  · refine (h.step g.grows st).more hx g.within g.bound (fun ho i e hi hu => ?_) (fun ho l hl hl' => (hA' ho).2 l hl' hl)
      (fun j e hj hu ho hd l hl => ?_) (fun j e hj hu ho hd l hl => h.clear (hV l hl) hj (hu.mono g.grows) ho hd)
    · have := h.free g.grows hi hu
      exact ⟨fun l hl hl' => this.1 l hl ((hA' ho).1 l hl'), fun l hl hl' => this.2 l hl ((hA' ho).1 l hl')⟩
    · cases hr : r.own with
      | true => exact fun hl' => (h.free g.grows hj hu).1 l hl' ((hA' hr).1 l hl)
      | false => exact h.clear (hA hr l hl) hj (hu.mono g.grows) ho hd
  · refine ⟨fun i hi => more_old hi, fun k δ hk => ?_⟩
    match k with
    | 0 =>
      simp at hk; subst hk
      rw [Nat.add_zero, more_new.1, more_new.2]
      exact ⟨fun ho => (hA' ho).1, hA, hV, g.bound, fun d hd => g.bound d (g.within d hd)⟩
    | k + 1 => simp at hk

theorem Post.andThen {S Γ w w' Γ' G G₁ G₂ G₂' s s' r r' res f} (h : Post S Γ w G G₁ s r res)
    (h' : ∀ s₁ v O V, Step (Spent Γ w G G₁ s) s s₁ → Is S s₁ r.ty v O V → (∀ l ∈ V, Needs Γ w G r.inner s l) →
      (r.own = false → ∀ l ∈ O, Needs Γ w G r.deps s l) → (r.own = true → (∀ l ∈ O, Spent Γ w G G₁ s l) ∧ ∀ l ∈ O, l ∉ V) →
      Post S Γ' w' G₂ G₂' s' r' (f s₁ v)) : Post S Γ' w' G₂ G₂' s' r' (res.andThen f) := by
  cases res with
  | timeout => trivial
  | fault => exact h
  | ok s₁ v => obtain ⟨a, O, V, b, c, d, e⟩ := h; exact h' s₁ v O V a b c d e

theorem inside {S : Sig} {σ : Ty} {τs : List Ty} {own a i e} (h : (captured σ τs ++ [param S (τs.length + 1) own a])[i]? = some e) :
    (i = 0 ∧ e = ⟨σ, false, [], []⟩) ∨ (∃ k τ, i = k + 1 ∧ τs[k]? = some τ ∧ e = ⟨τ, false, [], []⟩) ∨ (i = τs.length + 1 ∧ e = param S (τs.length + 1) own a) := by
  rcases getElem?_snoc h with ⟨_, h'⟩ | ⟨h', rfl⟩
  · cases i with
    | zero => simp [captured] at h'; exact .inl ⟨rfl, h'.symm⟩
    | succ k =>
      simp only [captured, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at h'
      obtain ⟨τ, h', rfl⟩ := h'
      exact .inr (.inl ⟨k, τ, rfl, h', rfl⟩)
  · exact .inr (.inr ⟨by simpa [captured] using h', rfl⟩)

/-- A call, once the function and its argument have been evaluated. -/
theorem call_ok {S : Sig} {code Γ w G G₂ s s₂ D own keep inner a b r G' body vf vx} {V A VX : List Nat} {rf rx : Entry} {τs : List Ty} {env : List Val} {O W : Nat → List Nat} {j}
    (hS : S.Ok) (hF : ∀ f, S.isFlat (S.top f) = false)
    (ih : ∀ {Γ G e r G' w s env}, Checks S Γ G e r G' → Inv S Γ G w s env → Post S Γ w G G' s r (eval code j s env e))
    (hlen : env.length = τs.length) (hc : ∀ (k : Nat) τ v, τs[k]? = some τ → env[k]? = some v → Is S s₂ τ v (O k) (W k))
    (hin : ∀ (k : Nat), k < τs.length → (∀ n ∈ O k, n ∈ V) ∧ (∀ n ∈ W k, n ∈ V)) (hown : own = true → S.isLin a = true)
    (hb : Checks S (captured (.fn own keep inner a b) τs ++ [param S (τs.length + 1) own a]) [] body r G') (hk : Keeps S (τs.length + 1) own keep inner b r)
    (hf : Is S s₂ (.fn own keep inner a b) vf [] V) (hx : Is S s₂ a vx A VX) (hok : s₂.ok) (st : Step (Spent Γ w G G₂ s) s s₂)
    (hV : ∀ l ∈ V, Needs Γ w G rf.inner s l) (hVX : ∀ l ∈ VX, Needs Γ w G rx.inner s l) (hA : own = false → ∀ l ∈ A, Needs Γ w G rx.deps s l)
    (hA' : own = true → (∀ l ∈ A, Spent Γ w G G₂ s l) ∧ (∀ l ∈ A, l ∉ VX) ∧ ∀ l ∈ A, l ∉ V)
    (hD : S.isFlat b = false → (∀ d ∈ rf.inner, d ∈ D) ∧ (keep = true → ∀ d ∈ rx.deps, d ∈ D) ∧ (inner = true → ∀ d ∈ rx.inner, d ∈ D)) :
    Post S Γ w G G₂ s ⟨b, S.isLin b, D, D⟩ (eval code j s₂ (vf :: env ++ [vx]) body) := by
  let w' : Where := ⟨fun i => if i = τs.length + 1 then A else if i = 0 then [] else O (i - 1), fun i => if i = τs.length + 1 then VX else if i = 0 then V else W (i - 1)⟩
  have w0 : w'.os 0 = [] ∧ w'.vs 0 = V := by simp [w']
  have wk : ∀ k, k < τs.length → w'.os (k + 1) = O k ∧ w'.vs (k + 1) = W k := fun k hk => by simp [w', Nat.ne_of_lt hk]
  have wp : w'.os (τs.length + 1) = A ∧ w'.vs (τs.length + 1) = VX := by simp [w']
  have po : (param S (τs.length + 1) own a).own = own := rfl
  have hi : Inv S (captured (.fn own keep inner a b) τs ++ [param S (τs.length + 1) own a]) [] w' s₂ (vf :: env ++ [vx]) := by
    refine ⟨fun i e h => ?_, fun i e h => ?_, by simp [captured, hlen], hok, fun i e h _ => ?_, fun i j e e' h h' _ _ ho hij _ l hl => ?_, fun i j e e' h h' _ _ ho _ l hl => ?_⟩
    · rcases inside h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact fun _ h => h
      · exact fun _ h => h
      · simp only [param]; split <;> simp
    · rcases inside h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
      · exact fun _ h => (nomatch h)
      · exact fun _ h => (nomatch h)
      · simp only [param]; split <;> simp [captured]
    · rcases inside h with ⟨rfl, rfl⟩ | ⟨k, τ, rfl, hk, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨vf, rfl, by rw [w0.1, w0.2]; exact hf⟩
      · have hlt : k < env.length := by rw [hlen]; exact getElem?_lt hk
        have hg := List.getElem?_eq_getElem hlt
        refine ⟨env[k], ?_, by rw [(wk k (getElem?_lt hk)).1, (wk k (getElem?_lt hk)).2]; exact hc k τ _ hk hg⟩
        rw [List.cons_append, List.getElem?_cons_succ, List.getElem?_append_left hlt]; exact hg
      · refine ⟨vx, ?_, by rw [wp.1, wp.2]; exact hx⟩
        rw [List.cons_append, List.getElem?_cons_succ, ← hlen]; simp
    · rcases inside h' with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨rfl, rfl⟩
      · cases ho
      · cases ho
      · rw [wp.1]; intro hl'
        rcases inside h with ⟨rfl, _⟩ | ⟨k, τ, rfl, hk, _⟩ | ⟨rfl, _⟩
        · rw [w0.1] at hl; cases hl
        · rw [(wk k (getElem?_lt hk)).1] at hl; exact (hA' ho).2.2 l hl' ((hin k (getElem?_lt hk)).1 l hl)
        · exact hij rfl
    · rcases inside h' with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨rfl, rfl⟩
      · cases ho
      · cases ho
      · rw [wp.1]; intro hl'
        rcases inside h with ⟨rfl, _⟩ | ⟨k, τ, rfl, hk, _⟩ | ⟨rfl, _⟩
        · rw [w0.2] at hl; exact (hA' ho).2.2 l hl' hl
        · rw [(wk k (getElem?_lt hk)).2] at hl; exact (hA' ho).2.2 l hl' ((hin k (getElem?_lt hk)).2 l hl)
        · rw [wp.2] at hl; exact (hA' ho).2.1 l hl' hl
  have := ih hb hi
  revert this
  cases eval code j s₂ (vf :: env ++ [vx]) body with
  | timeout => exact id
  | fault => exact id
  | ok s₃ v =>
    rintro ⟨st₃, O₃, V₃, hv, hV₃, _, hO₃⟩
    obtain ⟨hty, hwh, hkp, hki⟩ := hk
    have sp : ∀ l, Spent (captured (.fn own keep inner a b) τs ++ [param S (τs.length + 1) own a]) w' [] G' s₂ l → Spent Γ w G G₂ s l := by
      rintro l (h | ⟨i, e, h, ho, _, _, hl⟩)
      · exact .inl (Nat.le_trans st.len h)
      · rcases inside h with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨rfl, rfl⟩
        · cases ho
        · cases ho
        · rw [wp.1] at hl; exact (hA' ho).1 l hl
    refine ⟨st.trans st₃ (fun _ => id) sp, O₃, V₃, by rw [← hty]; exact hv, fun l hl => ?_, fun ho l hl => ?_, fun ho => ?_⟩
    · cases hfl : S.isFlat b with
      | true => rw [hv.nothing hS hF (by rw [hty]; exact hfl)] at hl; cases hl
      | false =>
        obtain ⟨d1, d2, d3⟩ := hD hfl
        rcases hV₃ l hl with h | ⟨i, e, h, _, h'⟩
        · exact .inl (Nat.le_trans st.len h)
        · rcases inside h with ⟨rfl, _⟩ | ⟨k, τ, rfl, hk, _⟩ | ⟨rfl, rfl⟩
          · rw [w0.1, w0.2] at h'; rcases h' with ⟨h', _⟩ | ⟨h', _⟩
            · cases h'
            · exact (hV l h').mono d1
          · have hk := getElem?_lt hk
            rw [(wk k hk).1, (wk k hk).2] at h'
            refine (hV l ?_).mono d1
            rcases h' with ⟨h', _⟩ | ⟨h', _⟩
            · exact (hin k hk).1 l h'
            · exact (hin k hk).2 l h'
          · rw [wp.1, wp.2] at h'
            rcases h' with ⟨h', h1, h2⟩ | ⟨h', h2⟩
            · have hof : own = false ∧ keep = true := by
                cases ho : own with
                | true => have := hkp (.inr (h1 ho)); rw [ho] at this; exact this
                | false =>
                  subst ho
                  cases hla : S.isLin a with
                  | true => exact hkp (.inr (h2 _ (by simp [param, hla])))
                  | false => rw [hx.ordinary hla] at h'; cases h'
              exact (hA hof.1 l h').mono (d2 hof.2)
            · exact (hVX l h').mono (d3 (hki (.inr (h2 0 (by simp [param])))))
    · have : O₃ = [] := hv.ordinary (by rw [hty]; exact ho)
      rw [this] at hl; cases hl
    · have ho' : r.own = true := by rw [hwh, hty]; exact ho
      exact ⟨fun l hl => sp l ((hO₃ ho').1 l hl), (hO₃ ho').2⟩

/-- What's known of a part of something, once that's been matched on. -/
structure Part (S : Sig) (Γ : List Entry) (w : Where) (G G₁ : List Nat) (s s₂ : St) (δ : Entry) (x : Val) (A V : List Nat) : Prop where
  is : Is S s₂ δ.ty x A V
  within : ∀ d ∈ δ.inner, d ∈ δ.deps
  bound : ∀ d ∈ δ.deps, d < Γ.length
  spent : δ.own = true → ∀ l ∈ A, Spent Γ w G G₁ s l
  needs : δ.own = false → ∀ l ∈ A, Needs Γ w G δ.deps s l
  views : ∀ l ∈ V, Needs Γ w G δ.inner s l

/-- Naming both of its parts. -/
theorem Inv.parts {S Γ G G₁ w s s₂ env δ δ' x y A B V W} (hi : Inv S Γ G w s env) (h : Inv S Γ G₁ w s₂ env) (hG : ∀ i ∈ G, i ∈ G₁)
    (p : Part S Γ w G G₁ s s₂ δ x A V) (q : Part S Γ w G G₁ s s₂ δ' y B W)
    (c : δ.own = true → ∀ l ∈ A, l ∉ V ∧ l ∉ W ∧ l ∉ B) (c' : δ'.own = true → ∀ l ∈ B, l ∉ W ∧ l ∉ V ∧ l ∉ A) :
    Inv S (Γ ++ [δ, δ']) G₁ ((w.more Γ.length A V).more (Γ.length + 1) B W) s₂ (env ++ [x, y]) ∧
      Scope Γ [δ, δ'] w ((w.more Γ.length A V).more (Γ.length + 1) B W) G G₁ s := by
  have hold : ∀ {δ x A V}, Part S Γ w G G₁ s s₂ δ x A V → δ.own = true → ∀ (i : Nat) e, Γ[i]? = some e → Usable G₁ i e →
      (∀ l ∈ w.os i, l ∉ A) ∧ ∀ l ∈ w.vs i, l ∉ A := fun p ho i e hj hu =>
    ⟨fun l hl hl' => (hi.free hG hj hu).1 l hl (p.spent ho l hl'), fun l hl hl' => (hi.free hG hj hu).2 l hl (p.spent ho l hl')⟩
  have hA : ∀ {δ x A V}, Part S Γ w G G₁ s s₂ δ x A V → ∀ (j : Nat) e, Γ[j]? = some e → Usable G₁ j e → e.own = true → j ∉ δ.deps →
      ∀ l ∈ A, l ∉ w.os j := by
    intro δ x A V p j e hj hu ho hd l hl
    cases hr : δ.own with
    | true => exact fun hl' => (hi.free hG hj hu).1 l hl' (p.spent hr l hl)
    | false => exact hi.clear (p.needs hr l hl) hj (hu.mono hG) ho hd
  have h₁ := h.more p.is p.within p.bound (hold p) (fun ho l hl hl' => (c ho l hl').1 hl) (hA p)
    (fun j e hj hu ho hd l hl => hi.clear (p.views l hl) hj (hu.mono hG) ho hd)
  have h₂ := h₁.more (r := δ') (A := B) (V := W) q.is q.within (fun d hd => by simp; exact Nat.lt_succ_of_lt (q.bound d hd))
    (fun ho i e hj hu => by
      rcases getElem?_snoc hj with ⟨hlt, hj⟩ | ⟨rfl, rfl⟩
      · rw [(more_old hlt).1, (more_old hlt).2]; exact hold q ho i e hj hu
      · rw [more_new.1, more_new.2]; exact ⟨fun l hl hl' => (c' ho l hl').2.2 hl, fun l hl hl' => (c' ho l hl').2.1 hl⟩)
    (fun ho l hl hl' => (c' ho l hl').1 hl)
    (fun j e hj hu ho hd l hl => by
      rcases getElem?_snoc hj with ⟨hlt, hj⟩ | ⟨rfl, rfl⟩
      · rw [(more_old hlt).1]; exact hA q j e hj hu ho hd l hl
      · rw [more_new.1]; exact fun hl' => (c ho l hl').2.2 hl)
    (fun j e hj hu ho hd l hl => by
      rcases getElem?_snoc hj with ⟨hlt, hj⟩ | ⟨rfl, rfl⟩
      · rw [(more_old hlt).1]; exact hi.clear (q.views l hl) hj (hu.mono hG) ho hd
      · rw [more_new.1]; exact fun hl' => (c ho l hl').2.1 hl)
  have len : (Γ ++ [δ]).length = Γ.length + 1 := by simp
  rw [len] at h₂
  refine ⟨by simpa using h₂, fun i hlt => ?_, fun k ε hk => ?_⟩
  · rw [(more_old (Nat.lt_succ_of_lt hlt)).1, (more_old (Nat.lt_succ_of_lt hlt)).2]; exact more_old hlt
  · match k with
    | 0 =>
      simp at hk; subst hk
      have lt : Γ.length < Γ.length + 1 := Nat.lt_succ_self _
      rw [show Γ.length + 0 = Γ.length from rfl, (more_old lt).1, (more_old lt).2, more_new.1, more_new.2]
      exact ⟨p.spent, p.needs, p.views, p.bound, fun d hd => p.bound d (p.within d hd)⟩
    | 1 =>
      simp at hk; subst hk
      rw [more_new.1, more_new.2]
      exact ⟨q.spent, q.needs, q.views, q.bound, fun d hd => q.bound d (q.within d hd)⟩
    | k + 2 => simp at hk

theorem alloc_step {X} {s : St} {o : Obj} : Step X s { s with objs := s.objs ++ [o] } := by
  have old : ∀ (l : Nat) c, s.objs[l]? = some c → (s.objs ++ [o])[l]? = some c := fun l c h => by
    rw [List.getElem?_append_left (getElem?_lt h)]; exact h
  exact ⟨old, by simp, fun _ h => .inl h, fun ok l hl => let ⟨t, x, y, h⟩ := ok l hl; ⟨t, x, y, old _ _ h⟩⟩

theorem sound {S : Sig} {code} (hS : S.Ok) (hP : Program S code) : ∀ j {Γ G e r G' w s env}, Checks S Γ G e r G' → Inv S Γ G w s env →
    Post S Γ w G G' s r (eval code j s env e) := by
  have hF : ∀ f, S.isFlat (S.top f) = false := fun f => by obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hP f; rw [h]; rfl
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
    intro Γ G e r G' w s env h hi
    cases h with
    | lit => exact ⟨Step.refl s, [], [], .int, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun h => by cases h⟩
    | @add _ _ G₁ _ a b ra rb ha hb hta htb =>
      simp only [eval]
      have ga := ha.good hi.within hi.bound
      have gb := hb.good hi.within hi.bound
      refine (ih ha hi).andThen fun s₁ x A VA st₁ hx _ _ _ => ?_
      refine (ih hb (hi.step ga.grows st₁)).andThen fun s₂ y B VB st₂ hy _ _ _ => ?_
      have st : Step (Spent Γ w G G' s) s s₂ := st₁.trans st₂ (fun _ h => h.more gb.grows) (fun _ h => h.before ga.grows st₁.len)
      obtain ⟨m, rfl⟩ := (hta ▸ hx).number hF
      obtain ⟨n, rfl⟩ := (htb ▸ hy).number hF
      exact ⟨st, [], [], .int, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun h => by cases h⟩
    | top => exact ⟨Step.refl s, [], [], .top, fun _ h => (nomatch h), fun _ _ h => (nomatch h), fun h => by cases h⟩
    | @var _ _ i _ hv ho hu =>
      obtain ⟨v, h1, h2⟩ := hi.good _ _ hv hu
      simp only [eval, h1]
      exact ⟨Step.refl s, _, _, h2, (Needs.var hv hu).2.2, (Needs.var hv hu).2.1, fun h => by rw [ho] at h; cases h⟩
    | @look _ _ i e hv ho hu =>
      obtain ⟨v, h1, h2⟩ := hi.good _ _ hv hu
      simp only [eval, h1]
      exact ⟨Step.refl s, _, _, h2, (Needs.var hv hu).2.2, fun _ => (Needs.var hv hu).1, fun h => by cases h⟩
    | @take _ _ i e hv ho hu hni =>
      obtain ⟨v, h1, h2⟩ := hi.good _ _ hv hu
      simp only [eval, h1]
      exact ⟨Step.refl s, _, _, h2, (Needs.var hv hu).2.2, (fun h => by cases h), fun _ =>
        ⟨fun l hl => .inr ⟨i, e, hv, ho, hu, List.mem_cons_self, hl⟩, fun l hl hl' => hi.unseen i i e e hv hv hu hu ho hni l hl' hl⟩⟩
    | @lam _ _ D caps body own keep inner a b r' G'' τs hlen hcaps hD hown hb hk =>
      simp only [eval, alloc]
      let V := (List.range τs.length).flatMap fun k => w.os (caps.getD k 0) ++ w.vs (caps.getD k 0)
      have cap : ∀ k, k < τs.length → ∃ i τ e v, caps[k]? = some i ∧ caps.getD k 0 = i ∧ τs[k]? = some τ ∧ Γ[i]? = some e ∧ e.ty = τ ∧ Usable G i e ∧
          env[i]? = some v ∧ Is S s τ v (w.os i) (w.vs i) ∧ (∀ l, l ∈ w.os i ∨ l ∈ w.vs i → Needs Γ w G D s l) := by
        intro k hk
        have hk' : k < caps.length := by rw [← hlen]; exact hk
        obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hcaps k caps[k] τs[k] (List.getElem?_eq_getElem hk') (List.getElem?_eq_getElem hk)
        obtain ⟨v, hv, his⟩ := hi.good _ _ h1 h3
        refine ⟨_, _, e, v, List.getElem?_eq_getElem hk', by simp [List.getD, hk'], List.getElem?_eq_getElem hk, h1, h2, h3, hv, by rw [← h2]; exact his, ?_⟩
        rintro l (hl | hl)
        · exact .inr ⟨_, e, h1, h3, .inl ⟨hl, h4, h5⟩⟩
        · exact .inr ⟨_, e, h1, h3, .inr ⟨hl, h6⟩⟩
      have inV : ∀ l ∈ V, Needs Γ w G D s l ∧ l < s.objs.length := by
        intro l hl
        obtain ⟨k, hk, hl⟩ := List.mem_flatMap.mp hl
        obtain ⟨i, τ, e, v, _, hgi, _, _, _, _, _, his, hn⟩ := cap k (List.mem_range.mp hk)
        rw [hgi] at hl
        rcases List.mem_append.mp hl with hl | hl
        · exact ⟨hn l (.inl hl), his.lt.1 l hl⟩
        · exact ⟨hn l (.inr hl), his.lt.2 l hl⟩
      refine ⟨alloc_step, [], V, .clo (env := caps.map (env.getD · (.int 0))) (body := body) (τs := τs) (O := fun k => w.os (caps.getD k 0)) (W := fun k => w.vs (caps.getD k 0)) (by simp) (by simp [hlen]) ?_ ?_ ?_ hown
        (by rw [hlen]; exact hb) (by rw [hlen]; exact hk), fun l hl => (inV l hl).1, fun _ _ h => (nomatch h), fun h => by cases h⟩
      · intro k τ v hτ hv
        obtain ⟨i, τ', e, v', hci, hgi, hτ', _, _, _, hv', his, _⟩ := cap k (getElem?_lt hτ)
        rw [hτ] at hτ'; cases hτ'
        simp only [List.getElem?_map, hci, Option.map_some, List.getD, hv', Option.getD_some, Option.some.injEq] at hv
        subst hv
        simp only [hgi]
        exact his.step (X := fun _ => False) alloc_step (fun _ _ => id) (fun _ _ => id)
      · intro k hk
        exact ⟨fun n hn => List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_append.mpr (.inl hn)⟩, fun n hn => List.mem_flatMap.mpr ⟨k, List.mem_range.mpr hk, List.mem_append.mpr (.inr hn)⟩⟩
      · intro n hn; exact Nat.lt_of_lt_of_le (inV n hn).2 (by simp)
    | @app _ _ G₁ _ D f x own keep inner a b rf rx hf hft hx hxt hxo hlive hD _ =>
      simp only [eval]
      have gf := hf.good hi.within hi.bound
      have gx := hx.good hi.within hi.bound
      refine (ih hf hi).andThen fun s₁ vf Of V st₁ hvf hV _ _ => ?_
      have hi₁ := hi.step gf.grows st₁
      refine (ih hx hi₁).andThen fun s₂ vx A VX st₂ hvx hVX hA hA' => ?_
      have hi₂ := hi₁.step gx.grows st₂
      have st : Step (Spent Γ w G G' s) s s₂ := st₁.trans st₂ (fun _ h => h.more gx.grows) (fun _ h => h.before gf.grows st₁.len)
      have clear : ∀ l ∈ V, ¬ Spent Γ w G₁ G' s₁ l := fun l hl =>
        hi.unspent gf.grows (hV l hl) (hvf.lt.2 l hl) (fun d hd => hlive d (by simp [gf.within d hd]))
      rw [hxt] at hvx
      rw [hxo] at hA hA'
      have hA₂ : own = true → (∀ l ∈ A, Spent Γ w G G' s l) ∧ (∀ l ∈ A, l ∉ VX) ∧ ∀ l ∈ A, l ∉ V := fun ho =>
        ⟨fun l hl => ((hA' ho).1 l hl).before gf.grows st₁.len, (hA' ho).2, fun l hl hl' => clear l hl' ((hA' ho).1 l hl)⟩
      have hVX' := fun l hl => (hVX l hl).before (s := s) gf.grows st₁.len
      have hA₁ := fun (ho : own = false) l hl => (hA ho l hl).before (s := s) gf.grows st₁.len
      rw [hft] at hvf
      have hvf' := hvf
      generalize hτ : Ty.fn own keep inner a b = τ at hvf
      cases hvf with
      | int => cases hτ
      | lin => cases hτ
      | ord => cases hτ
      | @top g =>
        obtain ⟨own', keep', inner', a', b', r', G'', ht, ho', hb, hk⟩ := hP g
        rw [ht] at hτ; cases hτ
        exact call_ok (τs := []) (env := []) (O := fun _ => []) (W := fun _ => []) (V := []) hS hF ih rfl (fun k τ v h => by simp at h) (fun k h => by simp at h) ho' (by rw [ht] at hb; exact hb) hk (by rw [← ht]; exact .top) hvx hi₂.ok st
          (fun _ h => (nomatch h)) hVX' hA₁ (fun ho => ⟨(hA₂ ho).1, (hA₂ ho).2.1, fun _ _ h => (nomatch h)⟩) hD
      | @clo l env' body _ _ _ _ _ r' G'' _ τs O W hc hl hcs hin hlt ho' hb hk =>
        cases hτ
        have hc₂ := st₂.objs _ _ hc
        have hnf : l ∉ s₂.freed := fun h => by obtain ⟨_, _, _, h⟩ := hi₂.ok l h; rw [hc₂] at h; cases h
        simp only [hnf, hc₂, ite_false]
        exact call_ok hS hF ih hl (fun k τ v h h' => (hcs k τ v h h').step st₂ (fun n hn => clear n ((hin k (getElem?_lt h)).1 n hn)) (fun n hn => clear n ((hin k (getElem?_lt h)).2 n hn)))
          hin ho' hb hk (hvf'.step st₂ (fun _ h => (nomatch h)) clear) hvx hi₂.ok st hV hVX' hA₁ hA₂ hD
    | @con _ _ G₁ _ D t a b d ra rb ha hb hta htb hwa hwb hin hD =>
      simp only [eval]
      have ga := ha.good hi.within hi.bound
      have gb := hb.good hi.within hi.bound
      refine (ih ha hi).andThen fun s₁ x A VA st₁ hx hVA _ hA => ?_
      have hi₁ := hi.step ga.grows st₁
      refine (ih hb hi₁).andThen fun s₂ y B VB st₂ hy hVB _ hB => ?_
      have hi₂ := hi₁.step gb.grows st₂
      have st : Step (Spent Γ w G G' s) s s₂ := st₁.trans st₂ (fun _ h => h.more gb.grows) (fun _ h => h.before ga.grows st₁.len)
      -- Something with no nodes has none that aren't spent, or that are viewed.
      have own : ∀ {r v s' G₀ s₀ O V}, S.Whole r → Is S s' r.ty v O V → (r.own = true → (∀ l ∈ O, Spent Γ w G₀ G₁ s₀ l) ∧ ∀ l ∈ O, l ∉ V) →
          (∀ l ∈ O, Spent Γ w G₀ G₁ s₀ l) ∧ ∀ l ∈ O, l ∉ V := by
        intro r v s' G₀ s₀ O V hw his h
        cases ho : r.own with
        | true => exact h ho
        | false => rw [his.ordinary (by rw [← hw]; exact ho)]; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
      have hA := own hwa hx hA
      have hB : (∀ l ∈ B, Spent Γ w G₁ G' s₁ l) ∧ ∀ l ∈ B, l ∉ VB := by
        cases ho : rb.own with
        | true => exact hB ho
        | false => rw [hy.ordinary (by rw [← hwb]; exact ho)]; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
      have hAs : ∀ l ∈ A, ¬ Spent Γ w G₁ G' s₁ l := by
        rintro l hl (hn | ⟨j, e, hj, hown, hju, hj₂, hlj⟩)
        · exact absurd (hx.lt.1 l hl) (Nat.not_lt.mpr hn)
        · exact (hi.free ga.grows hj hju).1 l hlj (hA.1 l hl)
      have hVAs : ∀ l ∈ VA, ¬ Spent Γ w G₁ G' s₁ l := fun l hl =>
        hi.unspent ga.grows (hVA l hl) (hx.lt.2 l hl) (fun d hd => (hD d (hin d (by simp [hd]))).1)
      have hAVB : ∀ l ∈ A, l ∉ VB := by
        intro l hl hl'
        rcases hVB l hl' with hn | ⟨i, e, h1, h2, ⟨h3, _⟩ | ⟨h3, _⟩⟩
        · exact absurd (hx.lt.1 l hl) (Nat.not_lt.mpr hn)
        · exact (hi.free ga.grows h1 h2).1 l h3 (hA.1 l hl)
        · exact (hi.free ga.grows h1 h2).2 l h3 (hA.1 l hl)
      have new : Step (fun _ => False) s₂ { s₂ with objs := s₂.objs ++ [.con (S.linear d) t x y] } := alloc_step
      have hx' := (hx.step st₂ hAs hVAs).step new (fun _ _ => id) (fun _ _ => id)
      have hy' := hy.step new (fun _ _ => id) (fun _ _ => id)
      have hx₂ := hx.step st₂ hAs hVAs
      rw [hta] at hx'
      rw [htb] at hy'
      have hVV : ∀ l ∈ VA ++ VB, Needs Γ w G D s l := by
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact (hVA l hl).mono (fun d hd => hin d (by simp [hd]))
        · exact ((hVB l hl).before ga.grows st₁.len).mono (fun d hd => hin d (by simp [hd]))
      simp only [alloc]
      cases hl : S.linear d with
      | true =>
        rw [hl] at hx' hy'
        refine ⟨st.trans alloc_step (fun _ => id) (fun _ => id), _, _, .lin hl (t := t) (x := x) (y := y) (by simp) (fun hf => ?_) hx' hy'
          (fun h => Nat.lt_irrefl _ (hx₂.lt.1 _ h)) (fun h => Nat.lt_irrefl _ (hy.lt.1 _ h)) (fun l hl hl' => hAs l hl (hB.1 l hl')), hVV, (fun h => by cases h), fun _ => ⟨fun l hl => ?_, fun l hl hl' => ?_⟩⟩
        · obtain ⟨_, _, _, h⟩ := hi₂.ok _ hf; exact Nat.lt_irrefl _ (getElem?_lt h)
        · simp only [List.mem_cons, List.mem_append] at hl
          rcases hl with rfl | hl | hl
          · exact .inl st.len
          · exact (hA.1 l hl).more gb.grows
          · exact (hB.1 l hl).before ga.grows st₁.len
        · simp only [List.mem_cons, List.mem_append] at hl hl'
          rcases hl with rfl | hl | hl
          · rcases hl' with hl' | hl'
            · exact Nat.lt_irrefl _ (hx₂.lt.2 _ hl')
            · exact Nat.lt_irrefl _ (hy.lt.2 _ hl')
          · exact hl'.elim (hA.2 l hl) (hAVB l hl)
          · exact hl'.elim (fun h => hVAs l h (hB.1 l hl)) (hB.2 l hl)
      | false =>
        rw [hl] at hx' hy'
        have ea := hx'.ordinary (hS.holds d t hl).1
        have eb := hy'.ordinary (hS.holds d t hl).2
        subst ea; subst eb
        exact ⟨st.trans alloc_step (fun _ => id) (fun _ => id), [], _, .ord hl (t := t) (x := x) (y := y) (by simp) hx' hy', hVV, fun _ _ h => (nomatch h), fun h => by cases h⟩
    | @lett _ _ G₁ G₂ _ e b r₁ r₂ _ he hb hl hG _ =>
      simp only [eval]
      have ge := he.good hi.within hi.bound
      refine (ih he hi).andThen fun s₁ v O V st₁ hv hV hO hO' => ?_
      obtain ⟨hi₂, sc⟩ := hi.bind ge st₁ hv hV hO hO'
      exact (ih hb hi₂).leave hi sc ge.grows hG ⟨st₁.objs, st₁.len, fun l h => (st₁.freed l h).imp id (fun h => h.more hG), st₁.ok⟩ hl
    | @opened _ _ G₁ _ e d t f r₁ _ r₂ G₂ he hty hlin hown hb hl hG _ =>
      simp only [eval]
      have ge := he.good hi.within hi.bound
      refine (ih he hi).andThen fun s₁ v O V st₁ hv hV _ hO' => ?_
      have hi₁ := hi.step ge.grows st₁
      obtain ⟨hO, hOV⟩ := hO' hown
      rw [hty] at hv
      generalize hτ : Ty.data d = τ at hv
      cases hv with
      | int => cases hτ
      | clo => cases hτ
      | @top g => obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hP g; rw [h] at hτ; cases hτ
      | @ord d' _ _ _ _ _ _ hl' => cases hτ; rw [hlin] at hl'; cases hl'
      | @lin d' l tag x y A B V W _ hc hf hx hy h1 h2 h3 =>
        cases hτ
        simp only [look, hf, hc, ite_false]
        have fr : Step (· = l) s₁ { s₁ with freed := l :: s₁.freed } :=
          ⟨fun _ _ h => h, Nat.le_refl _, fun k hk => by simp at hk; exact hk.symm, fun ok k hk => by
            simp at hk; rcases hk with rfl | hk
            · exact ⟨_, _, _, hc⟩
            · exact ok k hk⟩
        have hl' := hOV l (by simp)
        simp only [List.mem_append, not_or] at hl'
        have hi₂ := hi₁.freed (fun _ h => h) fr (fun i e h hu =>
          ⟨fun k hk hkl => (hi.free ge.grows h hu).1 k hk (hO k (by simp [hkl])), fun k hk hkl => (hi.free ge.grows h hu).2 k hk (hO k (by simp [hkl]))⟩)
        have part : ∀ {τ z C U}, Is S s₁ τ z C U → l ∉ C → l ∉ U → (∀ k ∈ C, k ∈ l :: (A ++ B)) → (∀ k ∈ U, k ∈ V ++ W) →
            Part S Γ w G G₁ s { s₁ with freed := l :: s₁.freed } ⟨τ, S.isLin τ, r₁.inner, r₁.inner⟩ z C U := fun hz hC hU sub sub' =>
          ⟨hz.step fr (fun k hk hkl => hC (hkl ▸ hk)) (fun k hk hkl => hU (hkl ▸ hk)), fun _ h => h, fun d hd => ge.bound d (ge.within d hd),
           fun _ k hk => hO k (sub k hk), (fun ho k hk => by rw [hz.ordinary ho] at hk; cases hk), fun k hk => hV k (sub' k hk)⟩
        obtain ⟨hi₄, sc⟩ := hi.parts hi₂ ge.grows (part hx h1 hl'.1 (fun k hk => by simp [hk]) (fun k hk => by simp [hk]))
          (part hy h2 hl'.2 (fun k hk => by simp [hk]) (fun k hk => by simp [hk]))
          (fun _ k hk => by have := hOV k (by simp [hk]); simp only [List.mem_append, not_or] at this; exact ⟨this.1, this.2, h3 k hk⟩)
          (fun _ k hk => by have := hOV k (by simp [hk]); simp only [List.mem_append, not_or] at this; exact ⟨this.2, this.1, fun h => h3 k h hk⟩)
        exact (ih (hb tag) hi₄).leave hi sc ge.grows hG
          (st₁.trans fr (fun _ h => h.more hG) (fun k hk => (hO k (by simp [hk])).more hG)) (hl tag)
    | @viewed _ _ G₁ _ e d t f r₁ _ r₂ G₂ he hty hown hb hl hG _ =>
      simp only [eval]
      have ge := he.good hi.within hi.bound
      refine (ih he hi).andThen fun s₁ v O V st₁ hv hV hO _ => ?_
      have hi₁ := hi.step ge.grows st₁
      have hO := hO hown
      have st : Step (Spent Γ w G G' s) s s₁ := ⟨st₁.objs, st₁.len, fun l h => (st₁.freed l h).imp id (fun h => h.more hG), st₁.ok⟩
      have part : ∀ {τ z C U}, Is S s₁ τ z C U → (∀ k ∈ C, k ∈ O) → (∀ k ∈ U, k ∈ V) → Part S Γ w G G₁ s s₁ (S.part r₁ τ) z C U := by
        intro τ z C U hz sub sub'
        refine ⟨hz, fun d hd => ?_, fun d hd => ?_, (fun h => by cases h), fun _ k hk => ?_, fun k hk => hV k (sub' k hk)⟩
        · simp only [Sig.part] at hd ⊢; split
          · exact ge.within d hd
          · exact hd
        · simp only [Sig.part] at hd; split at hd
          · exact ge.bound d hd
          · exact ge.bound d (ge.within d hd)
        · cases hτ : S.isLin τ with
          | true => simp only [Sig.part, hτ, ite_true]; exact hO k (sub k hk)
          | false => rw [hz.ordinary hτ] at hk; cases hk
      have go : ∀ {tag x y A B V' W'}, Is S s₁ (S.fields d tag).1 x A V' → Is S s₁ (S.fields d tag).2 y B W' → (∀ k ∈ A, k ∈ O) → (∀ k ∈ B, k ∈ O) →
          (∀ k ∈ V', k ∈ V) → (∀ k ∈ W', k ∈ V) → Post S Γ w G G' s r (eval code j s₁ (env ++ [x, y]) (if tag then t else f)) := by
        intro tag x y A B V' W' hx hy a b c d'
        obtain ⟨hi₄, sc⟩ := hi.parts hi₁ ge.grows (part hx a c) (part hy b d') (fun h => by cases h) (fun h => by cases h)
        exact (ih (hb tag) hi₄).leave hi sc ge.grows hG st (hl tag)
      rw [hty] at hv
      generalize hτ : Ty.data d = τ at hv
      cases hv with
      | int => cases hτ
      | clo => cases hτ
      | @top g => obtain ⟨_, _, _, _, _, _, _, h, _⟩ := hP g; rw [h] at hτ; cases hτ
      | @ord d' l tag x y V W _ hc hx hy =>
        cases hτ
        have hf : l ∉ s₁.freed := fun h => by obtain ⟨_, _, _, h⟩ := hi₁.ok l h; rw [hc] at h; cases h
        simp only [look, hf, hc, ite_false]
        exact go hx hy (fun _ h => h) (fun _ h => h) (fun k hk => by simp [hk]) (fun k hk => by simp [hk])
      | @lin d' l tag x y A B V W _ hc hf hx hy _ _ _ =>
        cases hτ
        simp only [look, hf, hc, ite_false]
        exact go hx hy (fun k hk => by simp [hk]) (fun k hk => by simp [hk]) (fun k hk => by simp [hk]) (fun k hk => by simp [hk])

/-- A program that passes never uses a node that's been freed, by any function that
    views it or otherwise, and never frees one twice. -/
theorem safety {S : Sig} {code e r G} (hS : S.Ok) (hP : Program S code) (h : Checks S [] [] e r G) :
    ∀ j, eval code j ⟨[], []⟩ [] e ≠ .fault := by
  intro j hf
  have hi : Inv S [] [] ⟨fun _ => [], fun _ => []⟩ ⟨[], []⟩ [] :=
    ⟨fun i e h => by simp at h, fun i e h => by simp at h, rfl, fun l h => (nomatch h), fun i e h => by simp at h,
     fun i j e e' h => by simp at h, fun i j e e' h => by simp at h⟩
  have := sound hS hP j h hi
  rw [hf] at this
  exact this

/-! ## That it says something

  A node, a box of a function that views it, and `unBox : view Box a -> a`, which gives
  the function back. That's what TypeSystem.Linear once got wrong. -/

/-- 0 is something linear, of two Ints, and 1 is a box of a function and an Int. -/
def boxes : Sig where
  fields d _ := if d = 0 then (.int, .int) else (.fn false false false .int .int, .int)
  linear d := d == 0
  linVar _ := false
  flat d := d == 0
  top _ := .fn false false true (.data 1) (.fn false false false .int .int)

theorem boxes_ok : boxes.Ok :=
  ⟨fun d t h => by by_cases hd : d = 0 <;> simp_all [boxes, Sig.isLin], fun d t h => by by_cases hd : d = 0 <;> simp_all [boxes, Sig.isFlat]⟩

/-- What a box has, and says that it does. -/
def unBox : Nat → Tm := fun _ => .viewed (.var 1) (.var 2) (.var 2)

theorem unBox_program : Program boxes unBox := by
  intro f
  refine ⟨false, false, true, .data 1, .fn false false false .int .int, ⟨.fn false false false .int .int, false, [0], [0]⟩, [], rfl, (fun h => by cases h), ?_, rfl, rfl, by simp, by simp⟩
  refine .viewed (d := 1) (r := param boxes 1 false (.data 1)) (r₂ := fun _ => ⟨.fn false false false .int .int, false, [0], [0]⟩) (G₁ := []) (G₂ := fun _ => [])
    (.var rfl rfl (by simp [Usable])) rfl rfl (fun b => ?_) (fun b => ?_) (by simp) (by simp [captured])
  · cases b <;> exact .var rfl rfl (by simp [Usable])
  · refine ⟨rfl, rfl, by simp, by simp, by simp, fun k δ h ho => ?_, by simp⟩
    match k with
    | 0 => simp [Sig.part] at h; subst h; cases ho
    | 1 => simp [Sig.part] at h; subst h; cases ho
    | k + 2 => simp at h

def node : Tm := .con true true (.lit 1) (.lit 2)
def boxed : Tm := .con false true (.lam [0] (.viewed (.var 1) (.var 3) (.var 3))) (.lit 0)
def free : Tm := .opened (.var 0) (.lit 0) (.lit 0)

/-- Used after the node's been freed, and before. -/
def after : Tm := .lett node (.lett boxed (.lett (.app (.top 0) (.var 1)) (.lett free (.app (.var 2) (.lit 1)))))
def before : Tm := .lett node (.lett boxed (.lett (.app (.top 0) (.var 1)) (.lett (.app (.var 2) (.lit 1)) (.lett free (.var 3)))))

theorem after_faults : eval unBox 9 ⟨[], []⟩ [] after = .fault := by rfl

/-- However its types are chosen, what goes wrong is refused, -/
theorem after_refused {S r G} (hS : S.Ok) (hP : Program S unBox) : ¬ Checks S [] [] after r G := fun h => safety hS hP h 9 after_faults

/-- and what doesn't needn't be. -/
theorem before_checks : ∃ G, Checks boxes [] [] before ⟨.int, false, [], []⟩ G := by
  have lv : ∀ {Γ : List Entry} {r : Entry} {G G' : List Nat}, (∀ i ∈ G, i ∈ G') → Leaves Γ [r] ⟨.int, false, [], []⟩ ⟨.int, false, [], []⟩ G G' :=
    fun h => ⟨rfl, rfl, by simp, by simp, by simp, by simp, fun i hi _ => h i hi⟩
  refine ⟨[0], .lett (G₁ := []) (G₂ := [0]) (r := ⟨.data 0, true, [], []⟩) (r₂ := ⟨.int, false, [], []⟩) ?_ ?_ (lv (by simp)) (by simp) (by simp)⟩
  · exact .con (S := boxes) (d := 0) (D := []) .lit .lit rfl rfl rfl rfl (by simp) (by simp)
  refine .lett (G₁ := []) (G₂ := [0]) (r := ⟨.data 1, false, [0], [0]⟩) (r₂ := ⟨.int, false, [], []⟩) ?_ ?_ (lv (by simp)) (by simp) (by simp)
  · refine .con (S := boxes) (d := 1) (D := [0]) (G₁ := []) (ra := ⟨.fn false false false .int .int, false, [0], [0]⟩) ?_ .lit rfl rfl rfl rfl (by simp) (by simp)
    refine .lam (τs := [.data 0]) (r := ⟨.int, false, [], []⟩) (G' := []) rfl ?_ (by simp) (fun h => by cases h) ?_ ⟨rfl, rfl, by simp, by simp⟩
    · intro k i τ h h'
      match k with
      | 0 => simp at h h'; subst h; subst h'; exact ⟨_, rfl, rfl, by simp [Usable], by simp, by simp, by simp⟩
      | k + 1 => simp at h
    · refine .viewed (d := 0) (r := ⟨.data 0, false, [], []⟩) (r₂ := fun _ => ⟨.int, false, [], []⟩) (G₁ := []) (G₂ := fun _ => [])
        (.var rfl rfl (by simp [Usable])) rfl rfl (fun b => ?_) (fun b => ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩) (by simp) (by simp)
      cases b <;> exact .var rfl rfl (by simp [Usable])
  refine .lett (G₁ := []) (G₂ := [0]) (r := ⟨.fn false false false .int .int, false, [0], [0]⟩) (r₂ := ⟨.int, false, [], []⟩) ?_ ?_ (lv (by simp)) (by simp) (by simp)
  · exact .app (S := boxes) (D := [0]) .top rfl (.var rfl rfl (by simp [Usable])) rfl rfl (by simp) (by simp) (by simp)
  refine .lett (G₁ := []) (G₂ := [0]) (r := ⟨.int, false, [], []⟩) (r₂ := ⟨.int, false, [], []⟩) ?_ ?_ (lv (by simp)) (by simp) (by simp)
  · exact .app (S := boxes) (D := []) (.var rfl rfl (by simp [Usable])) rfl .lit rfl rfl (by simp) (by simp [Sig.isFlat]) (by simp)
  refine .lett (G₁ := [0]) (G₂ := [0]) (r := ⟨.int, false, [], []⟩) (r₂ := ⟨.int, false, [], []⟩) ?_ (.var rfl rfl (by simp [Usable])) (lv (by simp)) (by simp) (by simp)
  exact .opened (d := 0) (r := ⟨.data 0, true, [], []⟩) (r₂ := fun _ => ⟨.int, false, [], []⟩) (G₁ := [0]) (G₂ := fun _ => [0]) (.take (G := []) (i := 0) (e := ⟨.data 0, true, [], []⟩) rfl rfl (by simp [Usable]) (by simp)) rfl rfl rfl
    (fun b => by cases b <;> exact .lit) (fun b => ⟨rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩) (by simp) (by simp)

end Linear

#print axioms Linear.safety
#print axioms Linear.before_checks
#print axioms Linear.after_refused

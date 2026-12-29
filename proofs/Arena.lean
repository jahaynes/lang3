/-
  Memory safety of arenas, as TypeSystem.Reach checks it.

  A language with allocators, closures that capture allocators as well as values,
  data, recursion and calls in another allocator (f @tmp x), run by an evaluator that
  faults if anything in a freed arena is used, or if anything is put there. The
  static judgement follows what each value may hold: see `Held` in Reach/Value.hs.
  `safety` is that a program that passes never faults.
-/
namespace Arena

/-! ## The language -/

/-- A type variable is a type that nothing is known of. A `data` type is one instance
    of a declared one, so List Int and List a have different numbers. An arrow has
    a number for its marks: its parameter's, and whether it's sealed. -/
inductive Ty
  | int | var (a : Nat) | data (d : Nat) | arr (m : Nat) (a b : Ty)
  deriving DecidableEq

inductive Tm
  | var (i : Nat) | lit (z : Int) | add (a b : Tm)
  /-- What it captures: variables, and arenas. In its body, 0 is its argument, 1 is
      itself, and then there are those. -/
  | lam (caps acaps : List Nat) (body : Tm)
  | app (f a : Tm)
  /-- f @k a: only the call is in the other allocator. -/
  | appAt (k : Nat) (f a : Tm)
  | con (tag : Bool) (a b : Tm)
  | case (e ifT ifF : Tm)
  | lett (e b : Tm)
  /-- @tmp, and the rest of its block. -/
  | arena (b : Tm)
  /-- @tmp, a let, and then a call that can't need the arena, which is freed just
      before it, so that it's a tail call. One let does for any number. -/
  | arenaTail (e f a : Tm)
  /-- A top level, which has nothing of where it's used. -/
  | top (e : Tm)

inductive Val
  | int (z : Int) | loc (l : Nat)

inductive Obj
  | con (tag : Bool) (a b : Val)
  | clo (arenas : List Nat) (env : List Val) (body : Tm)

/-- Each object is in an arena. Arenas are numbered as they're made. -/
structure St where
  objs : List (Nat × Obj)
  next : Nat
  dead : List Nat

def St.alive (s : St) (α : Nat) : Prop := α < s.next ∧ α ∉ s.dead
instance (s : St) (α : Nat) : Decidable (s.alive α) := inferInstanceAs (Decidable (_ ∧ _))

/-- With how many calls and matches it took, which is only for the proof. -/
inductive Res
  | timeout | fault (k : Nat) | ok (s : St) (v : Val) (k : Nat)

def Res.andThen (r : Res) (f : St → Val → Res) : Res :=
  match r with
  | .timeout => .timeout
  | .fault k => .fault k
  | .ok s v k => match f s v with
    | .timeout => .timeout
    | .fault k' => .fault (k + k')
    | .ok s' v' k' => .ok s' v' (k + k')

def Res.tick : Res → Res
  | .timeout => .timeout
  | .fault k => .fault (k + 1)
  | .ok s v k => .ok s v (k + 1)

def alloc (s : St) (α : Nat) (o : Obj) : Res :=
  if s.alive α then .ok { s with objs := s.objs ++ [(α, o)] } (.loc s.objs.length) 0 else .fault 0

def free (s : St) (α : Nat) : St := { s with dead := α :: s.dead }

/-- Any use of an object in a freed arena is a fault, as is a type error. -/
def eval : Nat → St → Nat → List Nat → List Val → Tm → Res
  | 0, _, _, _, _, _ => .timeout
  | j + 1, s, cur, as, env, e => match e with
    | .var i => match env[i]? with
      | some v => .ok s v 0
      | none => .fault 0
    | .lit z => .ok s (.int z) 0
    | .add a b => (eval j s cur as env a).andThen fun s v => (eval j s cur as env b).andThen fun s w =>
        match v, w with
        | .int x, .int y => .ok s (.int (x + y)) 0
        | _, _ => .fault 0
    | .lam caps acaps body =>
        alloc s cur (.clo (acaps.map (as.getD · 0)) (caps.map (env.getD · (.int 0))) body)
    | .app f a => (eval j s cur as env f).andThen fun s vf => (eval j s cur as env a).andThen fun s va =>
        call j s cur vf va
    | .appAt k f a => match as[k]? with
      | none => .fault 0
      | some α => (eval j s cur as env f).andThen fun s vf => (eval j s cur as env a).andThen fun s va =>
          call j s α vf va
    | .con t a b => (eval j s cur as env a).andThen fun s v => (eval j s cur as env b).andThen fun s w =>
        alloc s cur (.con t v w)
    | .case e t f => (eval j s cur as env e).andThen fun s v => match v with
      | .int _ => .fault 0
      | .loc l => match s.objs[l]? with
        | some (α, .con tag x y) => if s.alive α then (eval j s cur as (x :: y :: env) (if tag then t else f)).tick else .fault 0
        | _ => .fault 0
    | .lett e b => (eval j s cur as env e).andThen fun s v => eval j s cur as (v :: env) b
    | .arena b => (eval j { s with next := s.next + 1 } cur (as ++ [s.next]) env b).andThen fun s' v => .ok (free s' s.next) v 0
    | .arenaTail e f a => (eval j { s with next := s.next + 1 } cur (as ++ [s.next]) env e).andThen fun s₁ v =>
        (eval j s₁ cur (as ++ [s.next]) (v :: env) f).andThen fun s₂ vf => (eval j s₂ cur (as ++ [s.next]) (v :: env) a).andThen fun s₃ va =>
          call j (free s₃ s.next) cur vf va
    | .top e => eval j s cur [] [] e
where
  call (j : Nat) (s : St) (cur : Nat) (f a : Val) : Res := match f with
    | .int _ => .fault 0
    | .loc l => match s.objs[l]? with
      | some (α, .clo as env body) => if s.alive α then (eval j s cur as (a :: .loc l :: env) body).tick else .fault 0
      | _ => .fault 0

/-! ## What may be held -/

/-- How something is held: at a type, by a function that captured it at that type
    (heldIn), or by a function that nothing is known of (Nothing). What's of a type
    variable's type is all that's in it, however whoever chose the type holds that
    (`inside`), and `deep` is whether a function captured it. The checker has only the
    variable for all of these. -/
inductive Key
  | at (t : Ty) | deep (t : Ty) | any | inside (deep : Bool) (a : Nat) (k : Key)

def Key.isDeep : Key → Prop
  | .at _ => False
  | .inside d _ _ => d = true
  | _ => True

def Key.enclosed : Key → Key
  | .at t => .deep t
  | .inside _ a k => .inside true a k
  | k => k

theorem Key.enclosed_deep (k : Key) : k.enclosed.isDeep := by cases k <;> simp [Key.enclosed, Key.isDeep]
theorem Key.enclosed_of_deep {k : Key} (h : k.isDeep) : k.enclosed = k := by
  cases k <;> simp_all [Key.enclosed, Key.isDeep]

/-- What's true of a program's types. `E k k'` is that what's held one way could have
    been held another, by whatever gave it: that they're the same type, or that nothing
    is known. `drops m` is what a function whose parameter has that mark doesn't keep,
    and `seals m` is whether it's sealed: that it gives nothing that it holds. -/
structure Sig where
  fields : Nat → Bool → Ty × Ty
  drops : Nat → Key → Prop
  seals : Nat → Prop
  E : Key → Key → Prop
  E_refl : ∀ k, E k k
  E_trans : ∀ {k₁ k₂ k₃}, E k₁ k₂ → E k₂ k₃ → E k₁ k₃
  E_any : ∀ k, E k .any
  E_enclosed : ∀ k, E k k.enclosed
  enclosed_E : ∀ {k k'}, E k k' → E k.enclosed k'

/-- Which arenas a value may need, by how it needs them. -/
abbrev Need := Key → Nat → Prop

/-- What a function's own need says of what it holds, and where it is. -/
def core (τ : Ty) (k : Key) : Prop := k.isDeep ∨ k = .at τ

/-- What a call may give, when all that's known is the function's type: something new,
    something the function has, unless it's sealed, or something of its argument's that it
    can keep. -/
def Gives (S : Sig) (m : Nat) (τ : Ty) (P Q : Need) (cur : Nat) : Need := fun k α =>
  α = cur ∨ (¬ S.seals m ∧ ∃ k', S.E k k' ∧ core τ k' ∧ P k' α) ∨ (∃ k', S.E k k' ∧ ¬ S.drops m k' ∧ Q k' α)

/-- Objects are never changed, even if some are in arenas that have been freed. -/
def Grow (s s' : St) : Prop := ∀ (l : Nat) o, s.objs[l]? = some o → s'.objs[l]? = some o

theorem Grow.refl (s : St) : Grow s s := fun _ _ h => h
theorem Grow.trans {a b c : St} (h : Grow a b) (h' : Grow b c) : Grow a c := fun l o x => h' l o (h l o x)

/-- Only arenas that have been made have been freed. -/
def St.ok (s : St) : Prop := ∀ α ∈ s.dead, α < s.next

/-- What evaluating something does: it leaves the arenas that there were. -/
structure Ext (s s' : St) : Prop where
  objs : Grow s s'
  next : s.next ≤ s'.next
  alive : ∀ α, s.alive α → s'.alive α
  ok : s.ok → s'.ok

theorem Ext.refl (s : St) : Ext s s := ⟨Grow.refl s, Nat.le_refl _, fun _ h => h, id⟩
theorem Ext.trans {a b c : St} (h : Ext a b) (h' : Ext b c) : Ext a c :=
  ⟨h.objs.trans h'.objs, Nat.le_trans h.next h'.next, fun α x => h'.alive α (h.alive α x), h'.ok ∘ h.ok⟩

/-- What type variables stand for: anything at all that keeps to these. -/
structure Interp where
  rel : Nat → Nat → St → Need → Val → Prop
  down : ∀ {a n m s P v}, m ≤ n → rel a n s P v → rel a m s P v
  ext : ∀ {a n s s' P v}, Grow s s' → rel a n s P v → rel a n s' P v
  mono : ∀ {a n s} {P Q : Need} {v}, (∀ k α, P k α → Q k α) → rel a n s P v → rel a n s Q v

/-- A value is of a type, for n more steps, and needs only these arenas. -/
def U (S : Sig) (I : Interp) (n : Nat) (s : St) (P : Need) (τ : Ty) (v : Val) : Prop :=
  match τ with
  | .int => ∃ z, v = .int z
  | .var a => I.rel a n s (fun k => P (.inside false a k)) v
  | .data d => ∃ l α t x y, v = .loc l ∧ s.objs[l]? = some (α, .con t x y) ∧ P (.at (.data d)) α ∧
      ∀ m, (h : m < n) → U S I m s P (S.fields d t).1 x ∧ U S I m s P (S.fields d t).2 y
  | .arr mk a b => ∃ l α as env body, v = .loc l ∧ s.objs[l]? = some (α, .clo as env body) ∧ P (.at (.arr mk a b)) α ∧
      ∀ m, (h : m < n) → ∀ s' cur Q x, Grow s s' → s'.ok → (∀ k α, core (.arr mk a b) k → P k α → s'.alive α) → s'.alive cur →
        (∀ k α, Q k α → s'.alive α) → U S I m s' Q a x →
        ∀ j, match eval j s' cur as (x :: .loc l :: env) body with
          | .timeout => True
          | .fault k => m < k
          | .ok s'' r k => k ≤ m → Ext s' s'' ∧ U S I (m - k) s'' (Gives S mk (.arr mk a b) P Q cur) b r
termination_by (n, τ)
decreasing_by all_goals (simp_wf; first | (apply Prod.Lex.left; omega) | omega)


/-! ## What a value is doesn't depend on more than its type says -/

/-- An Int isn't in memory, and needs nothing. -/
def Has (Z : Key → Prop) (τ : Ty) : Prop := τ = .int ∨ Z (.at τ)

/-- Enough of the ways of holding things to say all that a value of a type may need. -/
structure Closed (S : Sig) (Z : Key → Prop) : Prop where
  data : ∀ d t, Z (.at (.data d)) → Has Z (S.fields d t).1 ∧ Has Z (S.fields d t).2
  arr : ∀ m a b, Z (.at (.arr m a b)) → ∀ k, k.isDeep → Z k
  var : ∀ a, Z (.at (.var a)) → ∀ k, Z (.inside false a k)

theorem Closed.all (S : Sig) : Closed S (fun _ => True) := ⟨fun _ _ _ => ⟨.inr trivial, .inr trivial⟩, fun _ _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩

theorem Gives.mono {S : Sig} {m τ P P' Q cur} (h : ∀ k α, core τ k → P k α → P' k α) :
    ∀ k α, Gives S m τ P Q cur k α → Gives S m τ P' Q cur k α := by
  rintro k α (h1 | ⟨hs, k', e, c, p⟩ | h3)
  · exact .inl h1
  · exact .inr (.inl ⟨hs, k', e, c, h _ _ c p⟩)
  · exact .inr (.inr h3)

/-- Later on, for fewer steps, and with any need that covers what its type can say. -/
theorem U.conv {S : Sig} {I : Interp} : ∀ n, ∀ {m s s' Z P P' τ v}, m ≤ n → Grow s s' → Closed S Z → Has Z τ →
    (∀ k α, Z k → P k α → P' k α) → U S I n s P τ v → U S I m s' P' τ v := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro m s s' Z P P' τ v hm hs hZ hτ hP h
    rcases hτ with rfl | hτ
    · rw [U] at h ⊢; exact h
    cases τ with
    | int => rw [U] at h ⊢; exact h
    | var a =>
      rw [U] at h ⊢
      exact I.mono (fun k α => hP _ α (hZ.var a hτ k)) (I.ext hs (I.down hm h))
    | data d =>
      rw [U] at h ⊢
      obtain ⟨l, α, t, x, y, rfl, ho, hp, hf⟩ := h
      refine ⟨l, α, t, x, y, rfl, hs _ _ ho, hP _ _ hτ hp, fun i hi => ?_⟩
      have := hf i (by omega)
      exact ⟨ih i (by omega) (Nat.le_refl _) hs hZ (hZ.data d t hτ).1 hP this.1,
             ih i (by omega) (Nat.le_refl _) hs hZ (hZ.data d t hτ).2 hP this.2⟩
    | arr mk a b =>
      rw [U] at h ⊢
      obtain ⟨l, α, as, env, body, rfl, ho, hp, hf⟩ := h
      have hc : ∀ k α, core (.arr mk a b) k → P k α → P' k α := by
        rintro k α (hk | rfl) p
        · exact hP _ _ (hZ.arr _ _ _ hτ k hk) p
        · exact hP _ _ hτ p
      refine ⟨l, α, as, env, body, rfl, hs _ _ ho, hP _ _ hτ hp, ?_⟩
      intro i hi s₁ cur Q x he hok hal hcur hQ hx j
      have := hf i (by omega) s₁ cur Q x (hs.trans he) hok (fun k α c p => hal k α c (hc k α c p)) hcur hQ hx j
      revert this
      cases eval j s₁ cur as (x :: .loc l :: env) body with
      | timeout => exact id
      | fault k => exact id
      | ok s₂ r k =>
        intro this hk
        exact ⟨(this hk).1, ih _ (by omega) (Nat.le_refl _) (Grow.refl _) (Closed.all S) (.inr trivial)
          (fun k α _ => Gives.mono hc k α) (this hk).2⟩

theorem U.mono {S I n m s s' P P' τ v} (hm : m ≤ n) (hs : Grow s s') (hP : ∀ k α, P k α → P' k α)
    (h : U S I n s P τ v) : U S I m s' P' τ v :=
  U.conv n hm hs (Closed.all S) (.inr trivial) (fun k α _ => hP k α) h

/-! ## The checker's judgement -/

/-- Where something held came from: the allocator in use, one of the block's own, or,
    in a function, its argument or what it captured. -/
inductive Root
  | cur | arena (k : Nat) | arg | cap

/-- What an expression may hold: how, how it was held where it came from (heldAs), and
    from where. -/
abbrev Held := Key → Key → Root → Prop

/-- What the checker goes by, which has to allow for all that's true (`Fits`). It's
    checked with type variables in it, once, and what's true is another thing at each
    of the types that they stand for. `could` is couldBe. -/
structure Rules where
  fields : Nat → Bool → Ty × Ty
  could : Key → Key → Prop
  /-- What a function that's called is relied on not to keep, -/
  relied : Nat → Key → Prop
  /-- and what one that's defined is made not to. -/
  promised : Nat → Key → Prop
  /-- Whether one that's called is relied on to be sealed, -/
  trusted : Nat → Prop
  /-- and whether one that's defined is made to be. -/
  sealed : Nat → Prop

structure Fits (R : Rules) (S : Sig) : Prop where
  fields : R.fields = S.fields
  could : ∀ {k k'}, S.E k k' → R.could k k'
  relied : ∀ {m k}, R.relied m k → S.drops m k
  promised : ∀ {m k}, S.drops m k → R.promised m k
  trusted : ∀ {m}, R.trusted m → S.seals m
  sealed : ∀ {m}, S.seals m → R.sealed m

/-! What type variables stand for: `θ`, and with it each `data` type is another. -/

def Ty.inst (θ : Nat → Ty) (D : Nat → Nat) : Ty → Ty
  | .int => .int
  | .var a => θ a
  | .data d => .data (D d)
  | .arr m a b => .arr m (a.inst θ D) (b.inst θ D)

def Key.inst (θ : Nat → Ty) (D : Nat → Nat) : Key → Key
  | .at t => .at (t.inst θ D)
  | .deep t => .deep (t.inst θ D)
  | .any => .any
  | .inside d _ k => if d then k.enclosed else k

theorem Key.inst_enclosed {θ D} (k : Key) : k.enclosed.inst θ D = (k.inst θ D).enclosed := by
  cases k with
  | inside d a k => cases d with
    | false => rfl
    | true => exact (Key.enclosed_of_deep k.enclosed_deep).symm
  | _ => rfl

theorem Key.inst_deep {θ D} {k : Key} (h : k.isDeep) : (k.inst θ D).isDeep := by
  rw [← Key.enclosed_of_deep h, Key.inst_enclosed]; exact Key.enclosed_deep _

/-- What's true of the types with variables in them, when they stand for these. -/
def Sig.pull (S : Sig) (θ : Nat → Ty) (D : Nat → Nat) (fields : Nat → Bool → Ty × Ty) : Sig where
  fields := fields
  drops m k := S.drops m (k.inst θ D)
  seals := S.seals
  E k k' := S.E (k.inst θ D) (k'.inst θ D)
  E_refl _ := S.E_refl _
  E_trans := S.E_trans
  E_any _ := S.E_any _
  E_enclosed k := by rw [Key.inst_enclosed]; exact S.E_enclosed _
  enclosed_E h := by rw [Key.inst_enclosed]; exact S.enclosed_E h

def Instance (S : Sig) (θ : Nat → Ty) (D : Nat → Nat) (fields : Nat → Bool → Ty × Ty) : Prop :=
  ∀ d t, S.fields (D d) t = ((fields d t).1.inst θ D, (fields d t).2.inst θ D)

/-- A call to a function that only its type is known of. -/
def Held.gives (R : Rules) (m : Nat) (τ : Ty) (F X : Held) (at' : Root) : Held := fun k s r =>
  (s = .any ∧ r = at') ∨ (¬ R.trusted m ∧ ∃ k', R.could k k' ∧ core τ k' ∧ F k' s r) ∨ (∃ k', R.could k k' ∧ ¬ R.relied m k' ∧ X k' s r)

abbrev Ctx := List (Ty × Held)

/-- A lambda: itself, the arenas it uses, and what the variables it captures hold. -/
def Held.lam (Γ : Ctx) (τ : Ty) (caps acaps : List Nat) : Held := fun k s r =>
  (k = .at τ ∧ s = .any ∧ r = .cur) ∨ (k = .any ∧ s = .any ∧ ∃ i ∈ acaps, r = .arena i) ∨
  (∃ i ∈ caps, ∃ τ' H, Γ[i]? = some (τ', H) ∧ ∃ k', k = k'.enclosed ∧ H k' s r)

/-- What the checker follows. It may take more to be held than there is (`sub`), as it
    does where `couldBe` allows for types that turn out to be different. -/
inductive Checks : Sig → Rules → Ctx → Nat → Tm → Ty → Held → Prop
  | var {S R Γ n i τ H} : Γ[i]? = some (τ, H) → Checks S R Γ n (.var i) τ H
  | lit {S R Γ n z} : Checks S R Γ n (.lit z) .int (fun _ _ _ => False)
  | add {S R Γ n a b H H'} : Checks S R Γ n a .int H → Checks S R Γ n b .int H' → Checks S R Γ n (.add a b) .int (fun _ _ _ => False)
  | lam {S R Γ n caps acaps body m a b} {Δ : List Ty} {H} :
      Δ.length = caps.length →
      (∀ (j i : Nat) (τ : Ty) , caps[j]? = some i → Δ[j]? = some τ → ∃ H, Γ[i]? = some (τ, H)) →
      (∀ i ∈ acaps, i < n) →
      Checks S R ((a, fun k s r => r = .arg ∧ s = k) :: (.arr m a b, fun _ _ r => r = .cap) :: Δ.map (·, fun _ _ r => r = .cap))
        acaps.length body b H →
      -- What its parameter's mark promises.
      (∀ k s, H k s .arg → ¬ R.promised m s) →
      -- What it gives is new, or from what it's given: `checkSealed`.
      (R.sealed m → ∀ k s r, H k s r → r = .cur ∨ r = .arg) →
      Checks S R Γ n (.lam caps acaps body) (.arr m a b) (Held.lam Γ (.arr m a b) caps acaps)
  | app {S R Γ n f x m a b F X} : Checks S R Γ n f (.arr m a b) F → Checks S R Γ n x a X →
      Checks S R Γ n (.app f x) b (Held.gives R m (.arr m a b) F X .cur)
  | appAt {S R Γ n k f x m a b F X} : k < n → Checks S R Γ n f (.arr m a b) F → Checks S R Γ n x a X →
      Checks S R Γ n (.appAt k f x) b (Held.gives R m (.arr m a b) F X (.arena k))
  | con {S R Γ n t a b d H H'} : Checks S R Γ n a (R.fields d t).1 H → Checks S R Γ n b (R.fields d t).2 H' →
      Checks S R Γ n (.con t a b) (.data d) (fun k s r => H k s r ∨ H' k s r ∨ (k = .at (.data d) ∧ s = .any ∧ r = .cur))
  | case {S R Γ n e t f d H τ H'} : Checks S R Γ n e (.data d) H →
      Checks S R (((R.fields d true).1, H) :: ((R.fields d true).2, H) :: Γ) n t τ H' →
      Checks S R (((R.fields d false).1, H) :: ((R.fields d false).2, H) :: Γ) n f τ H' →
      Checks S R Γ n (.case e t f) τ H'
  | lett {S R Γ n e b τ H τ' H'} : Checks S R Γ n e τ H → Checks S R ((τ, H) :: Γ) n b τ' H' → Checks S R Γ n (.lett e b) τ' H'
  /-- What a block gives can't need what's in its arena. -/
  | arena {S R Γ n b τ H} : Checks S R Γ (n + 1) b τ H → (∀ k s, ¬ H k s (.arena n)) → Checks S R Γ n (.arena b) τ H
  /-- What the call reaches (reachedByCall) can't be there either. -/
  | arenaTail {S R Γ n e f x τ H m a b F X} : Checks S R Γ (n + 1) e τ H → Checks S R ((τ, H) :: Γ) (n + 1) f (.arr m a b) F →
      Checks S R ((τ, H) :: Γ) (n + 1) x a X → (∀ k s, ¬ F k s (.arena n)) → (∀ k s, ¬ X k s (.arena n)) →
      Checks S R Γ n (.arenaTail e f x) b (Held.gives R m (.arr m a b) F X .cur)
  | sub {S R Γ n e τ H H'} : Checks S R Γ n e τ H → (∀ k s r, H k s r → H' k s r) → Checks S R Γ n e τ H'
  /-- Only what a value's type can have in it: `only (direct (partsOf t))`, unless it
      could have a function. -/
  | only {S R Γ n e τ H Z} : Checks S R Γ n e τ H → Closed S Z → Has Z τ → Checks S R Γ n e τ (fun k s r => Z k ∧ H k s r)
  /-- A top level's use, at some types. It's checked once, by rules that fit whatever
      its type variables stand for. -/
  | top {S R R' Γ n e τ H θ D} : Instance S θ D R'.fields → Fits R' (S.pull θ D R'.fields) →
      Checks (S.pull θ D R'.fields) R' [] 0 e τ H →
      Checks S R Γ n (.top e) (τ.inst θ D)
        (fun k s r => r = .cur ∧ ∃ k' s', k = k'.inst θ D ∧ s = s'.inst θ D ∧ H k' s' .cur)

/-! ## Soundness -/

/-- What an outcome has to be: not a fault within n steps, and otherwise A. -/
def Post (n : Nat) (s : St) (A : Nat → St → Val → Prop) : Res → Prop
  | .timeout => True
  | .fault k => n < k
  | .ok s' v k => k ≤ n → Ext s s' ∧ A (n - k) s' v

theorem Post.andThen {n s A B r f} (h : Post n s A r)
    (h' : ∀ m s' v, m ≤ n → Ext s s' → A m s' v → Post m s' B (f s' v)) : Post n s B (Res.andThen r f) := by
  cases r with
  | timeout => trivial
  | fault k => exact h
  | ok s' v k =>
    simp only [Res.andThen]
    by_cases hk : k ≤ n
    · have h1 := h hk
      have h2 := h' (n - k) s' v (by omega) h1.1 h1.2
      revert h2
      cases f s' v with
      | timeout => exact id
      | fault k' => simp only [Post]; omega
      | ok s'' v' k' =>
        intro h2 hk'
        have h3 := h2 (by omega)
        exact ⟨h1.1.trans h3.1, by rw [show n - (k + k') = n - k - k' by omega]; exact h3.2⟩
    · cases f s' v with
      | timeout => trivial
      | fault k' => simp only [Post]; omega
      | ok s'' v' k' => intro; omega

theorem Post.tick {n s A r} (h : ∀ m, m < n → Post m s A r) (h0 : r ≠ .timeout → True) : Post n s A r.tick := by
  cases r with
  | timeout => trivial
  | fault k =>
    simp only [Res.tick, Post]
    cases n with
    | zero => omega
    | succ n => have := h n (by omega); simp only [Post] at this; omega
  | ok s' v k =>
    simp only [Res.tick, Post]
    intro hk
    cases n with
    | zero => omega
    | succ n =>
      have := h n (by omega) (by omega)
      rw [show n + 1 - (k + 1) = n - k by omega]; exact this

/-- The same, saying nothing of how the state it ends in is related to the first. -/
def Out (n : Nat) (A : Nat → St → Val → Prop) : Res → Prop
  | .timeout => True
  | .fault k => n < k
  | .ok s' v k => k ≤ n → A (n - k) s' v

theorem Post.out {n s A r} (h : Post n s A r) : Out n (fun m s' v => Ext s s' ∧ A m s' v) r := by
  cases r <;> exact h

theorem Out.post {n s A r} (h : Out n (fun m s' v => Ext s s' ∧ A m s' v) r) : Post n s A r := by
  cases r <;> exact h

theorem Out.andThen {n A B r f} (h : Out n A r) (h' : ∀ m s' v, m ≤ n → A m s' v → Out m B (f s' v)) :
    Out n B (Res.andThen r f) := by
  cases r with
  | timeout => trivial
  | fault k => exact h
  | ok s' v k =>
    simp only [Res.andThen]
    by_cases hk : k ≤ n
    · have h2 := h' (n - k) s' v (by omega) (h hk)
      revert h2
      cases f s' v with
      | timeout => exact id
      | fault k' => simp only [Out]; omega
      | ok s'' v' k' =>
        intro h2 hk'
        have h3 := h2 (by omega)
        rw [show n - (k + k') = n - k - k' by omega]; exact h3
    · cases f s' v with
      | timeout => trivial
      | fault k' => simp only [Out]; omega
      | ok s'' v' k' => intro; omega

theorem Out.imp {n A B r} (h : Out n A r) (h' : ∀ m s' v, A m s' v → B m s' v) : Out n B r := by
  cases r with
  | timeout => trivial
  | fault k => exact h
  | ok s' v k => exact fun hk => h' _ _ _ (h hk)

theorem Post.imp {n s A B r} (h : Post n s A r) (h' : ∀ m s' v, A m s' v → B m s' v) : Post n s B r := by
  cases r with
  | timeout => trivial
  | fault k => exact h
  | ok s' v k => exact fun hk => ⟨(h hk).1, h' _ _ _ (h hk).2⟩

/-- Which arenas each root is. -/
abbrev Roots := Root → Need

def need (S : Sig) (ρ : Roots) (H : Held) : Need := fun k α => ∃ s r, H k s r ∧ S.E k s ∧ ρ r s α

structure Inv (s : St) (ρ : Roots) (cur : Nat) (as : List Nat) (n : Nat) : Prop where
  len : as.length = n
  cur : ρ .cur .any cur
  arenas : ∀ (i α : Nat), as[i]? = some α → ρ (.arena i) .any α
  alive : ∀ r k α, ρ r k α → s.alive α
  ok : s.ok

theorem Inv.ext {s s' ρ cur as n} (h : Inv s ρ cur as n) (e : Ext s s') : Inv s' ρ cur as n :=
  ⟨h.len, h.cur, h.arenas, fun r k α x => e.alive α (h.alive r k α x), e.ok h.ok⟩

def EnvOk (S : Sig) (I : Interp) (n : Nat) (s : St) (ρ : Roots) (Γ : Ctx) (env : List Val) : Prop :=
  ∀ (i : Nat) τ H, Γ[i]? = some (τ, H) → ∃ v, env[i]? = some v ∧ U S I n s (need S ρ H) τ v

theorem EnvOk.mono {S I n m s s' ρ Γ env} (h : EnvOk S I n s ρ Γ env) (hm : m ≤ n) (e : Grow s s') : EnvOk S I m s' ρ Γ env :=
  fun i τ H x => let ⟨v, a, b⟩ := h i τ H x; ⟨v, a, b.mono hm e (fun _ _ => id)⟩

theorem EnvOk.cons {S I n s ρ Γ env τ H v} (h : EnvOk S I n s ρ Γ env) (hv : U S I n s (need S ρ H) τ v) :
    EnvOk S I n s ρ ((τ, H) :: Γ) (v :: env) := by
  intro i τ' H' x
  cases i with
  | zero => simp at x; obtain ⟨rfl, rfl⟩ := x; exact ⟨v, rfl, hv⟩
  | succ i => simpa using h i τ' H' (by simpa using x)

theorem ext_alloc {s : St} {α o} : Ext s { s with objs := s.objs ++ [(α, o)] } := by
  refine ⟨fun l o' h => ?_, Nat.le_refl _, fun _ h => h, id⟩
  have : l < s.objs.length := by
    rcases Nat.lt_or_ge l s.objs.length with h' | h'
    · exact h'
    · rw [List.getElem?_eq_none h'] at h; cases h
  simp [List.getElem?_append_left this, h]

/-- A call to something that's of a function's type. -/
theorem call_ok {S I n s τf m a b P Q f x cur j} (hτ : τf = .arr m a b) (hf : U S I n s P τf f) (hx : U S I n s Q a x)
    (hP : ∀ k α, P k α → s.alive α) (hQ : ∀ k α, Q k α → s.alive α) (hc : s.alive cur) (hok : s.ok) :
    Post n s (fun i s' v => U S I i s' (Gives S m τf P Q cur) b v) (eval.call j s cur f x) := by
  subst hτ
  rw [U] at hf
  obtain ⟨l, α, as, env, body, rfl, ho, hp, hf⟩ := hf
  simp only [eval.call, ho, hP _ _ hp, ite_true]
  apply Post.tick _ (fun _ => trivial)
  intro i hi
  have := hf i hi s cur Q x (Grow.refl _) hok (fun k α _ => hP k α) hc hQ (hx.mono (by omega) (Grow.refl _) (fun _ _ => id)) j
  revert this
  cases eval j s cur as (x :: .loc l :: env) body <;> exact id

theorem gives_need {S : Sig} {R : Rules} {m τ ρ F X r α'} (hR : Fits R S) (h : ρ r .any α') :
    ∀ k α, Gives S m τ (need S ρ F) (need S ρ X) α' k α → need S ρ (Held.gives R m τ F X r) k α := by
  rintro k α (rfl | ⟨hs, k', e, c, s, r', hF, e', hr⟩ | ⟨k', e, c, s, r', hX, e', hr⟩)
  · exact ⟨.any, r, .inl ⟨rfl, rfl⟩, S.E_any k, h⟩
  · exact ⟨s, r', .inr (.inl ⟨fun h => hs (hR.trusted h), k', hR.could e, c, hF⟩), S.E_trans e e', hr⟩
  · exact ⟨s, r', .inr (.inr ⟨k', hR.could e, fun h => c (hR.relied h), hX⟩), S.E_trans e e', hr⟩

theorem need_alive {S s ρ cur as n H} (h : Inv s ρ cur as n) : ∀ k α, need S ρ H k α → s.alive α :=
  fun _ _ ⟨_, _, _, _, x⟩ => h.alive _ _ _ x

/-- A lambda is what its type says, if its body is. -/
theorem lam_ok {S I Γ n caps acaps body m a b} {Δ : List Ty} {H : Held}
    (hlen : Δ.length = caps.length)
    (hcaps : ∀ (j i : Nat) (τ : Ty), caps[j]? = some i → Δ[j]? = some τ → ∃ H, Γ[i]? = some (τ, H))
    (hacaps : ∀ i ∈ acaps, i < n)
    (hview : ∀ k s, H k s .arg → ¬ S.drops m s)
    (hseal : S.seals m → ∀ k s r, H k s r → r = .cur ∨ r = .arg)
    (ih : ∀ {n' s cur as env ρ}, Inv s ρ cur as acaps.length →
      EnvOk S I n' s ρ ((a, fun k s r => r = .arg ∧ s = k) :: (.arr m a b, fun _ _ r => r = .cap) :: Δ.map (·, fun _ _ r => r = .cap)) env →
      ∀ j, Post n' s (fun m s' v => U S I m s' (need S ρ H) b v) (eval j s cur as env body))
    {N s s' cur as env ρ l} (hi : Inv s ρ cur as n) (he : EnvOk S I N s ρ Γ env) (hs : Grow s s')
    (ho : s'.objs[l]? = some (cur, .clo (acaps.map (as.getD · 0)) (caps.map (env.getD · (.int 0))) body)) :
    ∀ i, i ≤ N → U S I i s' (need S ρ (Held.lam Γ (.arr m a b) caps acaps)) (.arr m a b) (.loc l) := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i self =>
    intro hiN
    rw [U]
    refine ⟨l, cur, _, _, body, rfl, ho, ⟨.any, .cur, .inl ⟨rfl, rfl, rfl⟩, S.E_any _, hi.cur⟩, ?_⟩
    intro i' hi' s₁ cur₁ Q x he₁ hok hal hcur hQ hx j
    let P := need S ρ (Held.lam Γ (.arr m a b) caps acaps)
    let ρ' : Roots := fun r k α => match r with
      | .cur => k = .any ∧ α = cur₁
      | .arena j => k = .any ∧ (acaps.map (as.getD · 0))[j]? = some α
      | .arg => Q k α
      | .cap => core (.arr m a b) k ∧ P k α
    have harena : ∀ (j α : Nat), (acaps.map (as.getD · 0))[j]? = some α → P .any α := by
      intro j α h
      simp only [List.getElem?_map, Option.map_eq_some_iff] at h
      obtain ⟨i₀, h₀, rfl⟩ := h
      have hm := List.mem_of_getElem? h₀
      have hlt : i₀ < as.length := by rw [hi.len]; exact hacaps _ hm
      refine ⟨.any, .arena i₀, .inr (.inl ⟨rfl, rfl, i₀, hm, rfl⟩), S.E_any _, hi.arenas _ _ ?_⟩
      simp [List.getD, List.getElem?_eq_getElem hlt]
    have hinv : Inv s₁ ρ' cur₁ (acaps.map (as.getD · 0)) acaps.length := by
      refine ⟨by simp, ⟨rfl, rfl⟩, fun i α h => ⟨rfl, h⟩, ?_, hok⟩
      rintro (_ | j | _ | _) k α h
      · exact h.2 ▸ hcur
      · exact hal .any α (.inl trivial) (harena _ _ h.2)
      · exact hQ _ _ h
      · exact hal _ _ h.1 h.2
    have henv : EnvOk S I i' s₁ ρ' ((a, fun k s r => r = .arg ∧ s = k) :: (.arr m a b, fun _ _ r => r = .cap) :: Δ.map (·, fun _ _ r => r = .cap))
        (x :: .loc l :: caps.map (env.getD · (.int 0))) := by
      apply EnvOk.cons _ (hx.mono (Nat.le_refl _) (Grow.refl _) (fun k α h => ⟨k, .arg, ⟨rfl, rfl⟩, S.E_refl k, h⟩))
      apply EnvOk.cons
      · intro j' τ' H' h
        simp only [List.getElem?_map, Option.map_eq_some_iff] at h
        obtain ⟨τ₀, h₀, heq⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hj : j' < caps.length := by
          rw [← hlen]
          rcases Nat.lt_or_ge j' Δ.length with h | h
          · exact h
          · rw [List.getElem?_eq_none h] at h₀; cases h₀
        have hc : caps[j']? = some caps[j'] := List.getElem?_eq_getElem hj
        obtain ⟨H₀, hΓ⟩ := hcaps j' _ _ hc h₀
        obtain ⟨v, hv, hu⟩ := he _ _ _ hΓ
        refine ⟨v, by simp [hj, List.getD, hv], ?_⟩
        refine hu.mono (by omega) (hs.trans he₁) ?_
        rintro k α ⟨s₀, r₀, hH, e, hr⟩
        exact ⟨k.enclosed, .cap, rfl, S.E_enclosed k, .inl k.enclosed_deep, s₀, r₀,
          .inr (.inr ⟨caps[j'], List.getElem_mem hj, τ₀, H₀, hΓ, k, rfl, hH⟩), S.enclosed_E e, hr⟩
      · refine U.conv (Z := core (.arr m a b)) i' (Nat.le_refl _) he₁ ⟨?_, ?_, ?_⟩ (.inr (.inr rfl)) ?_ (self i' hi' (by omega))
        · rintro d t (h | h) <;> cases h
        · intro _ _ _ _ k hk; exact .inl hk
        · rintro a (h | h) <;> cases h
        · intro k α c p; exact ⟨k, .cap, rfl, S.E_refl k, c, p⟩
    have hbody := ih hinv henv j
    have unsealed : ∀ {k s r}, r ≠ .cur → r ≠ .arg → H k s r → ¬ S.seals m :=
      fun h₁ h₂ hH hs => (hseal hs _ _ _ hH).elim h₁ h₂
    have hgives : ∀ k α, need S ρ' H k α → Gives S m (.arr m a b) P Q cur₁ k α := by
      rintro k α ⟨s₀, r₀, hH, e, hr⟩
      cases r₀ with
      | cur => exact .inl hr.2
      | arena j => obtain ⟨rfl, h⟩ := hr; exact .inr (.inl ⟨unsealed (by simp) (by simp) hH, .any, S.E_any k, .inl trivial, harena _ _ h⟩)
      | arg => exact .inr (.inr ⟨s₀, e, hview _ _ hH, hr⟩)
      | cap => exact .inr (.inl ⟨unsealed (by simp) (by simp) hH, s₀, e, hr.1, hr.2⟩)
    revert hbody
    cases eval j s₁ cur₁ (acaps.map (as.getD · 0)) (x :: .loc l :: caps.map (env.getD · (.int 0))) body with
    | timeout => exact id
    | fault k => exact id
    | ok s₂ r k =>
      intro h hk
      exact ⟨(h hk).1, (h hk).2.mono (Nat.le_refl _) (Grow.refl _) hgives⟩

/-- A block's own arena, as the last of those in scope. -/
def Roots.push (ρ : Roots) (n α₀ : Nat) : Roots := fun r k α => ρ r k α ∨ (r = .arena n ∧ k = .any ∧ α = α₀)

theorem ext_push {s : St} : Ext s { s with next := s.next + 1 } :=
  ⟨Grow.refl s, Nat.le_succ _, fun _ h => ⟨Nat.lt_succ_of_lt h.1, h.2⟩, fun h α x => Nat.lt_succ_of_lt (h α x)⟩

theorem Inv.push {s ρ cur as n} (hi : Inv s ρ cur as n) :
    Inv { s with next := s.next + 1 } (ρ.push n s.next) cur (as ++ [s.next]) (n + 1) := by
  refine ⟨by simp [hi.len], .inl hi.cur, fun i α h => ?_, ?_, ext_push.ok hi.ok⟩
  · rcases Nat.lt_or_ge i as.length with h' | h'
    · rw [List.getElem?_append_left h'] at h; exact .inl (hi.arenas _ _ h)
    · rw [List.getElem?_append_right h'] at h
      cases hk : i - as.length with
      | zero =>
        rw [hk] at h; simp at h
        have : i = n := by have := hi.len; omega
        exact .inr ⟨by rw [this], rfl, h.symm⟩
      | succ k => rw [hk] at h; simp at h
  · rintro r k α (h | ⟨_, _, rfl⟩)
    · exact ext_push.alive _ (hi.alive _ _ _ h)
    · exact ⟨Nat.lt_succ_self _, fun h => Nat.lt_irrefl _ (hi.ok _ h)⟩

theorem EnvOk.push {S I N s ρ Γ env n} (he : EnvOk S I N s ρ Γ env) :
    EnvOk S I N { s with next := s.next + 1 } (ρ.push n s.next) Γ env := fun i τ H h =>
  let ⟨v, a, b⟩ := he i τ H h
  ⟨v, a, b.mono (Nat.le_refl _) ext_push.objs (fun _ _ ⟨s, r, h, e, x⟩ => ⟨s, r, h, e, .inl x⟩)⟩

/-- Freeing it is nothing to whatever was there before. -/
theorem ext_free {s s₁ : St} (h : Ext { s with next := s.next + 1 } s₁) : Ext s (free s₁ s.next) := by
  refine ⟨h.objs, Nat.le_trans (Nat.le_succ _) h.next, fun α hα => ?_, fun hs α hα => ?_⟩
  · have h1 := h.alive α (ext_push.alive α hα)
    refine ⟨h1.1, ?_⟩
    simp only [free, List.mem_cons, not_or]
    exact ⟨by have := hα.1; omega, h1.2⟩
  · simp only [free, List.mem_cons] at hα
    rcases hα with rfl | hα
    · exact h.next
    · exact h.ok (ext_push.ok hs) α hα

theorem U.pop {S I N s α₀ ρ n H τ v} (h : U S I N s (need S (Roots.push ρ n α₀) H) τ v) (hno : ∀ k s, ¬ H k s (.arena n)) :
    U S I N (free s α₀) (need S ρ H) τ v := by
  refine h.mono (s := s) (Nat.le_refl _) (fun _ _ h => h) ?_
  rintro k α ⟨s', r, hH, e, x | ⟨rfl, _, _⟩⟩
  · exact ⟨s', r, hH, e, x⟩
  · exact absurd hH (hno _ _)

/-- What a type variable stands for, as what it's an instance of sees it. -/
def Interp.pull (S : Sig) (I : Interp) (θ : Nat → Ty) : Interp where
  rel a n s P v := U S I n s P (θ a) v
  down hm h := h.mono hm (Grow.refl _) (fun _ _ => id)
  ext hs h := h.mono (Nat.le_refl _) hs (fun _ _ => id)
  mono hP h := h.mono (Nat.le_refl _) (Grow.refl _) hP

/-- A value is of a type with variables in it just when it's of the type that it is
    where they're known. -/
theorem U.inst {S I θ D fs} (hf : Instance S θ D fs) : ∀ n, ∀ τ s P P' v,
    ((∀ k α, P k α → P' (k.inst θ D) α) → U (S.pull θ D fs) (I.pull S θ) n s P τ v → U S I n s P' (τ.inst θ D) v) ∧
    ((∀ k α, P' (k.inst θ D) α → P k α) → U S I n s P' (τ.inst θ D) v → U (S.pull θ D fs) (I.pull S θ) n s P τ v) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro τ s P P' v
    cases τ with
    | int => simp only [Ty.inst, U]; exact ⟨fun _ => id, fun _ => id⟩
    | var a =>
      rw [U.eq_def (S.pull θ D fs)]
      exact ⟨fun hP h => U.mono (Nat.le_refl _) (Grow.refl _) (fun k α x => hP (.inside false a k) α x) h,
             fun hP h => U.mono (Nat.le_refl _) (Grow.refl _) (fun k α x => hP (.inside false a k) α x) h⟩
    | data d =>
      simp only [Ty.inst]
      rw [U, U]
      constructor
      · rintro hP ⟨l, α, t, x, y, rfl, ho, hp, h⟩
        refine ⟨l, α, t, x, y, rfl, ho, hP _ _ hp, fun m hm => ?_⟩
        rw [hf d t]
        exact ⟨(ih m hm _ _ _ _ _).1 hP (h m hm).1, (ih m hm _ _ _ _ _).1 hP (h m hm).2⟩
      · rintro hP ⟨l, α, t, x, y, rfl, ho, hp, h⟩
        refine ⟨l, α, t, x, y, rfl, ho, hP (.at (.data d)) _ hp, fun m hm => ?_⟩
        rw [hf d t] at h
        exact ⟨(ih m hm _ _ _ _ _).2 hP (h m hm).1, (ih m hm _ _ _ _ _).2 hP (h m hm).2⟩
    | arr mk a b =>
      simp only [Ty.inst]
      rw [U, U]
      constructor
      · rintro hP ⟨l, α, as, env, body, rfl, ho, hp, h⟩
        refine ⟨l, α, as, env, body, rfl, ho, hP _ _ hp, ?_⟩
        intro m hm s' cur Q x hs hok hal hcur hQ hx j
        have := h m hm s' cur (fun k => Q (k.inst θ D)) x hs hok
          (fun k α c p => hal _ α (c.imp Key.inst_deep (fun h => by rw [h]; rfl)) (hP k α p)) hcur
          (fun k α q => hQ _ α q) ((ih m hm _ _ _ _ _).2 (fun _ _ => id) hx) j
        revert this
        cases eval j s' cur as (x :: .loc l :: env) body with
        | timeout => exact id
        | fault k => exact id
        | ok s'' r k =>
          intro h hk
          refine ⟨(h hk).1, (ih _ (by omega) _ _ _ _ _).1 ?_ (h hk).2⟩
          rintro k' α (g | ⟨hs, k₁, e, c, p⟩ | ⟨k₁, e, c, q⟩)
          · exact .inl g
          · exact .inr (.inl ⟨hs, _, e, c.imp Key.inst_deep (fun h => by rw [h]; rfl), hP _ _ p⟩)
          · exact .inr (.inr ⟨_, e, c, q⟩)
      · rintro hP ⟨l, α, as, env, body, rfl, ho, hp, h⟩
        -- Whatever a function has, there's some way of holding it here too.
        have back : ∀ κ, core (.arr mk (a.inst θ D) (b.inst θ D)) κ → ∃ k, k.inst θ D = κ ∧ core (.arr mk a b) k := by
          rintro κ (hd | rfl)
          · exact ⟨.inside true 0 κ, by simp [Key.inst, Key.enclosed_of_deep hd], .inl rfl⟩
          · exact ⟨.at (.arr mk a b), rfl, .inr rfl⟩
        refine ⟨l, α, as, env, body, rfl, ho, hP (.at (.arr mk a b)) _ hp, ?_⟩
        intro m hm s' cur Q x hs hok hal hcur hQ hx j
        have := h m hm s' cur (fun κ α => ∃ k, k.inst θ D = κ ∧ Q k α) x hs hok
          (fun κ α c p => by obtain ⟨k, rfl, c'⟩ := back κ c; exact hal k α c' (hP k α p)) hcur
          (fun κ α ⟨k, _, q⟩ => hQ k α q) ((ih m hm _ _ _ _ _).1 (fun k α q => ⟨k, rfl, q⟩) hx) j
        revert this
        cases eval j s' cur as (x :: .loc l :: env) body with
        | timeout => exact id
        | fault k => exact id
        | ok s'' r k =>
          intro h hk
          refine ⟨(h hk).1, (ih _ (by omega) _ _ _ _ _).2 ?_ (h hk).2⟩
          rintro k' α (g | ⟨hs, κ, e, c, p⟩ | ⟨κ, e, c, k₁, rfl, q⟩)
          · exact .inl g
          · obtain ⟨k₁, rfl, c'⟩ := back κ c
            exact .inr (.inl ⟨hs, k₁, e, c', hP _ _ p⟩)
          · exact .inr (.inr ⟨k₁, e, c, q⟩)

theorem sound {S R Γ n e τ H} (h : Checks S R Γ n e τ H) : Fits R S → ∀ {I N s cur as env ρ}, Inv s ρ cur as n → EnvOk S I N s ρ Γ env →
    ∀ j, Post N s (fun m s' v => U S I m s' (need S ρ H) τ v) (eval j s cur as env e) := by
  induction h with
  | var hv =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      obtain ⟨v, h1, h2⟩ := he _ _ _ hv
      simp only [eval, h1]
      exact fun _ => ⟨Ext.refl _, by simpa using h2⟩
  | lit =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j => simp only [eval]; exact fun _ => ⟨Ext.refl _, by simp only [U]; exact ⟨_, rfl⟩⟩
  | add _ _ iha ihb =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      refine (iha hR hi he j).andThen fun m s₁ v hm e₁ hv => (ihb hR (hi.ext e₁) (he.mono hm e₁.objs) j).andThen fun m' s₂ w hm' e₂ hw => ?_
      simp only [U] at hv hw
      obtain ⟨x, rfl⟩ := hv
      obtain ⟨y, rfl⟩ := hw
      exact fun _ => ⟨Ext.refl _, by simp only [U]; exact ⟨_, rfl⟩⟩
  | lam hlen hcaps hacaps _ hview hseal ih =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval, alloc, hi.alive _ _ _ hi.cur, ite_true]
      intro _
      refine ⟨ext_alloc, ?_⟩
      exact lam_ok hlen hcaps hacaps (fun k s h d => hview k s h (hR.promised d)) (fun hs => hseal (hR.sealed hs)) (ih hR) hi he ext_alloc.objs (by simp) _ (by omega)
  | app _ _ ihf iha =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      refine (ihf hR hi he j).andThen fun m s₁ f hm e₁ hf => (iha hR (hi.ext e₁) (he.mono hm e₁.objs) j).andThen fun m' s₂ x hm' e₂ hx => ?_
      have hi₂ := (hi.ext e₁).ext e₂
      exact (call_ok rfl (hf.mono hm' e₂.objs (fun _ _ => id)) hx (need_alive hi₂) (need_alive hi₂) (hi₂.alive _ _ _ hi₂.cur) hi₂.ok).imp
        fun _ _ _ h => h.mono (Nat.le_refl _) (Grow.refl _) (gives_need hR hi₂.cur)
  | @appAt _ _ _ n k _ _ _ _ _ _ _ hk _ _ ihf iha =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      have hlt : k < as.length := by rw [hi.len]; exact hk
      have hget := List.getElem?_eq_getElem hlt
      simp only [eval, hget]
      refine (ihf hR hi he j).andThen fun m s₁ f hm e₁ hf => (iha hR (hi.ext e₁) (he.mono hm e₁.objs) j).andThen fun m' s₂ x hm' e₂ hx => ?_
      have hi₂ := (hi.ext e₁).ext e₂
      have hr := hi₂.arenas _ _ hget
      exact (call_ok rfl (hf.mono hm' e₂.objs (fun _ _ => id)) hx (need_alive hi₂) (need_alive hi₂) (hi₂.alive _ _ _ hr) hi₂.ok).imp
        fun _ _ _ h => h.mono (Nat.le_refl _) (Grow.refl _) (gives_need hR hr)
  | con _ _ iha ihb =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      refine (iha hR hi he j).andThen fun m s₁ v hm e₁ hv => (ihb hR (hi.ext e₁) (he.mono hm e₁.objs) j).andThen fun m' s₂ w hm' e₂ hw => ?_
      have hi₂ := (hi.ext e₁).ext e₂
      simp only [alloc, hi₂.alive _ _ _ hi₂.cur, ite_true]
      intro _
      refine ⟨ext_alloc, ?_⟩
      show U _ I _ _ _ (.data _) _
      rw [U]
      refine ⟨_, cur, _, v, w, rfl, by simp; rfl, ⟨.any, .cur, .inr (.inr ⟨rfl, rfl, rfl⟩), Sig.E_any _ _, hi₂.cur⟩, fun i hi' => ⟨?_, ?_⟩⟩
      · rw [hR.fields] at hv; exact hv.mono (by omega) (e₂.trans ext_alloc).objs (fun k α ⟨s, r, h, e, x⟩ => ⟨s, r, .inl h, e, x⟩)
      · rw [hR.fields] at hw; exact hw.mono (by omega) ext_alloc.objs (fun k α ⟨s, r, h, e, x⟩ => ⟨s, r, .inr (.inl h), e, x⟩)
  | case _ _ _ ihe iht ihf =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      refine (ihe hR hi he j).andThen fun m s₁ v hm e₁ hv => ?_
      simp only [U] at hv
      obtain ⟨l, α, t, x, y, rfl, ho, hp, hf⟩ := hv
      simp only [ho, need_alive (hi.ext e₁) _ _ hp, ite_true]
      apply Post.tick _ (fun _ => trivial)
      intro i him
      rw [hR.fields] at iht ihf
      have henv := he.mono (Nat.le_trans (Nat.le_of_lt him) hm) e₁.objs
      cases t with
      | true => exact iht hR (hi.ext e₁) ((henv.cons (hf i him).2).cons (hf i him).1) j
      | false => exact ihf hR (hi.ext e₁) ((henv.cons (hf i him).2).cons (hf i him).1) j
  | lett _ _ ihe ihb =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      exact (ihe hR hi he j).andThen fun m s₁ v hm e₁ hv => ihb hR (hi.ext e₁) ((he.mono hm e₁.objs).cons hv) j
  | arena _ hno ih =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      have := ih hR hi.push he.push j
      revert this
      cases eval j { s with next := s.next + 1 } cur (as ++ [s.next]) env _ with
      | timeout => exact id
      | fault k => exact id
      | ok s₁ v k => exact fun h hk => ⟨ext_free (h hk).1, (h hk).2.pop hno⟩
  | arenaTail _ _ _ hF hX ihe ihf ihx =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      refine Out.post ((ihe hR hi.push he.push j).out.andThen fun m s₁ v hm ⟨e₁, hv⟩ => ?_)
      have hi₁ := hi.push.ext e₁
      have he₁ := (he.push.mono hm e₁.objs).cons hv
      refine (ihf hR hi₁ he₁ j).out.andThen fun m' s₂ f hm' ⟨e₂, hf⟩ => ?_
      refine (ihx hR (hi₁.ext e₂) (he₁.mono hm' e₂.objs) j).out.andThen fun m'' s₃ x hm'' ⟨e₃, hx⟩ => ?_
      -- The arena goes, and neither the function nor its argument needs it.
      have e := ext_free ((e₁.trans e₂).trans e₃)
      have hi₃ := hi.ext e
      have hf' := (hf.mono hm'' e₃.objs (fun _ _ => id)).pop hF
      exact (call_ok rfl hf' (hx.pop hX) (need_alive hi₃) (need_alive hi₃) (hi₃.alive _ _ _ hi₃.cur) hi₃.ok).out.imp
        fun _ _ _ ⟨e', h⟩ => ⟨e.trans e', h.mono (Nat.le_refl _) (Grow.refl _) (gives_need hR hi₃.cur)⟩
  | @top _ _ _ _ _ _ _ _ θ D hf hR' _ ih =>
    intro hR I N s cur as env ρ hi he j
    cases j with
    | zero => simp [eval, Post]
    | succ j =>
      simp only [eval]
      let ρ' : Roots := fun r k α => r = .cur ∧ ρ .cur (k.inst θ D) α
      have hi' : Inv s ρ' cur [] 0 :=
        ⟨rfl, ⟨rfl, hi.cur⟩, fun i α h => by simp at h, fun r k α h => hi.alive _ _ _ h.2, hi.ok⟩
      refine (ih hR' (I := I.pull _ _) hi' (fun i τ H h => by simp at h) j).imp fun _ _ _ h => (U.inst hf _ _ _ _ _ _).1 ?_ h
      rintro k α ⟨s', r, hH, e, rfl, hr⟩
      exact ⟨s'.inst _ _, .cur, ⟨rfl, k, s', rfl, rfl, hH⟩, e, hr⟩
  | sub _ hH ih =>
    intro hR I N s cur as env ρ hi he j
    exact (ih hR hi he j).imp fun _ _ _ h => h.mono (Nat.le_refl _) (Grow.refl _) (fun k α ⟨s, r, h, e, x⟩ => ⟨s, r, hH _ _ _ h, e, x⟩)
  | only _ hZ hτ ih =>
    intro hR I N s cur as env ρ hi he j
    exact (ih hR hi he j).imp fun _ _ _ h => h.conv _ (Nat.le_refl _) (Grow.refl _) hZ hτ (fun k α z ⟨s, r, h, e, x⟩ => ⟨s, r, ⟨z, h⟩, e, x⟩)

/-- One arena, which is the program's own. -/
def start : St := ⟨[], 1, []⟩

/-- Type variables that nothing is of. -/
def Interp.empty : Interp := ⟨fun _ _ _ _ _ => False, fun _ => id, fun _ => id, fun _ => id⟩

/-- A program that passes never uses anything that's in a freed arena, however long it
    runs, and never puts anything there. -/
theorem safety {S : Sig} {R : Rules} {e : Tm} {τ : Ty} {H : Held} (hR : Fits R S) (h : Checks S R [] 0 e τ H) :
    ∀ j k, eval j start 0 [] [] e ≠ .fault k := by
  intro j k hf
  let ρ : Roots := fun r k α => r = .cur ∧ k = .any ∧ α = 0
  have hi : Inv start ρ 0 [] 0 :=
    ⟨rfl, ⟨rfl, rfl, rfl⟩, fun i α h => by simp at h, fun r k α h => by obtain ⟨_, _, rfl⟩ := h; decide, fun α h => by cases h⟩
  have := sound (I := .empty) (N := k) (env := []) h hR hi (fun i τ H h => by simp at h) j
  rw [hf] at this
  exact Nat.lt_irrefl _ this

/-! ## That it says something -/

/-- A Sig there can be: a box of an Int and one like it, where types are what they are. -/
def Key.ty : Key → Option Ty
  | .at t | .deep t => some t
  | .any => none
  | .inside _ _ k => k.ty

theorem Key.ty_enclosed (k : Key) : k.enclosed.ty = k.ty := by cases k <;> rfl

def plain : Sig where
  fields _ _ := (.int, .int)
  drops _ _ := False
  seals _ := False
  E k k' := k'.ty = none ∨ k.ty = k'.ty
  E_refl _ := .inr rfl
  E_trans := by
    rintro a b c (h | h) (h' | h')
    · exact .inl h'
    · exact .inl (h'.symm.trans h)
    · exact .inl h'
    · exact .inr (h.trans h')
  E_any _ := .inl rfl
  E_enclosed k := .inr k.ty_enclosed.symm
  enclosed_E h := by rw [Key.ty_enclosed]; exact h

def Sig.rules (S : Sig) : Rules := ⟨S.fields, S.E, S.drops, S.drops, S.seals, S.seals⟩
theorem Sig.rules_fit (S : Sig) : Fits S.rules S := ⟨rfl, id, id, id, id, id⟩

/-- `\@a x. Box 1 2`, called in @tmp, and given back: what the checker is to refuse. -/
def escapes : Tm := .case (.arena (.appAt 0 (.lam [] [] (.con true (.lit 1) (.lit 2))) (.lit 0))) (.var 0) (.var 0)

def Res.faulted : Res → Bool
  | .fault _ => true
  | _ => false

/-- It does go wrong, so faults aren't something that can't happen, -/
theorem escapes_faults : eval 9 start 0 [] [] escapes = .fault 1 := by
  simp [escapes, eval, eval.call, alloc, free, start, St.alive, Res.andThen, Res.tick]

/-- and so nothing can pass it. -/
theorem escapes_refused {S R τ H} (hR : Fits R S) : ¬ Checks S R [] 0 escapes τ H :=
  fun h => safety hR h 9 1 escapes_faults

/-- Looking at it inside the block is fine, and that passes. -/
def stays : Tm := .arena (.case (.appAt 0 (.lam [] [] (.con true (.lit 1) (.lit 2))) (.lit 0)) (.var 0) (.var 0))

theorem stays_checks : ∃ H, Checks plain plain.rules [] 0 stays .int H := by
  -- An Int needs nothing, so nothing that it needs can be in the arena.
  have none : Closed plain (fun _ => False) := ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ h => h.elim⟩
  have made : Checks plain plain.rules [] 1 (.lam [] [] (.con true (.lit 1) (.lit 2))) (.arr 0 .int (.data 0)) _ :=
    .lam (Δ := []) rfl (fun j i τ h => by simp at h) (fun i h => by simp at h)
      (.con (d := 0) (t := true) .lit .lit) (fun k s h => by rcases h with h | h | ⟨_, _, h⟩ <;> cases h) (fun h => h.elim)
  have looked : Checks plain plain.rules [] 1 (.case (.appAt 0 (.lam [] [] (.con true (.lit 1) (.lit 2))) (.lit 0)) (.var 0) (.var 0)) .int _ :=
    .case (d := 0) (.appAt Nat.zero_lt_one made (.lit (z := 0))) (.var rfl) (.var rfl)
  exact ⟨_, .arena (.only looked none (.inl rfl)) (fun _ _ h => h.1)⟩

/-! ## Sealed functions -/

/-- As `plain`, with 1 as the mark of a sealed function. -/
def sealing : Sig := { plain with seals := (· = 1) }

def box : Tm := .appAt 0 (.lam [] [] (.con true (.lit 1) (.lit 2))) (.lit 0)

/-- `@a`, `let b = Box 1 2` in it, and then a call to `\_. Box (first b) 2`. It holds
    what's in the arena, but what it gives has nothing of that, which its type says. -/
def holds : Tm := .case (.arena (.lett box (.app (.lam [0] [] (.con true (.case (.var 2) (.var 0) (.var 0)) (.lit 2))) (.lit 0)))) (.var 0) (.var 0)

/-- The same, but it's `\_. b`. -/
def leaks : Tm := .case (.arena (.lett box (.app (.lam [0] [] (.var 2)) (.lit 0)))) (.var 0) (.var 0)

theorem sealing_none : Closed sealing (fun _ => False) := ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ h => h.elim⟩

/-- What's in the arena, whichever functions are made to keep their seals. -/
theorem box_checks {R : Rules} (hf : R.fields = sealing.fields) (h0 : ¬ R.sealed 0) (hp : ∀ m k, ¬ R.promised m k) :
    ∃ H, Checks sealing R [] 1 box (.data 0) H := by
  have hi : ∀ t, R.fields 0 t = (.int, .int) := fun t => by rw [hf]; rfl
  have one : ∀ {Γ n z}, Checks sealing R Γ n (.lit z) (R.fields 0 true).1 _ := fun {Γ n z} => by rw [hi]; exact .lit
  have two : ∀ {Γ n z}, Checks sealing R Γ n (.lit z) (R.fields 0 true).2 _ := fun {Γ n z} => by rw [hi]; exact .lit
  exact ⟨_, .appAt Nat.zero_lt_one
    (.lam (m := 0) (Δ := []) rfl (fun j i τ h => by simp at h) (fun i h => by simp at h) (.con one two) (fun _ _ _ => hp _ _) (fun h => (h0 h).elim))
    .lit⟩

theorem holds_checks : ∃ H, Checks sealing sealing.rules [] 0 holds .int H := by
  obtain ⟨B, hB⟩ := box_checks (R := sealing.rules) rfl (fun h : (0 : Nat) = 1 => by cases h) (fun _ _ h => h)
  have body : Checks sealing sealing.rules
      ((.int, fun k s r => r = .arg ∧ s = k) :: (.arr 1 .int (.data 0), fun _ _ r => r = .cap) :: [Ty.data 0].map (·, fun _ _ r => r = .cap))
      0 (.con true (.case (.var 2) (.var 0) (.var 0)) (.lit 2)) (.data 0) _ :=
    .con (.only (.case (d := 0) (.var rfl) (.var rfl) (.var rfl)) sealing_none (.inl rfl)) .lit
  have made : Checks sealing sealing.rules [(.data 0, B)] 1 (.lam [0] [] (.con true (.case (.var 2) (.var 0) (.var 0)) (.lit 2))) (.arr 1 .int (.data 0)) _ :=
    .lam (Δ := [.data 0]) rfl (fun j i τ h h' => by
        cases j with
        | zero => simp at h h'; subst h h'; exact ⟨B, rfl⟩
        | succ j => simp at h)
      (fun i h => by simp at h) body (fun _ _ _ h => h)
      (fun _ k s r h => by rcases h with ⟨h, _⟩ | h | ⟨_, _, h⟩ <;> first | exact h.elim | exact .inl h)
  refine ⟨_, .case (d := 0) (.arena (.lett hB (.app made .lit)) ?_) (.var rfl) (.var rfl)⟩
  rintro k s (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩)
  · cases h
  · exact h rfl
  · exact h

/-- What the checker did with List (sealed (a -> b)): it was relied on, but nothing made
    what's put there keep to it. -/
def unchecked : Rules := { sealing.rules with sealed := fun _ => False }

/-- With that, this passes, -/
theorem leaks_unchecked : ∃ H, Checks sealing unchecked [] 0 leaks .int H := by
  obtain ⟨B, hB⟩ := box_checks (R := unchecked) rfl (fun h => h) (fun _ _ h => h)
  have made : Checks sealing unchecked [(.data 0, B)] 1 (.lam [0] [] (.var 2)) (.arr 1 .int (.data 0)) _ :=
    .lam (Δ := [.data 0]) rfl (fun j i τ h h' => by
        cases j with
        | zero => simp at h h'; subst h h'; exact ⟨B, rfl⟩
        | succ j => simp at h)
      (fun i h => by simp at h) (.var rfl) (fun _ _ _ h => h) (fun h => h.elim)
  refine ⟨_, .case (d := 0) (.arena (.lett hB (.app made .lit)) ?_) (.var rfl) (.var rfl)⟩
  rintro k s (⟨_, h⟩ | ⟨h, _⟩ | ⟨_, _, _, h⟩)
  · cases h
  · exact h rfl
  · exact h

/-- and it goes wrong, -/
theorem leaks_faults : eval 9 start 0 [] [] leaks = .fault 2 := by
  simp [leaks, box, eval, eval.call, alloc, free, start, St.alive, Res.andThen, Res.tick]

/-- so a seal has to be checked wherever it's relied on. When it is, this can't pass. -/
theorem leaks_refused {S R τ H} (hR : Fits R S) : ¬ Checks S R [] 0 leaks τ H :=
  fun h => safety hR h 9 2 leaks_faults

end Arena

#print axioms Arena.safety
#print axioms Arena.holds_checks
#print axioms Arena.leaks_unchecked
#print axioms Arena.leaks_refused

/-
  Generic functions, which TypeSystem.Linear checks once, and are then used at any
  types.

  A type variable that's marked once, or that's only viewed and that its body can be
  checked with as if it were linear, can stand for anything. One that isn't can only
  stand for what isn't linear. `instances` is that this is enough: every instance of
  what's been checked passes as well, as a program with no type variables, and so
  `Linear.safety` is about it.

  An f of something, where f is a type variable, is one here too, and what it stands
  for is whatever that is. A class's methods are top levels whose type is known, but
  not which they are.
-/
import Linear
namespace Linear

/-- What type variables stand for, and with that each data type is another. What it's
    given to use up is only that if it's linear there. -/
def Ty.inst (S' : Sig) (θ : Nat → Ty) (D : Nat → Nat) : Ty → Ty
  | .int => .int
  | .var a => θ a
  | .data d => .data (D d)
  | .fn own keep inner a b => .fn (own && S'.isLin (a.inst S' θ D)) keep inner (a.inst S' θ D) (b.inst S' θ D)

/-- S is what a function was checked with, S' what's so of the program, and T says which
    of the program's functions each that it uses is here. What could be linear
    has to have been allowed for: that's what `instantiated` checks. -/
structure Instance (S' S : Sig) (θ : Nat → Ty) (D T : Nat → Nat) : Prop where
  fields : ∀ d t, S'.fields (D d) t = ((S.fields d t).1.inst S' θ D, (S.fields d t).2.inst S' θ D)
  linear : ∀ d, S'.linear (D d) = true → S.linear d = true
  linVar : ∀ a, S'.isLin (θ a) = true → S.linVar a = true
  flat : ∀ d, S.flat d = true → S'.flat (D d) = true
  top : ∀ f, S'.top (T f) = (S.top f).inst S' θ D

/-- What Transform.Opens makes of a function at those types: an open of what isn't linear
    there only looks. -/
inductive Settles (S' : Sig) (D T : Nat → Nat) : Tm → Tm → Prop
  | var {i} : Settles S' D T (.var i) (.var i)
  | lit {z} : Settles S' D T (.lit z) (.lit z)
  | add {a b a' b'} : Settles S' D T a a' → Settles S' D T b b' → Settles S' D T (.add a b) (.add a' b')
  | top {f} : Settles S' D T (.top f) (.top (T f))
  | lam {caps b b'} : Settles S' D T b b' → Settles S' D T (.lam caps b) (.lam caps b')
  | app {f x f' x'} : Settles S' D T f f' → Settles S' D T x x' → Settles S' D T (.app f x) (.app f' x')
  | con {l t a b a' b'} (d : Nat) : Settles S' D T a a' → Settles S' D T b b' → Settles S' D T (.con l t a b) (.con (S'.linear (D d)) t a' b')
  | lett {e b e' b'} : Settles S' D T e e' → Settles S' D T b b' → Settles S' D T (.lett e b) (.lett e' b')
  | opened {e t f e' t' f'} (d : Nat) : S'.linear (D d) = true → Settles S' D T e e' → Settles S' D T t t' → Settles S' D T f f' →
      Settles S' D T (.opened e t f) (.opened e' t' f')
  | looked {e t f e' t' f'} (d : Nat) : S'.linear (D d) = false → Settles S' D T e e' → Settles S' D T t t' → Settles S' D T f f' →
      Settles S' D T (.opened e t f) (.viewed e' t' f')
  | viewed {e t f e' t' f'} : Settles S' D T e e' → Settles S' D T t t' → Settles S' D T f f' → Settles S' D T (.viewed e t f) (.viewed e' t' f')

variable {S' S : Sig} {θ : Nat → Ty} {D T : Nat → Nat}

theorem Instance.isLin (h : Instance S' S θ D T) {τ : Ty} (hτ : S'.isLin (τ.inst S' θ D) = true) : S.isLin τ = true := by
  cases τ with
  | int | fn => simp [Ty.inst, Sig.isLin] at hτ
  | var a => exact h.linVar a hτ
  | data d => exact h.linear d hτ

theorem Instance.isFlat (h : Instance S' S θ D T) {τ : Ty} (hτ : S'.isFlat (τ.inst S' θ D) = false) : S.isFlat τ = false := by
  cases hf : S.isFlat τ with
  | false => rfl
  | true => cases τ with
    | int => simp [Ty.inst, Sig.isFlat] at hτ
    | var | fn => simp [Sig.isFlat] at hf
    | data d => have := h.flat d hf; simp [Ty.inst, Sig.isFlat, this] at hτ

/-- What's known of something at those types, which depends on no more. What was its
    holder's to use up may be ordinary, and then only depends on what's in it. -/
structure Less (S' : Sig) (θ : Nat → Ty) (D : Nat → Nat) (r r' : Entry) : Prop where
  ty : r'.ty = r.ty.inst S' θ D
  own : r'.own = (r.own && S'.isLin r'.ty)
  deps : ∀ d ∈ r'.deps, d ∈ r.deps
  inner : ∀ d ∈ r'.inner, d ∈ r.inner
  shared : r.own = true → r'.own = false → ∀ d ∈ r'.deps, d ∈ r.inner

/-- One for each variable. -/
structure Lesser (S' : Sig) (θ : Nat → Ty) (D : Nat → Nat) (Γ Γ' : List Entry) : Prop where
  len : Γ'.length = Γ.length
  each : ∀ (i : Nat) e, Γ[i]? = some e → ∃ e', Γ'[i]? = some e' ∧ Less S' θ D e e'

theorem Lesser.snoc {Γ Γ' r r'} (h : Lesser S' θ D Γ Γ') (hr : Less S' θ D r r') : Lesser S' θ D (Γ ++ [r]) (Γ' ++ [r']) := by
  refine ⟨by simp [h.len], fun i e hi => ?_⟩
  rcases getElem?_snoc hi with ⟨hlt, hi⟩ | ⟨rfl, rfl⟩
  · obtain ⟨e', h1, h2⟩ := h.each i e hi
    exact ⟨e', by rw [List.getElem?_append_left (getElem?_lt h1)]; exact h1, h2⟩
  · exact ⟨r', by rw [← h.len]; simp, hr⟩

theorem Lesser.two {Γ Γ' r r' s s'} (h : Lesser S' θ D Γ Γ') (hr : Less S' θ D r r') (hs : Less S' θ D s s') : Lesser S' θ D (Γ ++ [r, s]) (Γ' ++ [r', s']) := by
  have := (h.snoc hr).snoc hs
  simpa using this

/-- What's in something is some of what it depends on. -/
def Sane (Γ : List Entry) : Prop := ∀ (i : Nat) e, Γ[i]? = some e → (∀ d ∈ e.inner, d ∈ e.deps) ∧ ∀ d ∈ e.deps, d < Γ.length

theorem Sane.snoc {Γ r} (h : Sane Γ) (h1 : ∀ d ∈ r.inner, d ∈ r.deps) (h2 : ∀ d ∈ r.deps, d < Γ.length) : Sane (Γ ++ [r]) := by
  intro i e hi
  rcases getElem?_snoc hi with ⟨_, hi⟩ | ⟨rfl, rfl⟩
  · exact ⟨(h i e hi).1, fun d hd => by have := (h i e hi).2 d hd; simp; omega⟩
  · exact ⟨h1, fun d hd => by have := h2 d hd; simp; omega⟩

theorem Sane.two {Γ r s} (h : Sane Γ) (h1 : ∀ d ∈ r.inner, d ∈ r.deps) (h2 : ∀ d ∈ r.deps, d < Γ.length)
    (h3 : ∀ d ∈ s.inner, d ∈ s.deps) (h4 : ∀ d ∈ s.deps, d < Γ.length) : Sane (Γ ++ [r, s]) := by
  have := (h.snoc h1 h2).snoc h3 (fun d hd => by have := h4 d hd; simp; omega)
  simpa using this

/-- What's left of a scope, at those types: whatever of its results' there was before. -/
theorem Leaves.inst {Γ Γ' : List Entry} {Δ Δ' : Bool → List Entry} {r₃ : Entry} {G₁ G₁' G₃ : List Nat} {r₂ r₂' : Bool → Entry} {G₂ G₂' : Bool → List Nat}
    (hl : ∀ b, Leaves Γ (Δ b) (r₂ b) r₃ (G₂ b) G₃) (hr : ∀ b, Less S' θ D (r₂ b) (r₂' b)) (hG : ∀ b, ∀ i ∈ G₂' b, i ∈ G₂ b)
    (hG₁ : ∀ i ∈ G₁, i ∈ G₃) (hG₁' : ∀ i ∈ G₁', i ∈ G₁) (hlen : Γ'.length = Γ.length)
    (hΔ : ∀ b (k : Nat) δ', (Δ' b)[k]? = some δ' → δ'.own = true → ∃ δ, (Δ b)[k]? = some δ ∧ δ.own = true)
    (h₃ : ∀ d ∈ r₃.deps ++ r₃.inner, d ∉ G₃ ∧ d < Γ.length) :
    ∃ r₃' G₃', Less S' θ D r₃ r₃' ∧ (∀ i ∈ G₃', i ∈ G₃) ∧ (∀ b, Leaves Γ' (Δ' b) (r₂' b) r₃' (G₂' b) G₃') ∧ (∀ i ∈ G₁', i ∈ G₃') ∧
      ∀ d ∈ r₃'.deps ++ r₃'.inner, d ∉ G₃' ∧ d < Γ'.length := by
  let old (xs : List Nat) := xs.filter (· < Γ.length)
  have mold : ∀ {xs d}, d ∈ old xs ↔ d ∈ xs ∧ d < Γ.length := by intro xs d; simp [old]
  let I := old ((r₂' true).inner ++ (r₂' false).inner)
  let r₃' : Entry := ⟨(r₂' true).ty, (r₂' true).own, old ((r₂' true).deps ++ (r₂' false).deps) ++ I, I⟩
  let G₃' := old (G₂' true ++ G₂' false) ++ G₁'
  have hI : ∀ d ∈ I, d ∈ r₃.inner := fun d hd => by
    obtain ⟨hd, hlt⟩ := mold.mp hd
    rcases List.mem_append.mp hd with hd | hd
    · exact (hl _).inner d ((hr _).inner d hd) hlt
    · exact (hl _).inner d ((hr _).inner d hd) hlt
  have hin : ∀ b, ∀ d ∈ (r₂' b).inner, d < Γ.length → d ∈ I := fun b d hd hlt => mold.mpr ⟨by cases b <;> simp [hd], hlt⟩
  have hdp : ∀ b, ∀ d ∈ (r₂' b).deps, d < Γ.length → d ∈ r₃'.deps := fun b d hd hlt =>
    List.mem_append.mpr (.inl (mold.mpr ⟨by cases b <;> simp [hd], hlt⟩))
  have hty : ∀ b, (r₂' b).ty = r₃.ty.inst S' θ D := fun b => by rw [(hr b).ty, (hl b).ty]
  have hown : ∀ b, (r₂' b).own = (r₃.own && S'.isLin (r₃.ty.inst S' θ D)) := fun b => by rw [(hr b).own, hty, (hl b).own]
  have hG₃ : ∀ i ∈ G₃', i ∈ G₃ := fun i hi => by
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨hi, hlt⟩ := mold.mp hi
      rcases List.mem_append.mp hi with hi | hi
      · exact (hl _).gone i (hG _ i hi) hlt
      · exact (hl _).gone i (hG _ i hi) hlt
    · exact hG₁ i (hG₁' i hi)
  have hdeps : ∀ d ∈ r₃'.deps, d ∈ r₃.deps := fun d hd => by
    rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨hd, hlt⟩ := mold.mp hd
      rcases List.mem_append.mp hd with hd | hd
      · exact (hl _).deps d ((hr _).deps d hd) hlt
      · exact (hl _).deps d ((hr _).deps d hd) hlt
    · exact (hl true).within d (hI d hd)
  refine ⟨r₃', G₃', ⟨hty true, ?_, hdeps, hI, fun ho ho' d hd => ?_⟩, hG₃, fun b => ⟨?_, ?_, fun d hd hlt => hdp b d hd (hlen ▸ hlt), fun d hd hlt => hin b d hd (hlen ▸ hlt), fun x hx => List.mem_append.mpr (.inr hx), ?_, ?_⟩, fun i hi => List.mem_append.mpr (.inr hi), ?_⟩
  · show (r₂' true).own = _; rw [hown true]; show _ = (r₃.own && S'.isLin (r₂' true).ty); rw [hty true]
  · rcases List.mem_append.mp hd with hd | hd
    · obtain ⟨hd, hlt⟩ := mold.mp hd
      have sh : ∀ b, ∀ d ∈ (r₂' b).deps, d < Γ.length → d ∈ r₃.inner := fun b d hd hlt =>
        (hl b).inner d ((hr b).shared (by rw [← (hl b).own]; exact ho) (by rw [hown b, ← hown true]; exact ho') d hd) hlt
      rcases List.mem_append.mp hd with hd | hd
      · exact sh _ d hd hlt
      · exact sh _ d hd hlt
    · exact hI d hd
  · show (r₂' true).ty = _; rw [hty, hty]
  · show (r₂' true).own = _; rw [hown, hown]
  · intro k δ' hk ho
    obtain ⟨δ, hk', ho'⟩ := hΔ b k δ' hk ho
    rw [hlen]
    exact ⟨fun h => ((hl b).owned k δ hk' ho').1 ((hr b).deps _ h), fun h => ((hl b).owned k δ hk' ho').2 ((hr b).inner _ h)⟩
  · intro i hi hlt
    exact List.mem_append.mpr (.inl (mold.mpr ⟨by cases b <;> simp [hi], by rw [← hlen]; exact hlt⟩))
  · intro d hd
    have : d ∈ r₃.deps ++ r₃.inner := by
      rcases List.mem_append.mp hd with hd | hd
      · exact List.mem_append.mpr (.inl (hdeps d hd))
      · exact List.mem_append.mpr (.inr (hI d hd))
    exact ⟨fun h => (h₃ d this).1 (hG₃ d h), by rw [hlen]; exact (h₃ d this).2⟩

theorem Lesser.usable {Γ Γ' G₀ G i e e'} (_h : Lesser S' θ D Γ Γ') (hG : ∀ i ∈ G₀, i ∈ G) (hl : Less S' θ D e e') (hu : Usable G i e) : Usable G₀ i e' :=
  ⟨fun h => hu.1 (hG _ h), fun d hd h => hu.2 d (hl.deps d hd) (hG _ h)⟩

theorem captured_inst {σ : Ty} {τs : List Ty} : Lesser S' θ D (captured σ τs) (captured (σ.inst S' θ D) (τs.map (·.inst S' θ D))) := by
  have plain : ∀ τ : Ty, Less S' θ D ⟨τ, false, [], []⟩ ⟨τ.inst S' θ D, false, [], []⟩ := fun τ =>
    ⟨rfl, rfl, fun _ h => (nomatch h), fun _ h => (nomatch h), fun h => by cases h⟩
  refine ⟨by simp [captured], fun i e hi => ?_⟩
  cases i with
  | zero => simp [captured] at hi; subst hi; exact ⟨_, rfl, plain _⟩
  | succ k =>
    simp only [captured, List.getElem?_cons_succ, List.getElem?_map, Option.map_eq_some_iff] at hi ⊢
    obtain ⟨τ, hτ, rfl⟩ := hi
    exact ⟨_, ⟨_, ⟨τ, hτ, rfl⟩, rfl⟩, plain _⟩

theorem param_inst (hI : Instance S' S θ D T) {n own a} : Less S' θ D (param S n own a) (param S' n (own && S'.isLin (a.inst S' θ D)) (a.inst S' θ D)) := by
  refine ⟨rfl, rfl, ?_, fun _ h => h, ?_⟩
  · simp only [param]
    cases hl : S'.isLin (a.inst S' θ D) with
    | true => rw [hI.isLin hl]; cases own <;> simp
    | false => cases own <;> cases S.isLin a <;> simp
  · intro ho ho'
    simp only [param] at ho ho' ⊢
    subst ho
    simp at ho'
    simp [ho']

theorem Checks.sane {Γ G e r G'} (h : Checks S Γ G e r G') (hs : Sane Γ) : Good Γ G G' r := h.good (fun i e h => (hs i e h).1) (fun i e h => (hs i e h).2)

theorem sane_body {σ τs n own a} (hn : n = τs.length + 1) : Sane (captured σ τs ++ [param S n own a]) := by
  subst hn
  intro i e hi
  rcases inside hi with ⟨rfl, rfl⟩ | ⟨k, τ, rfl, hk, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  · exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  · constructor
    · simp only [param]; split <;> simp
    · simp only [param]; split <;> simp [captured]

/-- What a function says it keeps, it does at any types. -/
theorem Keeps.inst (hI : Instance S' S θ D T) {n own keep inner r r'} {a b : Ty} (h : Keeps S n own keep inner b r) (hr : Less S' θ D r r') :
    Keeps S' n (own && S'.isLin (a.inst S' θ D)) keep inner (b.inst S' θ D) r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨by rw [hr.ty, h1], ?_, fun hd => ?_, fun hd => h4 (hd.imp (hr.deps _) (hr.inner _))⟩
  · show r'.own = _
    rw [hr.own, h2]
    cases hl : S'.isLin r'.ty with
    | false => simp
    | true => rw [hr.ty] at hl; rw [hI.isLin hl]; rfl
  · have := h3 (hd.imp (hr.deps _) (hr.inner _)); exact ⟨by rw [this.1]; rfl, this.2⟩

/-- Both ways that a match could go. -/
theorem branches {Γ Γ' : List Entry} {δ₁ δ₂ δ₁' δ₂' r₂ : Bool → Entry} {G₁ Ge G₃ : List Nat} {G₂ : Bool → List Nat} {r₃ : Entry} {t f : Tm} (hΓ : Lesser S' θ D Γ Γ')
    (hl : ∀ b, Leaves Γ [δ₁ b, δ₂ b] (r₂ b) r₃ (G₂ b) G₃)
    (h : ∀ b, ∃ e' r' G₀', Settles S' D T (if b then t else f) e' ∧ Checks S' (Γ' ++ [δ₁' b, δ₂' b]) Ge e' r' G₀' ∧ Less S' θ D (r₂ b) r' ∧ ∀ i ∈ G₀', i ∈ G₂ b)
    (hG₁ : ∀ i ∈ G₁, i ∈ G₃) (ge : ∀ i ∈ Ge, i ∈ G₁) (l₁ : ∀ b, Less S' θ D (δ₁ b) (δ₁' b)) (l₂ : ∀ b, Less S' θ D (δ₂ b) (δ₂' b))
    (h₃ : ∀ d ∈ r₃.deps ++ r₃.inner, d ∉ G₃ ∧ d < Γ.length) :
    ∃ t' f' r₃' G₃', ∃ (r₂' : Bool → Entry) (G₂' : Bool → List Nat), Settles S' D T t t' ∧ Settles S' D T f f' ∧ Less S' θ D r₃ r₃' ∧ (∀ i ∈ G₃', i ∈ G₃) ∧
      (∀ b, Checks S' (Γ' ++ [δ₁' b, δ₂' b]) Ge (if b then t' else f') (r₂' b) (G₂' b)) ∧ (∀ b, Leaves Γ' [δ₁' b, δ₂' b] (r₂' b) r₃' (G₂' b) G₃') ∧
      (∀ i ∈ Ge, i ∈ G₃') ∧ ∀ d ∈ r₃'.deps ++ r₃'.inner, d ∉ G₃' ∧ d < Γ'.length := by
  obtain ⟨t', rt, Gt, st, ct, lt, gt⟩ := h true
  obtain ⟨f', rf, Gf, sf, cf, lf, gf⟩ := h false
  have owned : ∀ {δ δ' : Entry}, Less S' θ D δ δ' → δ'.own = true → δ.own = true := fun l h => by
    have := l.own; rw [h] at this; simp at this; exact this.1
  obtain ⟨r₃', G₃', l3, g3, lv, g13, d3⟩ := Leaves.inst (Δ := fun b => [δ₁ b, δ₂ b]) (Δ' := fun b => [δ₁' b, δ₂' b]) (r₂' := fun b => if b then rt else rf) (G₂' := fun b => if b then Gt else Gf)
    hl (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption) hG₁ ge hΓ.len
    (fun b k δ' hk ho => by
      match k with
      | 0 => simp at hk; subst hk; exact ⟨δ₁ b, rfl, owned (l₁ b) ho⟩
      | 1 => simp at hk; subst hk; exact ⟨δ₂ b, rfl, owned (l₂ b) ho⟩
      | k + 2 => simp at hk) h₃
  exact ⟨t', f', r₃', G₃', _, _, st, sf, l3, g3, fun b => by cases b <;> assumption, lv, g13, d3⟩

/-- What passes with type variables passes with what they stand for. -/
theorem Checks.inst (hS' : S'.Ok) (hI : Instance S' S θ D T) {Γ G e r G₁} (h : Checks S Γ G e r G₁) : Sane Γ → ∀ {Γ' G₀}, Lesser S' θ D Γ Γ' → (∀ i ∈ G₀, i ∈ G) →
    ∃ e' r' G₀', Settles S' D T e e' ∧ Checks S' Γ' G₀ e' r' G₀' ∧ Less S' θ D r r' ∧ ∀ i ∈ G₀', i ∈ G₁ := by
  have whole : ∀ {r r'}, S.Whole r → Less S' θ D r r' → S'.Whole r' := fun {r r'} hw hr => by
    show r'.own = _
    rw [hr.own, hw]
    cases hl : S'.isLin r'.ty with
    | false => simp
    | true => rw [hr.ty] at hl; rw [hI.isLin hl]; rfl
  induction h with
  | lit => exact fun _ _ _ _ hG => ⟨_, _, _, .lit, .lit, ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun h => by cases h⟩, hG⟩
  | add _ _ hta htb iha ihb =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨a', ra', Ga, sa, ca, la, ga⟩ := iha hs hΓ hG
    obtain ⟨b', rb', Gb, sb, cb, lb, gb⟩ := ihb hs hΓ ga
    exact ⟨_, _, _, .add sa sb, .add ca cb (by rw [la.ty, hta]; rfl) (by rw [lb.ty, htb]; rfl), ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun h => by cases h⟩, gb⟩
  | top => exact fun _ _ _ _ hG => ⟨_, _, _, .top, .top, ⟨hI.top _, rfl, fun _ h => h, fun _ h => h, fun h => by cases h⟩, hG⟩
  | @var _ _ i e hi ho hu =>
    intro _ Γ' G₀ hΓ hG
    obtain ⟨e', hi', hl⟩ := hΓ.each i e hi
    exact ⟨_, _, _, .var, .var hi' (by rw [hl.own, ho]; rfl) (hΓ.usable hG hl hu), hl, hG⟩
  | @look _ _ i e hi ho hu =>
    intro _ Γ' G₀ hΓ hG
    obtain ⟨e', hi', hl⟩ := hΓ.each i e hi
    have hu' := hΓ.usable hG hl hu
    cases ho' : e'.own with
    | true => exact ⟨_, _, _, .var, .look hi' ho' hu', ⟨hl.ty, rfl, fun d hd => by
        rcases List.mem_cons.mp hd with rfl | hd
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hl.deps d hd), hl.inner, fun h => by cases h⟩, hG⟩
    | false => exact ⟨_, _, _, .var, .var hi' ho' hu', ⟨hl.ty, ho', fun d hd => List.mem_cons_of_mem _ (hl.deps d hd), hl.inner, fun h => by cases h⟩, hG⟩
  | @take _ _ i e hi ho hu hni =>
    intro _ Γ' G₀ hΓ hG
    obtain ⟨e', hi', hl⟩ := hΓ.each i e hi
    have hu' := hΓ.usable hG hl hu
    cases ho' : e'.own with
    | true =>
      refine ⟨_, _, _, .var, .take hi' ho' hu' (fun h => hni (hl.inner _ h)), ⟨hl.ty, ?_, hl.inner, hl.inner, fun _ h => by cases h⟩, fun j hj => ?_⟩
      · have := hl.own; rw [ho, ho'] at this; exact this
      · rcases List.mem_cons.mp hj with rfl | hj
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hG j hj)
    | false => exact ⟨_, _, _, .var, .var hi' ho' hu', ⟨hl.ty, by have := hl.own; rw [ho] at this; exact this, hl.shared ho ho', hl.inner, fun _ _ => hl.shared ho ho'⟩,
        fun j hj => List.mem_cons_of_mem _ (hG j hj)⟩
  | @lam Γ G D₀ caps body own keep inner a b r G' τs hlen hcaps hD _ _ hk ih =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨b', r', G₂, sb, cb, lb, _⟩ := ih (sane_body (by rw [hlen])) (captured_inst.snoc (param_inst hI)) (fun _ h => h)
    refine ⟨_, _, _, .lam sb, Checks.lam (S := S') (D := D₀) (own := own && S'.isLin (a.inst S' θ D)) (keep := keep) (inner := inner) (a := a.inst S' θ D) (b := b.inst S' θ D) (τs := τs.map (fun τ : Ty => τ.inst S' θ D)) (by simp [hlen]) (fun k i τ hk hτ => ?_) (fun d hd => ⟨fun h => (hD d hd).1 (hG d h), by rw [hΓ.len]; exact (hD d hd).2⟩)
      (fun h => ?_) cb (Keeps.inst hI hk lb), ⟨rfl, rfl, fun _ h => h, fun _ h => h, fun h => by cases h⟩, hG⟩
    · simp only [List.getElem?_map, Option.map_eq_some_iff] at hτ
      obtain ⟨τ, hτ, rfl⟩ := hτ
      obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := hcaps k i τ hk hτ
      obtain ⟨e', hi', hl⟩ := hΓ.each i e h1
      refine ⟨e', hi', by rw [hl.ty, h2], hΓ.usable hG hl h3, fun ho => h4 ?_, fun d hd => h5 d (hl.deps d hd), fun d hd => h6 d (hl.inner d hd)⟩
      have := hl.own; rw [ho] at this; simp at this; exact this.1
    · simp at h; exact h.2
  | @app _ G _ _ D₀ f x own keep inner a b rf rx hf hft hx hxt hxo hlive hD hD' ihf ihx =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨f', rf', Gf, sf, cf, lf, gf⟩ := ihf hs hΓ hG
    obtain ⟨x', rx', Gx, sx, cx, lx, gx⟩ := ihx hs hΓ gf
    refine ⟨_, _, _, .app sf sx, .app (D := D₀) cf (by rw [lf.ty, hft]; rfl) cx (by rw [lx.ty, hxt]) (by rw [lx.own, hxo, lx.ty, hxt]) (fun d hd h => ?_) (fun hfl => ?_)
      (fun d hd => ⟨fun h => (hD' d hd).1 (gx d h), by rw [hΓ.len]; exact (hD' d hd).2⟩), ⟨rfl, ?_, fun _ h => h, fun _ h => h, fun _ _ _ h => h⟩, gx⟩
    · refine hlive d ?_ (gx d h)
      simp only [List.mem_append] at hd ⊢
      exact hd.imp (Or.imp (lf.deps d) (lx.deps d)) (lx.inner d)
    · obtain ⟨d1, d2, d3⟩ := hD (hI.isFlat hfl)
      exact ⟨fun d hd => d1 d (lf.inner d hd), fun hk d hd => d2 hk d (lx.deps d hd), fun hk d hd => d3 hk d (lx.inner d hd)⟩
    · show S'.isLin _ = (S.isLin b && S'.isLin _)
      cases hl : S'.isLin (b.inst S' θ D) with
      | false => simp
      | true => rw [hI.isLin hl]; rfl
  | @con _ _ _ _ D₀ t a b d ra rb _ _ hta htb hwa hwb hin hD iha ihb =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨a', ra', Ga, sa, ca, la, ga⟩ := iha hs hΓ hG
    obtain ⟨b', rb', Gb, sb, cb, lb, gb⟩ := ihb hs hΓ ga
    refine ⟨_, _, _, .con d sa sb, .con (D := D₀) (d := D d) ca cb (by rw [la.ty, hta, hI.fields]) (by rw [lb.ty, htb, hI.fields]) (whole hwa la) (whole hwb lb) (fun x hx => hin x ?_)
      (fun d hd => ⟨fun h => (hD d hd).1 (gb d h), by rw [hΓ.len]; exact (hD d hd).2⟩), ⟨rfl, ?_, fun _ h => h, fun _ h => h, fun _ _ _ h => h⟩, gb⟩
    · simp only [List.mem_append] at hx ⊢; exact hx.imp (la.inner x) (lb.inner x)
    · show S'.linear (D d) = (S.linear d && S'.linear (D d))
      cases hl : S'.linear (D d) with
      | false => simp
      | true => rw [hI.linear d hl]; rfl
  | @lett Γ G G₁ G₂ G₃ e b r r₂ r₃ he hb hl hG₁ h₃ ihe ihb =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨e', r', Ge, se, ce, le, ge⟩ := ihe hs hΓ hG
    have hr := he.sane hs
    obtain ⟨b', r₂', Gb, sb, cb, lb, gb⟩ := ihb (hs.snoc hr.within hr.bound) (hΓ.snoc le) ge
    obtain ⟨r₃', G₃', l3, g3, lv, g13, d3⟩ := Leaves.inst (Δ := fun _ => [r]) (Δ' := fun _ => [r']) (r₂ := fun _ => r₂) (r₂' := fun _ => r₂') (G₂ := fun _ => G₂) (G₂' := fun _ => Gb) (fun _ => hl) (fun _ => lb) (fun _ => gb) hG₁ ge hΓ.len
      (fun _ k δ' hk ho => by
        cases k with
        | zero => simp at hk; subst hk; refine ⟨r, rfl, ?_⟩; have := le.own; rw [ho] at this; simp at this; exact this.1
        | succ k => simp at hk) h₃
    exact ⟨_, _, _, .lett se sb, .lett ce cb (lv true) g13 d3, l3, g3⟩
  | @opened Γ G G₁ G₃ e d t f r r₃ r₂ G₂ he hty hlin hown hb hl hG₁ h₃ ihe ihb =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨e', r', Ge, se, ce, le, ge⟩ := ihe hs hΓ hG
    have hr := he.sane hs
    have hin := fun d hd => hr.bound d (hr.within d hd)
    have hty' : r'.ty = .data (D d) := by rw [le.ty, hty]; rfl
    have ho : r'.own = S'.linear (D d) := by rw [le.own, hown, hty']; rfl
    -- What's in it is its parts', whether or not they're to be used up.
    have go : ∀ (δ₁ δ₂ : Bool → Entry), (∀ b, Less S' θ D ⟨(S.fields d b).1, S.isLin (S.fields d b).1, r.inner, r.inner⟩ (δ₁ b)) →
        (∀ b, Less S' θ D ⟨(S.fields d b).2, S.isLin (S.fields d b).2, r.inner, r.inner⟩ (δ₂ b)) →
        ∃ t' f' r₃' G₃', ∃ (r₂' : Bool → Entry) (G₂' : Bool → List Nat), Settles S' D T t t' ∧ Settles S' D T f f' ∧ Less S' θ D r₃ r₃' ∧ (∀ i ∈ G₃', i ∈ G₃) ∧
          (∀ b, Checks S' (Γ' ++ [δ₁ b, δ₂ b]) Ge (if b then t' else f') (r₂' b) (G₂' b)) ∧ (∀ b, Leaves Γ' [δ₁ b, δ₂ b] (r₂' b) r₃' (G₂' b) G₃') ∧
          (∀ i ∈ Ge, i ∈ G₃') ∧ ∀ d ∈ r₃'.deps ++ r₃'.inner, d ∉ G₃' ∧ d < Γ'.length := fun δ₁ δ₂ l₁ l₂ =>
      branches hΓ hl (fun b => ihb b (hs.two (fun _ h => h) hin (fun _ h => h) hin) (hΓ.two (l₁ b) (l₂ b)) ge) hG₁ ge
        (fun b => l₁ b) (fun b => l₂ b) h₃
    cases hl' : S'.linear (D d) with
    | true =>
      have part : ∀ τ : Ty, Less S' θ D ⟨τ, S.isLin τ, r.inner, r.inner⟩ ⟨τ.inst S' θ D, S'.isLin (τ.inst S' θ D), r'.inner, r'.inner⟩ := fun τ =>
        ⟨rfl, by show S'.isLin _ = (S.isLin τ && S'.isLin _)
                 cases h : S'.isLin (τ.inst S' θ D) with
                 | false => simp
                 | true => rw [hI.isLin h]; rfl, le.inner, le.inner, fun _ _ => le.inner⟩
      obtain ⟨t', f', r₃', G₃', r₂', G₂', st, sf, l3, g3, hb', lv, g13, d3⟩ := go _ _ (fun b => part _) (fun b => part _)
      refine ⟨_, r₃', G₃', .opened d hl' se st sf, .opened ce hty' hl' (by rw [ho, hl']) (r₂ := r₂') (G₂ := G₂') (fun b => ?_) (fun b => ?_) g13 d3, l3, g3⟩
      · rw [hI.fields]; exact hb' b
      · rw [hI.fields]; exact lv b
    | false =>
      -- It isn't linear there, and so nothing in it is.
      have plain : ∀ b, S'.isLin ((S.fields d b).1.inst S' θ D) = false ∧ S'.isLin ((S.fields d b).2.inst S' θ D) = false := fun b => by
        have := hS'.holds (D d) b hl'; rw [hI.fields] at this; exact this
      have part : ∀ τ : Ty, S'.isLin (τ.inst S' θ D) = false → Less S' θ D ⟨τ, S.isLin τ, r.inner, r.inner⟩ (S'.part r' (τ.inst S' θ D)) := fun τ h => by
        refine ⟨rfl, ?_, ?_, le.inner, fun _ _ => ?_⟩
        · show false = (S.isLin τ && S'.isLin (τ.inst S' θ D)); rw [h]; simp
        · simp only [Sig.part, h]; exact le.inner
        · simp only [Sig.part, h]; exact le.inner
      obtain ⟨t', f', r₃', G₃', r₂', G₂', st, sf, l3, g3, hb', lv, g13, d3⟩ := go _ _ (fun b => part _ (plain b).1) (fun b => part _ (plain b).2)
      refine ⟨_, r₃', G₃', .looked d hl' se st sf, .viewed ce hty' (by rw [ho, hl']) (r₂ := r₂') (G₂ := G₂') (fun b => ?_) (fun b => ?_) g13 d3, l3, g3⟩
      · rw [hI.fields]; exact hb' b
      · rw [hI.fields]; exact lv b
  | @viewed Γ G G₁ G₃ e d t f r r₃ r₂ G₂ he hty hown hb hl hG₁ h₃ ihe ihb =>
    intro hs Γ' G₀ hΓ hG
    obtain ⟨e', r', Ge, se, ce, le, ge⟩ := ihe hs hΓ hG
    have hr := he.sane hs
    have hty' : r'.ty = .data (D d) := by rw [le.ty, hty]; rfl
    have ho : r'.own = false := by rw [le.own, hown]; rfl
    have part : ∀ τ : Ty, Less S' θ D (S.part r τ) (S'.part r' (τ.inst S' θ D)) := fun τ => by
      refine ⟨rfl, rfl, fun x hx => ?_, le.inner, fun h => by cases h⟩
      cases h : S'.isLin (τ.inst S' θ D) with
      | true => simp only [Sig.part, h, hI.isLin h, ite_true] at hx ⊢; exact le.deps x hx
      | false =>
        simp only [Sig.part, h] at hx ⊢
        split
        · exact hr.within x (le.inner x hx)
        · exact le.inner x hx
    have sane : ∀ τ, (∀ x ∈ (S.part r τ).inner, x ∈ (S.part r τ).deps) ∧ ∀ x ∈ (S.part r τ).deps, x < Γ.length := fun τ => by
      simp only [Sig.part]; split
      · exact ⟨hr.within, hr.bound⟩
      · exact ⟨fun _ h => h, fun x hx => hr.bound x (hr.within x hx)⟩
    obtain ⟨t', f', r₃', G₃', r₂', G₂', st, sf, l3, g3, hb', lv, g13, d3⟩ :=
      branches hΓ hl (fun b => ihb b (hs.two (sane _).1 (sane _).2 (sane _).1 (sane _).2) (hΓ.two (part _) (part _)) ge) hG₁ ge (fun _ => part _) (fun _ => part _) h₃
    refine ⟨_, r₃', G₃', .viewed se st sf, .viewed ce hty' ho (r₂ := r₂') (G₂ := G₂') (fun b => ?_) (fun b => ?_) g13 d3, l3, g3⟩
    · rw [hI.fields]; exact hb' b
    · rw [hI.fields]; exact lv b

/-! ## Programs -/

/-- A program with generic functions. Each `m` is a function at some types, checked in
    `sig m` where it's `body m`, as something of type `ty m`. Two of these can be the
    same function at other types, or with other variables allowed to be linear. -/
structure Generic (S' : Sig) where
  sig : Nat → Sig
  body : Nat → Tm
  ty : Nat → Ty
  θ : Nat → Nat → Ty
  D : Nat → Nat → Nat
  T : Nat → Nat → Nat
  is : ∀ m, Instance S' (sig m) (θ m) (D m) (T m)
  top : ∀ m, S'.top m = (ty m).inst S' (θ m) (D m)
  checked : ∀ m, ∃ own keep inner a b r G', ty m = .fn own keep inner a b ∧
    Checks (sig m) (captured (ty m) [] ++ [param (sig m) 1 own a]) [] (body m) r G' ∧ Keeps (sig m) 1 own keep inner b r

/-- All of its instances pass, -/
theorem instances (hS : S'.Ok) (P : Generic S') : ∃ code, Program S' code ∧ ∀ m, Settles S' (P.D m) (P.T m) (P.body m) (code m) := by
  have each : ∀ m, ∃ e', Settles S' (P.D m) (P.T m) (P.body m) e' ∧ ∃ own keep inner a b r G', S'.top m = .fn own keep inner a b ∧
      (own = true → S'.isLin a = true) ∧ Checks S' (captured (S'.top m) [] ++ [param S' 1 own a]) [] e' r G' ∧ Keeps S' 1 own keep inner b r := by
    intro m
    obtain ⟨own, keep, inner, a, b, r, G', ht, hc, hk⟩ := P.checked m
    obtain ⟨e', r', G₂, se, ce, le, _⟩ := hc.inst hS (P.is m) (sane_body rfl) (captured_inst.snoc (param_inst (P.is m))) (fun _ h => h)
    refine ⟨e', se, _, keep, inner, _, _, r', G₂, by rw [P.top, ht]; rfl, fun h => ?_, by rw [P.top]; exact ce, Keeps.inst (P.is m) hk le⟩
    simp at h; exact h.2
  exact ⟨fun m => (each m).choose, fun m => (each m).choose_spec.2, fun m => (each m).choose_spec.1⟩

/-- so it's as safe as a program with none. -/
theorem generic_safety (hS : S'.Ok) (P : Generic S') : ∃ code, (∀ m, Settles S' (P.D m) (P.T m) (P.body m) (code m)) ∧
    ∀ {e r G}, Checks S' [] [] e r G → ∀ j, eval code j ⟨[], []⟩ [] e ≠ .fault := by
  obtain ⟨code, hp, hs⟩ := instances hS P
  exact ⟨code, hs, fun h => safety hS hp h⟩

/-! ## That it says something

  `keep : once a -> a`, which gives back what it's given, used with a node and with an
  Int. -/

def one : Sig where
  fields _ _ := (.int, .int)
  linear _ := true
  linVar _ := false
  flat _ := false
  top f := if f = 0 then .fn true false true (.data 0) (.data 0) else .fn false false true .int .int

/-- Where it's checked, with `a` a type variable that could be linear. -/
def anything : Sig where
  fields _ _ := (.int, .int)
  linear _ := true
  linVar _ := true
  flat _ := false
  top _ := .fn false false true .int .int

theorem one_ok : one.Ok := ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

def keeps : Generic one where
  sig _ := anything
  body _ := .var 1
  ty _ := .fn true false true (.var 0) (.var 0)
  θ m _ := if m = 0 then .data 0 else .int
  D _ d := d
  T _ _ := 1
  is m := ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, (fun _ h => by cases h), fun _ => rfl⟩
  top m := by by_cases h : m = 0 <;> simp [one, Ty.inst, h, Sig.isLin]
  checked _ := ⟨true, false, true, .var 0, .var 0, ⟨.var 0, true, [0], [0]⟩, [1], rfl,
    .take (i := 1) (e := ⟨.var 0, true, [0], [0]⟩) rfl rfl (by simp [Usable]) (by simp), rfl, rfl, by simp, by simp⟩

theorem keeps_safe : ∃ code, (∀ m, Settles one id (fun _ => 1) (.var 1) (code m)) ∧ ∀ {e r G}, Checks one [] [] e r G → ∀ j, eval code j ⟨[], []⟩ [] e ≠ .fault :=
  generic_safety one_ok keeps

/-- What the compiler once let through: `f : view a -> Int` gives what it views to `eat`,
    which is fine for an Int, but frees a node. -/
def eats : Nat → Tm := fun f => if f = 0 then .opened (.var 1) (.lit 0) (.lit 0) else .lett (.app (.top 0) (.var 1)) (.lit 1)
def bug : Tm := .lett (.con true true (.lit 1) (.lit 2)) (.lett (.app (.top 1) (.var 0)) (.app (.top 0) (.var 0)))
theorem bug_faults : eval eats 9 ⟨[], []⟩ [] bug = .fault := by simp [bug, eats, eval, look, alloc, Res.andThen]

/-- `f` was checked with an `a` that isn't linear, and so that's all it can be used with. -/
theorem Instance.only_ordinary (h : Instance S' S θ D T) {a} (ha : S.linVar a = false) : S'.isLin (θ a) = false := by
  cases hl : S'.isLin (θ a) with
  | false => rfl
  | true => rw [h.linVar a hl] at ha; cases ha

end Linear

#print axioms Linear.generic_safety
#print axioms Linear.keeps_safe

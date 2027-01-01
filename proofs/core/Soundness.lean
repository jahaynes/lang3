/-
  Programs that are well typed don't go wrong. `safety` says that running one:

  - never uses memory that's been freed, frees something twice, or gets stuck
  - leaves no linear cell in use but those in its result, so nothing linear is leaked
  - leaves the arenas as they were, and gives nothing that's in one that's been freed
  - does no IO, if its type says that it's pure.

  An error ends the program, and what was in use then stays so.
-/
import Language
namespace Core

variable {D : Data} {P : Prog} {R : Moves}

/-! ## What a value may need -/

/-- Its linear cells, each as many times as it's there. -/
def Val.ids : Val → Nat → Nat
  | .con (.lin l) _ fs, x => (if x = l then 1 else 0) + fs.ids x
  | .con (.rgn _) _ fs, x => fs.ids x
  | .clo _ _ _ env _ _ _, x => env.ids x
  | .cons v r, x => v.ids x + r.ids x
  | _, _ => 0

/-- All its ordinary memory is in arenas like this. -/
def Val.inside (A : Nat → Prop) : Val → Prop
  | .con (.lin _) _ fs => fs.inside A
  | .con (.rgn α) _ fs => A α ∧ fs.inside A
  | .clo α as _ env _ _ _ => A α ∧ (∀ a ∈ as, A a) ∧ env.inside A
  | .cons v r => v.inside A ∧ r.inside A
  | _ => True

theorem inside_lin {A l tag fs} : (Val.con (.lin l) tag fs).inside A ↔ fs.inside A := Iff.rfl

theorem Val.inside.mono {A B : Nat → Prop} (h : ∀ a, A a → B a) (v : Val) : v.inside A → v.inside B := by
  induction v with
  | int | fn | nil => exact id
  | con p _ _ ih => cases p with
    | lin => exact ih
    | rgn => exact fun x => ⟨h _ x.1, ih x.2⟩
  | clo _ _ _ _ _ _ _ ih => exact fun x => ⟨h _ x.1, fun a m => h _ (x.2.1 a m), ih x.2.2⟩
  | cons _ _ i j => exact fun x => ⟨i x.1, j x.2⟩

/-- When it's run, a program has no type variables left with anything known of them. -/
abbrev none' : Caps := fun _ _ => false

/-- What a function may have captured. -/
def capOk (D : Data) (loc : Bool) : Ty → Prop
  | .nil => True
  | .arg v t r => (if v then loc = true else has D .dup none' t = true) ∧ capOk D loc r
  | _ => False

/-- A value is of a type. This also does for lists of each. -/
inductive VT (D : Data) (P : Prog) : Val → Ty → Prop
  | int : VT D P (.int z) .int
  | nil : VT D P .nil .nil
  | cons : VT D P v t → VT D P vs r → VT D P (.cons v vs) (.arg b t r)
  | con : τ.isData d → VT D P fs (D.fieldsAt d tag τ) → (∀ α, p = .rgn α → D.lin d = false ∧ has D .dup none' (D.fieldsAt d tag τ)) →
      (∀ l, p = .lin l → D.lin d = true) → VT D P (.con p tag fs) τ
  | clo {ps : Nat → Ty} {ε' : Nat → Eff} {r : Nat → Ty} {S : Nat → List Slot} : VT D P env ct → capOk D loc' ct →
      (∀ j, j < m → HasTy D P none' Ψ as.length (params (ps j) ++ (group loc' ps ε' r 0 m ++ params ct)) (fs j) (r j) (ε' j) (S j)) →
      (∀ j, j < m → ∀ s ∈ S j, s.done D none') → (loc' = true → loc = true) → (∀ a ∈ ε' i, a ∈ ε) → DT D P none' [] δ (.many Ψ) →
      i < m → VT D P (.clo α as δ env m fs i) (.arr loc (ps i) ε (r i))
  | fn : P.code c = some b → HasTy D P none' Ψ 0 (params ps) b r ε' S → (∀ s ∈ S, s.done D none') → (∀ a ∈ ε', a ∈ ε) →
      DT D P none' [] δ (.many Ψ) → VT D P (.fn c δ) (.arr loc ps ε r)

/-! What a value is, by its type. -/

theorem VT.of_int {v} (h : VT D P v .int) : ∃ z, v = .int z := by
  cases h with
  | int => exact ⟨_, rfl⟩
  | con h => simp [Ty.isData] at h
theorem VT.of_nil {v} (h : VT D P v .nil) : v = .nil := by
  cases h with
  | nil => rfl
  | con h => simp [Ty.isData] at h
theorem VT.of_arg {v b t r} (h : VT D P v (.arg b t r)) : ∃ x xs, v = .cons x xs ∧ VT D P x t ∧ VT D P xs r := by
  cases h with
  | cons a b => exact ⟨_, _, rfl, a, b⟩
  | con h => simp [Ty.isData] at h

theorem VT.sub {v σ τ} (h : VT D P v σ) (s : Sub σ τ) : VT D P v τ := by
  cases s with
  | refl => exact h
  | arr hl hε => cases h with
    | con h => simp [Ty.isData] at h
    | clo a b c d e f g h => exact .clo a b c d (fun x => hl (e x)) (fun x m => hε _ (f x m)) g h
    | fn a b c d e => exact .fn a b c (fun x m => hε _ (d x m)) e

theorem isData_unique : ∀ {τ : Ty} {d d'}, τ.isData d → τ.isData d' → d = d'
  | .con _, _, _, a, b => by simp [Ty.isData] at a b; omega
  | .app f _, _, _, a, b | .eapp f _, _, _, a, b => isData_unique (τ := f) (by simpa only [Ty.isData] using a) (by simpa only [Ty.isData] using b)

/-! ## Type variables -/

theorem esub_sub {η : Nat → Eff} {ε ε' : Eff} (h : ∀ a ∈ ε, a ∈ ε') : ∀ a ∈ esub η ε, a ∈ esub η ε' := by
  intro a m
  simp only [esub, List.mem_flatMap] at m ⊢
  obtain ⟨x, hx, hm⟩ := m
  exact ⟨x, h _ hx, hm⟩

theorem esub_io {η : Nat → Eff} {ε : Eff} (h : .io ∈ ε) : .io ∈ esub η ε := by
  simp only [esub, List.mem_flatMap]
  exact ⟨_, h, by simp⟩

theorem esub_esub (η η' : Nat → Eff) (ε : Eff) : esub η' (esub η ε) = esub (fun e => esub η' (η e)) ε := by
  simp only [esub, List.flatMap_assoc]
  congr 1; funext a; cases a <;> simp

theorem Ty.sub_sub (θ θ' : Nat → Ty) (η η' : Nat → Eff) : ∀ t : Ty,
    (t.sub θ η).sub θ' η' = t.sub (fun a => (θ a).sub θ' η') (fun e => esub η' (η e))
  | .int | .nil | .var _ | .con _ => rfl
  | .app f a => by simp [Ty.sub, Ty.sub_sub θ θ' η η' f, Ty.sub_sub θ θ' η η' a]
  | .eapp f _ => by simp [Ty.sub, Ty.sub_sub θ θ' η η' f, esub_esub]
  | .arr _ a _ r => by simp [Ty.sub, Ty.sub_sub θ θ' η η' a, Ty.sub_sub θ θ' η η' r, esub_esub]
  | .arg _ a r => by simp [Ty.sub, Ty.sub_sub θ θ' η η' a, Ty.sub_sub θ θ' η η' r]

theorem has_sub {c Δ Δ' θ η} (h : ∀ a, has D c Δ (.var a) → has D c Δ' (θ a)) : ∀ {t : Ty}, has D c Δ t → has D c Δ' (t.sub θ η)
  | .int, x | .nil, x => x
  | .var a, x => h a x
  | .con _, x => x
  | .app _ _, x => by
    simp only [has, Ty.sub, Bool.and_eq_true] at x ⊢
    exact ⟨x.1, has_sub h x.2.1, has_sub h x.2.2⟩
  | .eapp _ _, x => by
    simp only [has, Ty.sub, Bool.and_eq_true] at x ⊢
    exact ⟨x.1, has_sub h x.2⟩
  | .arr _ _ _ _, x => x
  | .arg _ _ _, x => by
    simp only [has, Ty.sub, Bool.and_eq_true] at x ⊢
    exact ⟨x.1, has_sub h x.2.1, has_sub h x.2.2⟩

/-- A data type's own class, and its arguments'. -/
theorem has_data {c Δ d} (hc : c.isKind = false) : ∀ {t : Ty}, t.isData d → has D c Δ t → D.can d c ∧ ∀ i, has D c Δ (t.nth i)
  | .con _, h, x => by
    simp only [Ty.isData, beq_iff_eq] at h; subst h
    exact ⟨x, fun _ => by simp [Ty.nth, has, hc]⟩
  | .app f t, h, x => by
    simp only [has, Bool.and_eq_true] at x
    have := has_data hc (t := f) (by simpa only [Ty.isData] using h) x.2.1
    exact ⟨this.1, fun i => by cases i with | zero => exact x.2.2 | succ i => exact this.2 i⟩
  | .eapp f _, h, x => by
    simp only [has, Bool.and_eq_true] at x
    have := has_data hc (t := f) (by simpa only [Ty.isData] using h) x.2
    exact ⟨this.1, fun i => by simpa [Ty.nth] using this.2 i⟩

/-- What a data type has, its fields have. -/
theorem has_fields (hD : D.Ok) {c Δ d τ} (hc : c.isKind = false) (hd : τ.isData d) (h : has D c Δ τ) (tag : Bool) : has D c Δ (D.fieldsAt d tag τ) := by
  have := has_data hc hd h
  exact has_sub (fun a _ => this.2 a) (hD.fields d tag c hc this.1)

theorem owned_sub {θ η} : ∀ {t : Ty}, t.owned → (t.sub θ η).owned
  | .nil, _ => rfl
  | .arg _ _ _, x => by
    simp only [Ty.owned, Ty.sub, Bool.and_eq_true] at x ⊢
    exact ⟨x.1, owned_sub x.2⟩

def Slot.sub (θ : Nat → Ty) (η : Nat → Eff) : Slot → Slot
  | .own t => .own (t.sub θ η)
  | .view t => .view (t.sub θ η)
  | .gone => .gone

/-- This is what lets each top level be checked once: what's true of its body with
    type variables is true at any types that have the classes that it asks for. -/
structure Inst (D : Data) (Δ Δ' : Caps) (θ : Nat → Ty) : Prop where
  has : ∀ a c, Δ a c → has D c Δ' (θ a)
  drop : ∀ d, D.can d .dup → D.can d .drop

/-- Dup extends Drop. -/
theorem dup_drop (h : ∀ d, D.can d .dup → D.can d .drop) {Δ} : ∀ {t : Ty}, has D .dup Δ t → has D .drop Δ t
  | .int, _ | .nil, _ => rfl
  | .var _, x => by simp_all [Core.has]
  | .con d, x => h d x
  | .app f t, x => by
    simp only [Core.has, Bool.and_eq_true] at x ⊢
    exact ⟨rfl, dup_drop h (t := f) x.2.1, dup_drop h (t := t) x.2.2⟩
  | .eapp f _, x => by
    simp only [Core.has, Bool.and_eq_true] at x ⊢
    exact ⟨rfl, dup_drop h (t := f) x.2⟩
  | .arr _ _ _ _, x => by simpa [Core.has] using x
  | .arg _ t r, x => by
    simp only [Core.has, Bool.and_eq_true] at x ⊢
    exact ⟨rfl, dup_drop h (t := t) x.2.1, dup_drop h (t := r) x.2.2⟩

theorem Inst.at {Δ Δ' θ η c t} (i : Inst D Δ Δ' θ) (h : Core.has D c Δ t) : Core.has D c Δ' (Ty.sub θ η t) :=
  has_sub (fun a x => by
    simp only [Core.has, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at x
    rcases x with x | ⟨rfl, x⟩
    · exact i.has a c x
    · exact dup_drop i.drop (i.has a _ x)) h

theorem sub_sub' {σ τ : Ty} (θ η) (h : Sub σ τ) : Sub (σ.sub θ η) (τ.sub θ η) := by
  cases h with
  | refl => exact .refl
  | arr a b => exact .arr a (esub_sub b)


theorem params_sub (θ η) : ∀ {t : Ty}, t.isList → params (t.sub θ η) = (params t).map (Slot.sub θ η)
  | .nil, _ => rfl
  | .arg v _ _, h => by
    simp only [Ty.isList] at h
    cases v <;> simp [Ty.sub, params, Slot.sub, params_sub θ η h]

theorem views_sub (θ η) : ∀ {t : Ty}, t.isList → views (t.sub θ η) = (views t).map (Slot.sub θ η)
  | .nil, _ => rfl
  | .arg _ _ _, h => by
    simp only [Ty.isList] at h
    simp [Ty.sub, views, Slot.sub, views_sub θ η h]

theorem owned_isList : ∀ {t : Ty}, t.owned → t.isList
  | .nil, _ => rfl
  | .arg _ _ r, h => by
    simp only [Ty.owned, Bool.and_eq_true] at h
    exact owned_isList (t := r) h.2

theorem isList_sub {θ η} : ∀ {t : Ty}, t.isList → (t.sub θ η).isList
  | .nil, _ => rfl
  | .arg _ _ r, h => isList_sub (t := r) (by simpa only [Ty.isList] using h)

theorem isData_sub {θ η d} : ∀ {t : Ty}, t.isData d → (t.sub θ η).isData d
  | .con _, h => h
  | .app f _, h => isData_sub (t := f) (by simpa only [Ty.isData] using h)
  | .eapp f _, h => isData_sub (t := f) (by simpa only [Ty.isData] using h)

theorem nth_sub (θ η) {d} : ∀ {t : Ty}, t.isData d → ∀ i, (t.nth i).sub θ η = (t.sub θ η).nth i
  | .con _, _, _ => rfl
  | .app _ _, _, 0 => rfl
  | .app f _, h, i + 1 => nth_sub θ η (t := f) (by simpa only [Ty.isData] using h) i
  | .eapp f _, h, i => by simpa [Ty.nth, Ty.sub] using nth_sub θ η (t := f) (by simpa only [Ty.isData] using h) i

theorem enth_sub (θ η) {d} : ∀ {t : Ty}, t.isData d → ∀ i, esub η (t.enth i) = (t.sub θ η).enth i
  | .con _, _, _ => rfl
  | .eapp _ _, _, 0 => rfl
  | .eapp f _, h, i + 1 => enth_sub θ η (t := f) (by simpa only [Ty.isData] using h) i
  | .app f _, h, i => by simpa [Ty.enth, Ty.sub] using enth_sub θ η (t := f) (by simpa only [Ty.isData] using h) i

theorem fieldsAt_sub (θ η) {d tag} {τ : Ty} (h : τ.isData d) : (D.fieldsAt d tag τ).sub θ η = D.fieldsAt d tag (τ.sub θ η) := by
  simp only [Data.fieldsAt, Ty.sub_sub]
  congr 1
  · funext a; exact nth_sub θ η h a
  · funext e; exact enth_sub θ η h e

/-! ### A data type, or its twin -/

theorem hd_isData {d} : ∀ {t : Ty}, t.isData d → t.hd = .con d
  | .con _, h => by simp only [Ty.isData, beq_iff_eq] at h; subst h; rfl
  | .app f _, h | .eapp f _, h => hd_isData (t := f) (by simpa only [Ty.isData] using h)
theorem isData_hd {d} : ∀ {t : Ty}, t.hd = .con d → t.isData d
  | .con _, h => by simp only [Ty.hd, Ty.con.injEq] at h; simp [Ty.isData, h]
  | .app f _, h | .eapp f _, h => isData_hd (t := f) (by simpa only [Ty.hd] using h)

theorem put_self (d θ η) : ∀ t : Ty, t.put d (.con d) θ η = t.sub θ η
  | .int | .nil | .var _ => rfl
  | .con e => by simp only [Ty.put, Ty.sub]; split <;> simp_all
  | .app f t => by simp [Ty.put, Ty.sub, put_self d θ η f, put_self d θ η t]
  | .eapp f _ => by simp [Ty.put, Ty.sub, put_self d θ η f]
  | .arr _ p _ r => by simp [Ty.put, Ty.sub, put_self d θ η p, put_self d θ η r]
  | .arg _ t r => by simp [Ty.put, Ty.sub, put_self d θ η t, put_self d θ η r]

theorem put_sub (k h) (θ θ' : Nat → Ty) (η η' : Nat → Eff) : ∀ t : Ty,
    (t.put k h θ η).sub θ' η' = t.put k (h.sub θ' η') (fun a => (θ a).sub θ' η') (fun e => esub η' (η e))
  | .int | .nil | .var _ => rfl
  | .con e => by simp only [Ty.put]; split <;> rfl
  | .app f t => by simp [Ty.put, Ty.sub, put_sub k h θ θ' η η' f, put_sub k h θ θ' η η' t]
  | .eapp f _ => by simp [Ty.put, Ty.sub, put_sub k h θ θ' η η' f, esub_esub]
  | .arr _ p _ r => by simp [Ty.put, Ty.sub, put_sub k h θ θ' η η' p, put_sub k h θ θ' η η' r, esub_esub]
  | .arg _ t r => by simp [Ty.put, Ty.sub, put_sub k h θ θ' η η' t, put_sub k h θ θ' η η' r]

theorem put_owned {k h θ η} : ∀ {t : Ty}, t.owned → (t.put k h θ η).owned
  | .nil, _ => rfl
  | .arg _ _ _, x => by
    simp only [Ty.owned, Ty.put, Bool.and_eq_true] at x ⊢
    exact ⟨x.1, put_owned x.2⟩

/-- Once it's known which it is, its fields are that one's. -/
theorem fields_kind {d tag} {τ : Ty} (h : τ.isData d) : D.fieldsAs d tag τ = D.fieldsAt d tag τ := by
  simp only [Data.fieldsAs, Data.fieldsAt, hd_isData h, put_self]

/-- Something with no arguments of its own. -/
def Ty.atom : Ty → Prop
  | .con _ | .var _ => True
  | _ => False

theorem hd_sub {θ η g} (ha : (θ g).atom) : ∀ {t : Ty}, t.hd = .var g → (t.sub θ η).hd = θ g
  | .var _, h => by
    simp only [Ty.hd, Ty.var.injEq] at h; subst h
    simp only [Ty.sub]; revert ha; cases θ _ <;> simp [Ty.atom, Ty.hd]
  | .app f _, h | .eapp f _, h => hd_sub ha (t := f) (by simpa only [Ty.hd] using h)
theorem nth_sub_var {θ η g} (ha : (θ g).atom) : ∀ {t : Ty}, t.hd = .var g → ∀ i, (t.nth i).sub θ η = (t.sub θ η).nth i
  | .var _, h, _ => by
    simp only [Ty.hd, Ty.var.injEq] at h; subst h
    simp only [Ty.sub, Ty.nth]; revert ha; cases θ _ <;> simp [Ty.atom, Ty.nth]
  | .app _ _, _, 0 => rfl
  | .app f _, h, i + 1 => nth_sub_var ha (t := f) (by simpa only [Ty.hd] using h) i
  | .eapp f _, h, i => by simpa [Ty.nth, Ty.sub] using nth_sub_var ha (t := f) (by simpa only [Ty.hd] using h) i
theorem enth_sub_var {θ η g} (ha : (θ g).atom) : ∀ {t : Ty}, t.hd = .var g → ∀ i, esub η (t.enth i) = (t.sub θ η).enth i
  | .var _, h, _ => by
    simp only [Ty.hd, Ty.var.injEq] at h; subst h
    simp only [Ty.sub, Ty.enth]; revert ha; cases θ _ <;> simp [Ty.atom, Ty.enth, esub]
  | .eapp _ _, _, 0 => rfl
  | .eapp f _, h, i + 1 => enth_sub_var ha (t := f) (by simpa only [Ty.hd] using h) i
  | .app f _, h, i => by simpa [Ty.enth, Ty.sub] using enth_sub_var ha (t := f) (by simpa only [Ty.hd] using h) i

theorem fieldsAs_sub {θ η g} (ha : (θ g).atom) {k tag} {τ : Ty} (h : τ.hd = .var g) : (D.fieldsAs k tag τ).sub θ η = D.fieldsAs k tag (τ.sub θ η) := by
  simp only [Data.fieldsAs, put_sub, hd_sub ha h, h]
  congr 1
  · funext a; exact nth_sub_var ha h a
  · funext e; exact enth_sub_var ha h e

/-- What's of a kind is a data type that is, or a variable that is. -/
theorem kind_cases {Δ k} : ∀ {t : Ty}, has D (.kind k) Δ t → (∃ d, t = .con d ∧ D.can d (.kind k)) ∨ ∃ g, t = .var g ∧ Δ g (.kind k)
  | .con d, h => .inl ⟨d, rfl, h⟩
  | .var g, h => .inr ⟨g, rfl, by simpa [has] using h⟩
  | .int, h | .nil, h | .app _ _, h | .eapp _ _, h | .arr _ _ _ _, h | .arg _ _ _, h => by simp [has] at h

theorem kind_atom {Δ k} {t : Ty} (h : has D (.kind k) Δ t) : t.atom := by
  rcases kind_cases h with ⟨_, e, _⟩ | ⟨_, e, _⟩ <;> rw [e] <;> trivial
theorem fieldsAs_isList (hD : D.Ok) {k tag τ} : (D.fieldsAs k tag τ).isList := owned_isList (put_owned (hD.owned _ _))

section
variable {Δ Δ' : Caps} {θ : Nat → Ty} {η : Nat → Eff}

theorem flats_sub {θ η} (I : Inst D Δ Δ' θ) : ∀ {bs t}, flats D Δ bs t → flats D Δ' bs (t.sub θ η)
  | [], .nil, _ => rfl
  | b :: bs, .arg _ t r, h => by
    simp only [flats, Ty.sub, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
    exact ⟨h.1.imp id I.at, flats_sub I h.2⟩
theorem flats_fields {θ η d tag bs} {τ : Ty} (I : Inst D Δ Δ' θ) (l : τ.isData d) (h : flats D Δ bs (D.fieldsAt d tag τ)) :
    flats D Δ' bs (D.fieldsAt d tag (τ.sub θ η)) := by
  rw [← fieldsAt_sub θ η l]; exact flats_sub I h

theorem get_sub {Γ : List Slot} {i : Nat} {s : Slot} (h : Γ[i]? = some s) : (Γ.map (Slot.sub θ η))[i]? = some (s.sub θ η) := by simp [h]

theorem Use.sub (I : Inst D Δ Δ' θ) (h : Use D Δ Γ i τ Γ') :
    Use D Δ' (Γ.map (Slot.sub θ η)) i (τ.sub θ η) (Γ'.map (Slot.sub θ η)) := by
  cases h with
  | dup a b c => exact .dup (a.imp get_sub get_sub) (sub_sub' θ η b) (I.at c)
  | move a b => rw [List.map_set]; exact .move (get_sub a) (sub_sub' θ η b)

theorem See.sub (h : See Γ i τ) : See (Γ.map (Slot.sub θ η)) i (τ.sub θ η) := by
  cases h with
  | mk a b => exact .mk (a.imp get_sub get_sub) (sub_sub' θ η b)

theorem Args.sub (I : Inst D Δ Δ' θ) (h : Args D Δ Γ' Γ xs ps) :
    Args D Δ' (Γ'.map (Slot.sub θ η)) (Γ.map (Slot.sub θ η)) xs (ps.sub θ η) := by
  induction h with
  | nil => exact .nil
  | own a _ ih => exact .own (a.sub I) ih
  | view a _ ih => exact .view a.sub ih

theorem Captures.sub (I : Inst D Δ Δ' θ) (h : Captures D Δ loc Γ m ct) :
    Captures D Δ' loc (Γ.map (Slot.sub θ η)) m (ct.sub θ η) := by
  induction h with
  | nil => exact .nil
  | skip _ ih => exact .skip ih
  | dup a b _ ih => exact .dup (a.imp (congrArg _) (congrArg _)) (I.at b) ih
  | view a _ ih => exact .view a ih

theorem Captures.isList (h : Captures D Δ loc Γ m ct) : ct.isList := by
  induction h <;> simp_all [Ty.isList]

theorem done_sub (I : Inst D Δ Δ' θ) {S : List Slot} (h : ∀ s ∈ S, s.done D Δ) :
    ∀ s ∈ S.map (Slot.sub θ η), s.done D Δ' := by
  intro s m
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 m
  have := h t ht
  cases t with
  | own t => exact I.at this
  | _ => rfl

theorem group_length {loc ps ε r} : ∀ {m i}, (group loc ps ε r i m).length = m
  | 0, _ => rfl
  | m + 1, i => by simp [group, group_length (m := m)]
theorem group_sub (θ η) {loc ps ε r} : ∀ {m i}, (group loc ps ε r i m).map (Slot.sub θ η) =
    group loc (fun j => (ps j).sub θ η) (fun j => esub η (ε j)) (fun j => (r j).sub θ η) i m
  | 0, _ => rfl
  | m + 1, i => by cases loc <;> simp [group, group_sub θ η (m := m), Slot.sub, Ty.sub]

theorem fields_isList (hD : D.Ok) {d tag τ} : (D.fieldsAt d tag τ).isList :=
  owned_isList (owned_sub (hD.owned d tag))

theorem params_length_sub (θ η) {t : Ty} (h : t.isList) : (params (t.sub θ η)).length = (params t).length := by
  simp [params_sub θ η h]
theorem views_length_sub (θ η) {t : Ty} (h : t.isList) : (views (t.sub θ η)).length = (views t).length := by
  simp [views_sub θ η h]

def Goal.sub (θ : Nat → Ty) (η : Nat → Eff) : Goal → Goal
  | .one c τ => .one c (τ.sub θ η)
  | .many ps => .many (ps.map (psub θ η))

theorem psub_psub (θ θ' : Nat → Ty) (η η' : Nat → Eff) (ps : List Pred) :
    (ps.map (psub θ η)).map (psub θ' η') = ps.map (psub (fun a => (θ a).sub θ' η') (fun e => esub η' (η e))) := by
  simp [psub, Ty.sub_sub]

theorem DT.sub {d g} (I : Inst D Δ Δ' θ) (h : DT D P Δ Ψ d g) : DT D P Δ' (Ψ.map (psub θ η)) d (g.sub θ η) := by
  induction h with
  | param a => exact .param (by simp [a, psub])
  | inst θ' η' a b _ ih =>
    simp only [Goal.sub, Ty.sub_sub]
    exact .inst _ _ a (fun x c h => I.at (b x c h)) (by simpa only [Goal.sub, psub_psub] using ih)
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j

/-- Whatever type checks with type variables does at any types and effects for them. -/
theorem HasTy.sub (hD : D.Ok) (I : Inst D Δ Δ' θ) (h : HasTy D P Δ Ψ n Γ e τ ε Γ') :
    HasTy D P Δ' (Ψ.map (psub θ η)) n (Γ.map (Slot.sub θ η)) e (τ.sub θ η) (esub η ε) (Γ'.map (Slot.sub θ η)) := by
  induction h with
  | var a => exact .var (a.sub I)
  | lit => exact .lit
  | arith a b => exact .arith a.sub b.sub
  | say a b => exact .say a.sub (esub_io b)
  | glob θ' η' a b c =>
    simp only [Ty.sub, Ty.sub_sub, esub_esub]
    exact .glob _ _ a (fun x c h => I.at (b x c h)) (by simpa only [Goal.sub, psub_psub] using c.sub (η := η) I)
  | top θ' η' a b c =>
    simp only [Ty.sub_sub]
    exact .top _ _ a (fun x c h => I.at (b x c h)) (by simpa only [Goal.sub, psub_psub] using c.sub (η := η) I)
  | meth θ' η' a b c d =>
    simp only [Ty.sub, Ty.sub_sub, esub_esub]
    exact .meth (fun a => (θ' a).sub θ η) _ (a.sub (η := η) I) b (fun x k h => I.at (c x k h)) (by simpa only [Goal.sub, psub_psub] using d.sub (η := η) I)
  | lam k l a _ d ih =>
    have := ih
    simp only [List.map_append, List.map_cons, ← params_sub θ η l, ← params_sub θ η a.isList] at this
    exact .lam k (isList_sub l) (a.sub I) this (done_sub I d)
  | locl k l a _ d _ d' ih ih' =>
    have := ih
    simp only [List.map_append, List.map_cons, ← params_sub θ η l, ← params_sub θ η a.isList] at this
    exact .locl k (isList_sub l) (a.sub I) this (done_sub I d) ih' (done_sub I (S := [_]) (by simpa using d') _ (List.mem_singleton.2 rfl))
  | group k l a _ d _ e d' ih ih' =>
    simp only [List.map_append, group_sub] at ih'
    refine .group (S := fun i => (_ : Nat → List Slot) i |>.map (Slot.sub θ η)) k (fun i h => isList_sub (l i h)) (a.sub I) (fun i h => ?_) (fun i h => done_sub I (d i h)) ih' (by simpa using e) (done_sub I d')
    have := ih i h
    simpa only [List.map_append, group_sub, ← params_sub θ η (l i h), ← params_sub θ η a.isList] using this
  | app a b c d => exact .app a.sub (esub_sub b) c (d.sub I)
  | call θ' η' a b c e k d q =>
    have d := d.sub (η := η) I
    rw [Ty.sub_sub] at d ⊢
    exact .call _ _ a (fun x c h => I.at (b x c h)) (by simpa only [Goal.sub, psub_psub] using c.sub (η := η) I)
      (by rw [← esub_esub]; exact esub_sub e) k d q
  | con l a k => exact .con (isData_sub l) (by rw [← fieldsAt_sub θ η l]; exact a.sub I) (k.imp id fun k => by rw [← fieldsAt_sub θ η l]; exact I.at k)
  | «open» l k u u' a _ c d _ c' d' ih ih' =>
    simp only [List.map_append, ← params_sub θ η (fields_isList hD), fieldsAt_sub θ η l] at ih ih'
    refine .open (isData_sub l) k (flats_fields I l u) (flats_fields I l u') (a.sub I) ih ?_ (done_sub I d) ih' ?_ (done_sub I d')
    · rw [← fieldsAt_sub θ η l, params_length_sub θ η (fields_isList hD)]; simpa using c
    · rw [← fieldsAt_sub θ η l, params_length_sub θ η (fields_isList hD)]; simpa using c'
  | look l u u' a _ c d _ c' d' ih ih' =>
    simp only [List.map_append, ← views_sub θ η (fields_isList hD), fieldsAt_sub θ η l] at ih ih'
    refine .look (isData_sub l) (flats_fields I l u) (flats_fields I l u') (get_sub a) ih ?_ (done_sub I d) ih' ?_ (done_sub I d')
    · rw [← fieldsAt_sub θ η l, views_length_sub θ η (fields_isList hD)]; simpa using c
    · rw [← fieldsAt_sub θ η l, views_length_sub θ η (fields_isList hD)]; simpa using c'
  | lookAny l hk a u u' _ c d _ c' d' ih ih' =>
    have ha := kind_atom (I.has _ _ hk)
    have u := fun e he => flats_sub (η := η) I (u e he)
    have u' := fun e he => flats_sub (η := η) I (u' e he)
    have c := fun e he => (c e he).trans (views_length_sub θ η (fieldsAs_isList hD)).symm
    have c' := fun e he => (c' e he).trans (views_length_sub θ η (fieldsAs_isList hD)).symm
    simp only [List.map_append, ← views_sub θ η (fieldsAs_isList hD)] at ih ih'
    simp only [fieldsAs_sub ha l] at u u' c c' ih ih'
    rcases kind_cases (I.has _ _ hk) with ⟨d₁, e, x⟩ | ⟨g', e, x⟩
    · have l' := isData_hd ((hd_sub (η := η) ha l).trans e)
      have u := u d₁ x; have u' := u' d₁ x; have c := c d₁ x; have c' := c' d₁ x; have ih := ih d₁ x; have ih' := ih' d₁ x
      simp only [fields_kind l'] at u u' c c' ih ih'
      exact .look l' u u' (get_sub a) ih (by simpa using c) (done_sub I (d d₁ x)) ih' (by simpa using c') (done_sub I (d' d₁ x))
    · exact .lookAny (S₁ := fun e => (_ : Nat → List Slot) e |>.map (Slot.sub θ η)) (S₂ := fun e => (_ : Nat → List Slot) e |>.map (Slot.sub θ η))
        (by rw [hd_sub ha l, e]) x (get_sub a) u u' ih (fun e he => by simpa using c e he) (fun e he => done_sub I (d e he))
        ih' (fun e he => by simpa using c' e he) (fun e he => done_sub I (d' e he))
  | ifz a _ _ ih ih' => exact .ifz a.sub ih ih'
  | lett _ _ d f ih ih' => exact .lett ih ih' (done_sub I (S := [_]) (by simpa using d) _ (List.mem_singleton.2 rfl)) (fun e => I.at (f e))
  | arena _ a ih => exact .arena ih (a.imp I.at id)
  | lend a _ b ih =>
    simp only [List.map_set] at ih
    exact .lend (get_sub a) ih (get_sub b)
  | drop a b => rw [List.map_set]; exact .drop (get_sub a) (I.at b)
  | copy a b => exact .copy a.sub (I.at b)
  | error => exact .error
end

/-- What a body does at its signature's type variables, it does at any types that have what the
    signature asks for. -/
theorem Scheme.Ok.at (hD : D.Ok) {σ : Scheme} {b θ η Δ} (h : σ.Ok D P b) (hc : ∀ a c, σ.caps a c → has D c Δ (θ a)) :
    ∃ S, HasTy D P Δ (σ.preds.map (psub θ η)) 0 (params (σ.ps.sub θ η)) b (σ.r.sub θ η) (esub η σ.ε) S ∧ ∀ s ∈ S, s.done D Δ := by
  obtain ⟨l, S, t, d⟩ := h
  exact ⟨S.map (Slot.sub θ η), params_sub θ η l ▸ t.sub hD ⟨hc, hD.drop⟩, done_sub ⟨hc, hD.drop⟩ d⟩

/-- A signature with `t` for its type variable `a`. -/
def Scheme.pin (σ : Scheme) (a : Nat) (t : Ty) : Scheme :=
  let θ : Nat → Ty := fun b => if b = a then t else .var b
  { caps := σ.caps, preds := σ.preds.map (psub θ fun e => [.var e]), ps := σ.ps.sub θ fun e => [.var e]
    ε := esub (fun e => [.var e]) σ.ε, r := σ.r.sub θ fun e => [.var e] }

/-- **A body that's checked once with a `view T` is right for the ordinary T, and for the linear one.** `a` is the type
    variable that the T of `view T` is short for. All that's asked of it is to be of T's kind, so `d` can be either of
    them. T is any data type that has a twin: a `List`, or something with no arguments, as `Bytes` is. -/
theorem view_either (hD : D.Ok) {σ : Scheme} {b : Tm} {a k d : Nat} (h : σ.Ok D P b) (ha : ∀ c, σ.caps a c → c = .kind k)
    (hd : D.can d (.kind k)) : (σ.pin a (.con d)).Ok D P b := by
  refine ⟨isList_sub h.1, h.at hD fun b c hc => ?_⟩
  by_cases e : b = a
  · subst e; cases ha c hc; simpa [has] using hd
  · simp only [e, ite_false, has, Bool.or_eq_true]; exact .inl hc

/-! ## Dictionaries -/

theorem DT.get {Δ Ψ Ψ' δ i c τ} (h : DT D P Δ Ψ δ (.many Ψ')) (hi : Ψ'[i]? = some (c, τ)) : DT D P Δ Ψ (δ.get i) (.one c τ) := by
  generalize hg : Goal.many Ψ' = g at h
  induction h generalizing Ψ' i with
  | param | inst => cases hg
  | nil => cases hg; simp at hi
  | cons a _ _ ih => cases hg; cases i with
    | zero => simp at hi; obtain ⟨rfl, rfl⟩ := hi; exact a
    | succ i => exact ih (by simpa using hi) rfl

/-- With what a function was given, its dictionaries only need what its caller has. When a
    program is running that's nothing, so none are unknown. -/
theorem DT.close {Δ Ψ Ψ' d g δ} (h : DT D P Δ Ψ d g) (hδ : DT D P Δ Ψ' δ (.many Ψ)) : DT D P Δ Ψ' (d.sub δ) g := by
  induction h with
  | param a => exact hδ.get a
  | inst θ η a b _ ih => exact .inst θ η a b ih
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j

theorem DT.append {Δ Ψ d e ps qs} (h : DT D P Δ Ψ d (.many ps)) (h' : DT D P Δ Ψ e (.many qs)) : DT D P Δ Ψ (d.append e) (.many (ps ++ qs)) := by
  generalize hg : Goal.many ps = g at h
  induction h generalizing ps with
  | param | inst => cases hg
  | nil => cases hg; exact h'
  | cons a _ _ ih => cases hg; exact .cons a (ih rfl)

/-! ### Classes that extend others

    A signature that asks for a class is given what the class extends as well: `Ord a =>` is
    short for `(Ord a, Eq a) =>`. Whoever has the first has the second, so a caller never
    has to know that it's asked for more than was written. -/

/-- What's in scope includes what it extends. -/
def Closed (D : Data) (P : Prog) (Δ : Caps) (Ψ : List Pred) : Prop :=
  ∀ c τ, (c, τ) ∈ Ψ → (∀ c' ∈ P.supers c, (c', τ) ∈ Ψ) ∧ ∀ k ∈ P.scaps c, has D k Δ τ

/-- c is c', or extends it, or something that extends it. -/
inductive Extends (P : Prog) : Nat → Nat → Prop
  | refl : Extends P c c
  | step : c₁ ∈ P.supers c → Extends P c₁ c₂ → Extends P c c₂

theorem DT.super (hD : D.Ok) (hP : P.Ok D) {Δ Ψ d c c' τ} (hΨ : Closed D P Δ Ψ) (h : DT D P Δ Ψ d (.one c τ)) (hc : c' ∈ P.supers c) :
    ∃ d', DT D P Δ Ψ d' (.one c' τ) := by
  cases h with
  | param a =>
    obtain ⟨i, a⟩ := List.mem_iff_getElem?.1 ((hΨ _ _ (List.mem_of_getElem? a)).1 _ hc)
    exact ⟨_, .param a⟩
  | inst θ η a b ds =>
    obtain ⟨d, h⟩ := hP.super _ _ a _ hc
    exact ⟨_, (h.sub (η := η) ⟨b, hD.drop⟩).close ds⟩

theorem DT.extends (hD : D.Ok) (hP : P.Ok D) {Δ Ψ c c' τ} (hΨ : Closed D P Δ Ψ) (hc : Extends P c c') :
    ∀ {d}, DT D P Δ Ψ d (.one c τ) → ∃ d', DT D P Δ Ψ d' (.one c' τ) := by
  induction hc with
  | refl => exact fun h => ⟨_, h⟩
  | step a _ ih => exact fun h => (h.super hD hP hΨ a).elim fun _ h => ih h

/-- What has a class has what that extends of Drop, Dup and Copy. -/
theorem DT.scaps (hD : D.Ok) (hP : P.Ok D) {Δ Ψ d c c' k τ} (hΨ : Closed D P Δ Ψ) (h : DT D P Δ Ψ d (.one c τ)) (hc : Extends P c c') (hk : k ∈ P.scaps c') :
    has D k Δ τ := by
  obtain ⟨_, h⟩ := h.extends hD hP hΨ hc
  cases h with
  | param a => exact (hΨ _ _ (List.mem_of_getElem? a)).2 _ hk
  | inst θ η a b _ => exact Inst.at (Δ := _) ⟨b, hD.drop⟩ (hP.scaps _ _ a _ hk)

/-- So if a signature's classes are `ps`, and what's asked for is `qs`, which are only those
    and what they extend, then whoever has `ps` has all of `qs`. -/
theorem DT.enough (hD : D.Ok) (hP : P.Ok D) {Δ Ψ} {ps qs : List Pred} (hΨ : Closed D P Δ Ψ) (h : ∀ p ∈ ps, ∃ d, DT D P Δ Ψ d (.one p.1 p.2)) :
    (∀ q ∈ qs, ∃ p ∈ ps, p.2 = q.2 ∧ Extends P p.1 q.1) → ∃ ds, DT D P Δ Ψ ds (.many qs) := by
  induction qs with
  | nil => exact fun _ => ⟨_, .nil⟩
  | cons q qs ih =>
    intro hq
    obtain ⟨ds, hds⟩ := ih fun q m => hq q (List.mem_cons_of_mem _ m)
    obtain ⟨p, m, e, x⟩ := hq q (List.mem_cons_self ..)
    obtain ⟨_, hp⟩ := h p m
    obtain ⟨_, hd⟩ := hp.extends hD hP hΨ x
    exact ⟨_, .cons (e ▸ hd) hds⟩

/-- What a declared instance's method is at the types that it's used at. -/
def meet (θ θ' : Nat → Ty) : Nat → Ty := fun a => if a % 2 = 0 then θ (a / 2) else θ' (a / 2)
def emeet (η η' : Nat → Eff) : Nat → Eff := fun e => if e % 2 = 0 then η (e / 2) else η' (e / 2)

theorem evens_meet {θ θ' : Nat → Ty} {η η' : Nat → Eff} (t : Ty) : (t.sub evens eevens).sub (meet θ θ') (emeet η η') = t.sub θ η := by
  rw [Ty.sub_sub]; congr 1
  · funext a; simp [evens, Ty.sub, meet]
  · funext e; simp [eevens, esub, emeet]

theorem self_meet {I : Instance} {θ θ' : Nat → Ty} {η η' : Nat → Eff} (h : θ' 0 = I.head.sub θ η) (t : Ty) :
    (t.sub I.self eodds).sub (meet θ θ') (emeet η η') = t.sub θ' η' := by
  rw [Ty.sub_sub]; congr 1
  · funext a
    simp only [Instance.self]
    split
    · subst a; rw [evens_meet, h]
    · simp only [Ty.sub, meet]
      rw [ite_eq_right (by omega)]; congr 1; omega
  · funext e
    simp only [eodds, esub, List.flatMap_cons, List.flatMap_nil, List.append_nil, emeet]
    rw [ite_eq_right (by omega)]; congr 1; omega

theorem self_emeet {η η' : Nat → Eff} (ε : Eff) : esub (emeet η η') (esub eodds ε) = esub η' ε := by
  rw [esub_esub]; congr 1; funext e
  simp only [eodds, esub, List.flatMap_cons, List.flatMap_nil, List.append_nil, emeet]
  rw [ite_eq_right (by omega)]; congr 1; omega

/-! ## What's owned, and what's in use -/

/-- The linear cells that a block has to use up. -/
def owns : List Slot → Val → Nat → Nat
  | .own _ :: Γ, .cons v e, x => v.ids x + owns Γ e x
  | _ :: Γ, .cons _ e, x => owns Γ e x
  | _, _, _ => 0

/-- `F` is the linear cells that belong to whoever is waiting for this. They stay as they
    are, so it's these that can be viewed. -/
def SlotOk (D : Data) (P : Prog) (live : List Nat) (F : Nat → Nat) : Slot → Val → Prop
  | .own t, v => VT D P v t ∧ v.inside (· ∈ live)
  | .view t, v => VT D P v t ∧ v.inside (· ∈ live) ∧ ∀ x, 0 < v.ids x → 0 < F x
  | .gone, _ => True

def Good (D : Data) (P : Prog) (live : List Nat) (F : Nat → Nat) : List Slot → Val → Prop
  | [], .nil => True
  | s :: Γ, .cons v e => SlotOk D P live F s v ∧ Good D P live F Γ e
  | _, _ => False

/-- Nothing is changed by running something but that some of it has been used up. -/
def Shrinks (Γ Γ' : List Slot) : Prop :=
  Γ'.length = Γ.length ∧ ∀ (i : Nat) (s : Slot), Γ'[i]? = some s → s = .gone ∨ Γ[i]? = some s

/-- What a top-level value is once it's been made: in arena 0, and right for every type that it's used
    at, though it was only made once. -/
def TopOk (D : Data) (P : Prog) (g : Nat) (δ : Dict) (v : Val) : Prop :=
  v.inside (· = 0) ∧ ∃ σ b, P.top g = some (σ, b) ∧ ∀ θ η, (∀ a c, σ.caps a c → has D c none' (θ a)) →
    DT D P none' [] δ (.many (σ.preds.map (psub θ η))) → VT D P v (σ.r.sub θ η)

structure St.Ok (D : Data) (P : Prog) (s : St) : Prop where
  live : ∀ α ∈ s.live, α < s.next
  once : ∀ x, s.heap x ≤ 1
  fresh : ∀ x, s.fresh ≤ x → s.heap x = 0
  /-- Arena 0 is never freed. -/
  root : 0 ∈ s.live
  tops : ∀ g δ v, s.tops g δ = .done v → TopOk D P g δ v

theorem Shrinks.refl (Γ : List Slot) : Shrinks Γ Γ := ⟨rfl, fun _ _ h => .inr h⟩
theorem Shrinks.trans {a b c : List Slot} (h : Shrinks a b) (h' : Shrinks b c) : Shrinks a c :=
  ⟨h'.1.trans h.1, fun i s x => (h'.2 i s x).elim .inl (h.2 i s)⟩
theorem Shrinks.set (Γ : List Slot) (i) : Shrinks Γ (Γ.set i .gone) := by
  refine ⟨by simp, fun j s h => ?_⟩
  rw [List.getElem?_set] at h
  split at h
  · split at h <;> simp_all
  · exact .inr h
theorem Shrinks.tail {s s' : Slot} {Γ Γ'} (h : Shrinks (s :: Γ) (s' :: Γ')) : Shrinks Γ Γ' :=
  ⟨by simpa using h.1, fun i t x => by simpa using h.2 (i + 1) t (by simpa using x)⟩
theorem Shrinks.drop {S : List Slot} : ∀ {T : List Slot} {Γ Γ'}, S.length = T.length → Shrinks (T ++ Γ) (S ++ Γ') → Shrinks Γ Γ' := by
  induction S with
  | nil => intro T Γ Γ' l h; cases T <;> simp_all
  | cons s S ih => intro T Γ Γ' l h; cases T with
    | nil => simp at l
    | cons t T => exact ih (by simpa using l) h.tail

theorem SlotOk.mono {live F F' s v} (h : ∀ x, 0 < F x → 0 < F' x) (g : SlotOk D P live F s v) : SlotOk D P live F' s v := by
  cases s with
  | view => exact ⟨g.1, g.2.1, fun x p => h x (g.2.2 x p)⟩
  | _ => exact g

theorem Good.mono {live F F'} (h : ∀ x, 0 < F x → 0 < F' x) : ∀ {Γ env}, Good D P live F Γ env → Good D P live F' Γ env
  | [], .nil, _ => trivial
  | _ :: _, .cons _ _, g => ⟨g.1.mono h, g.2.mono h⟩

theorem Good.get {live F} : ∀ {Γ env i s}, Good D P live F Γ env → Γ[i]? = some s → ∃ v, env.get i = some v ∧ SlotOk D P live F s v
  | _ :: _, .cons v _, 0, _, g, h => by simp at h; subst h; exact ⟨v, rfl, g.1⟩
  | _ :: _, .cons _ _, i + 1, _, g, h => by simpa [Val.get] using Good.get g.2 (by simpa using h)

theorem Good.shrink {live F} : ∀ {Γ Γ' env}, Good D P live F Γ env → Shrinks Γ Γ' → Good D P live F Γ' env
  | [], [], .nil, _, _ => trivial
  | [], _ :: _, _, _, h => by simp [Shrinks] at h
  | _ :: _, [], _, _, h => by simp [Shrinks] at h
  | s :: _, s' :: _, .cons v _, g, h => by
    refine ⟨?_, g.2.shrink h.tail⟩
    rcases h.2 0 s' rfl with rfl | h
    · trivial
    · simp at h; subst h; exact g.1

theorem Good.append {live F} : ∀ {Γ Γ' v env}, Good D P live F Γ v → Good D P live F Γ' env → Good D P live F (Γ ++ Γ') (v.app env)
  | [], _, .nil, _, _, h => h
  | _ :: _, _, .cons _ _, _, g, h => ⟨g.1, g.2.append h⟩

theorem own_append {live F} : ∀ {Γ Γ' v env x}, Good D P live F Γ v → owns (Γ ++ Γ') (v.app env) x = owns Γ v x + owns Γ' env x
  | [], _, .nil, _, _, _ => by simp [owns, Val.app]
  | s :: _, _, .cons _ _, _, _, g => by
    have := own_append (Γ' := ‹_›) (env := ‹_›) (x := ‹_›) g.2
    cases s <;> simp_all [owns, Val.app] <;> omega

/-- What's owned is some variable's, or another's. -/
theorem own_set {live F t s} : ∀ {Γ env i v x}, Good D P live F Γ env → Γ[i]? = some (.own t) → env.get i = some v →
    (∀ t', s ≠ .own t') → owns Γ env x = v.ids x + owns (Γ.set i s) env x
  | _ :: _, .cons _ _, 0, _, _, _, h, h', hs => by
    simp [Val.get] at h h'; subst h h'
    cases s <;> simp_all [owns]
  | s' :: _, .cons _ _, i + 1, _, x, g, h, h', hs => by
    have := own_set (x := x) (s := s) (i := i) g.2 (by simpa using h) (by simpa [Val.get] using h') hs
    cases s' <;> simp_all [owns] <;> omega

theorem ids_le_own {live F t Γ env i v x} (g : Good D P live F Γ env) (h : Γ[i]? = some (.own t)) (h' : env.get i = some v) :
    v.ids x ≤ owns Γ env x := by
  have := own_set (x := x) (s := .gone) g h h' (by simp)
  omega

/-- What a function that isn't local has captured is ordinary. -/
theorem capOk_dup {loc} (hl : loc ≠ true) : ∀ {ct}, capOk D loc ct → has D .dup none' ct
  | .nil, _ => rfl
  | .arg v _ r, h => by
    have := capOk_dup hl (ct := r) h.2
    cases v <;> simp_all [capOk, has]

/-- Nothing ordinary has anything linear in it. -/
theorem VT.dup (hD : D.Ok) {v τ} (h : VT D P v τ) : has D .dup none' τ → ∀ x, v.ids x = 0 := by
  induction h with
  | int | nil | fn => intros; rfl
  | cons _ _ i j =>
    intro h x
    simp only [has, Bool.and_eq_true] at h
    simp [Val.ids, i h.2.1, j h.2.2]
  | @con fs d tag τ p hd _ a b ih =>
    intro h x
    have hf := ih (has_fields hD rfl hd h tag) x
    have := hD.dup d (has_data rfl hd h).1
    cases p with
    | rgn => simpa [Val.ids] using hf
    | lin l => simp [b l rfl] at this
  | clo _ hc _ _ hl _ _ _ ih =>
    intro h x
    simp only [has, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ih (capOk_dup (fun e => by simp [hl e] at h) hc) x

theorem own_done (hD : D.Ok) {live F} : ∀ {Γ env}, Good D P live F Γ env → (∀ s ∈ Γ, s.done D none') → ∀ x, owns Γ env x = 0
  | [], .nil, _, _, _ => rfl
  | s :: Γ, .cons v e, g, h, x => by
    have := own_done hD g.2 (fun s m => h s (List.mem_cons_of_mem _ m)) x
    have hs := h s (List.mem_cons_self ..)
    cases s with
    | own t => simp [owns, this, VT.dup hD g.1.1 hs]
    | _ => simpa [owns] using this

/-- With no ordinary memory in it, a value can go anywhere. -/
theorem VT.flat (hD : D.Ok) {v τ} (h : VT D P v τ) (A : Nat → Prop) : has D .flat none' τ → v.inside A := by
  induction h with
  | int | nil | fn => intros; trivial
  | cons _ _ i j => intro h; simp only [has, Bool.and_eq_true] at h; exact ⟨i h.2.1, j h.2.2⟩
  | @con fs d tag τ p hd _ a b ih =>
    intro h
    have hf := ih (has_fields hD rfl hd h tag)
    have := hD.flat d (has_data rfl hd h).1
    cases p with
    | rgn α => simp [(a α rfl).1] at this
    | lin l => exact hf
  | clo => intro h; simp [has] at h

theorem capOk_isList {loc} : ∀ {ct}, capOk D loc ct → ct.isList
  | .nil, _ => rfl
  | .arg _ _ r, h => capOk_isList (ct := r) h.2

theorem capOk_owns (hD : D.Ok) {loc} : ∀ {ct env}, capOk D loc ct → VT D P env ct → ∀ x, owns (params ct) env x = 0
  | .nil, _, _, h, _ => by rw [h.of_nil]; rfl
  | .arg v _ r, _, k, h, x => by
    obtain ⟨_, _, rfl, a, b⟩ := h.of_arg
    have := capOk_owns hD (ct := r) k.2 b x
    cases v
    · simp [params, owns, this, a.dup hD (by simpa using k.1)]
    · simp [params, owns, this]

theorem good_app_nil {live F} : ∀ {Γ v}, Good D P live F Γ v → v.app .nil = v
  | [], .nil, _ => rfl
  | _ :: _, .cons _ _, g => by simp [Val.app, good_app_nil g.2]

theorem Good.live {live live' F} (h : ∀ a ∈ live, a ∈ live') : ∀ {Γ env}, Good D P live F Γ env → Good D P live' F Γ env
  | [], .nil, _ => trivial
  | s :: _, .cons _ _, g => by
    refine ⟨?_, g.2.live h⟩
    cases s with
    | own => exact ⟨g.1.1, g.1.2.mono h _⟩
    | view => exact ⟨g.1.1, g.1.2.1.mono h _, g.1.2.2⟩
    | gone => trivial

/-! ## Groups of functions -/

theorem inside_app {A} : ∀ {v w : Val}, v.inside A → w.inside A → (v.app w).inside A
  | .cons _ _, _, h, g => ⟨h.1, inside_app h.2 g⟩
  | .nil, _, _, g | .int _, _, _, g | .con _ _ _, _, _, g | .clo _ _ _ _ _ _ _, _, _, g | .fn _ _, _, _, g => g

theorem selves_inside {A α as δ env n fs} (h : (Val.clo α as δ env n fs 0).inside A) : ∀ {m i}, (selves α as δ env n fs i m).inside A
  | 0, _ => trivial
  | _ + 1, _ => ⟨h, selves_inside h⟩

/-- Each of a group is what it's said to be, so all of them can be given to any of them. -/
theorem selves_good {live F α as δ env n fs loc ps ε r} (h : ∀ i, i < n → VT D P (.clo α as δ env n fs i) (.arr loc (ps i) (ε i) (r i)))
    (hi : (Val.clo α as δ env n fs 0).inside (· ∈ live)) (hf : loc = true → ∀ x, 0 < env.ids x → 0 < F x) :
    ∀ {m i}, i + m ≤ n → Good D P live F (group loc ps ε r i m) (selves α as δ env n fs i m)
  | 0, _, _ => trivial
  | m + 1, i, l => by
    refine ⟨?_, selves_good h hi hf (by omega)⟩
    have := h i (by omega)
    cases loc
    · exact ⟨this, hi⟩
    · exact ⟨this, hi, hf rfl⟩

theorem selves_owns (hD : D.Ok) {live F loc ps ε r x} : ∀ {m i v}, Good D P live F (group loc ps ε r i m) v → owns (group loc ps ε r i m) v x = 0
  | 0, _, _, _ => by simp [group, owns]
  | m + 1, i, .cons v w, g => by
    have := selves_owns (x := x) hD (m := m) g.2
    cases loc
    · simp only [group, Bool.false_eq_true, ite_false, owns, this]; rw [VT.dup hD g.1.1 rfl]
    · simpa [group, owns] using this

/-! ## Using variables -/

theorem Use.run (hD : D.Ok) {live F Γ env i τ Γ'} (h : Use D none' Γ i τ Γ') (g : Good D P live F Γ env) :
    ∃ v, env.get i = some v ∧ VT D P v τ ∧ v.inside (· ∈ live) ∧ Shrinks Γ Γ' ∧ ∀ x, owns Γ env x = v.ids x + owns Γ' env x := by
  cases h with
  | dup a b c =>
    rcases a with a | a
    · obtain ⟨v, hv, ht, hi⟩ := g.get a
      exact ⟨v, hv, ht.sub b, hi, .refl _, fun x => by simp [(ht.sub b).dup hD c]⟩
    · obtain ⟨v, hv, ht, hi, _⟩ := g.get a
      exact ⟨v, hv, ht.sub b, hi, .refl _, fun x => by simp [(ht.sub b).dup hD c]⟩
  | move a b =>
    obtain ⟨v, hv, ht, hi⟩ := g.get a
    exact ⟨v, hv, ht.sub b, hi, .set _ _, fun x => own_set g a hv (by simp)⟩

theorem See.run {live F Γ env i τ} (h : See Γ i τ) (g : Good D P live F Γ env) :
    ∃ v, env.get i = some v ∧ VT D P v τ ∧ v.inside (· ∈ live) ∧ ∀ x, 0 < v.ids x → 0 < owns Γ env x + F x := by
  cases h with
  | mk a b =>
    rcases a with a | a
    · obtain ⟨v, hv, ht, hi⟩ := g.get a
      exact ⟨v, hv, ht.sub b, hi, fun x h => by have := ids_le_own (x := x) g a hv; omega⟩
    · obtain ⟨v, hv, ht, hi, hf⟩ := g.get a
      exact ⟨v, hv, ht.sub b, hi, fun x h => by have := hf x h; omega⟩

theorem Args.run (hD : D.Ok) {live F Γ env Γ' xs ps} (h : Args D none' Γ' Γ xs ps) (g : Good D P live F Γ env) :
    ∃ vs, pick env xs = some vs ∧ VT D P vs ps ∧ vs.inside (· ∈ live) ∧ Shrinks Γ Γ' ∧
      Good D P live (fun x => owns Γ' env x + F x) (params ps) vs ∧ ∀ x, owns Γ env x = owns (params ps) vs x + owns Γ' env x := by
  induction h with
  | nil => exact ⟨.nil, rfl, .nil, trivial, .refl _, trivial, fun x => by simp [params, owns]⟩
  | own a _ ih =>
    obtain ⟨v, hv, ht, hi, hs, ho⟩ := a.run hD g
    obtain ⟨vs, hvs, ht', hi', hs', g', ho'⟩ := ih (g.shrink hs)
    refine ⟨.cons v vs, by simp [pick, hv, hvs], .cons ht ht', ⟨hi, hi'⟩, hs.trans hs', ⟨⟨ht, hi⟩, g'⟩, fun x => ?_⟩
    simp [params, owns, ho, ho']; omega
  | view a _ ih =>
    obtain ⟨vs, hvs, ht', hi', hs', g', ho'⟩ := ih g
    obtain ⟨v, hv, ht, hi, hf⟩ := a.run (g.shrink hs')
    exact ⟨.cons v vs, by simp [pick, hv, hvs], .cons ht ht', ⟨hi, hi'⟩, hs', ⟨⟨ht, hi, hf⟩, g'⟩, fun x => by simp [params, owns, ho']⟩

/-- A constructor's fields own all that's in them. -/
theorem own_fields {live F} : ∀ {t vs}, t.owned → Good D P live F (params t) vs → ∀ x, owns (params t) vs x = vs.ids x
  | .nil, .nil, _, _, _ => rfl
  | .arg v _ r, .cons _ _, h, g, x => by
    simp only [Ty.owned, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨rfl, h⟩ := h
    simp [params, owns, Val.ids, own_fields (t := r) h g.2]

theorem good_params {live F} : ∀ {t vs}, t.isList → VT D P vs t → vs.inside (· ∈ live) → (∀ x, 0 < vs.ids x → 0 < F x) →
    Good D P live F (params t) vs
  | .nil, _, _, h, _, _ => by rw [h.of_nil]; trivial
  | .arg v _ r, _, l, h, i, hf => by
    obtain ⟨_, _, rfl, a, b⟩ := h.of_arg
    refine ⟨?_, good_params (t := r) (by simpa only [Ty.isList] using l) b i.2 fun x p => hf x (by simp [Val.ids]; omega)⟩
    cases v
    · exact ⟨a, i.1⟩
    · exact ⟨a, i.1, fun x p => hf x (by simp [Val.ids]; omega)⟩

theorem good_views {live F} : ∀ {t vs}, t.isList → VT D P vs t → vs.inside (· ∈ live) → (∀ x, 0 < vs.ids x → 0 < F x) →
    Good D P live F (views t) vs
  | .nil, _, _, h, _, _ => by rw [h.of_nil]; trivial
  | .arg v _ r, _, l, h, i, hf => by
    obtain ⟨_, _, rfl, a, b⟩ := h.of_arg
    exact ⟨⟨a, i.1, fun x p => hf x (by simp [Val.ids]; omega)⟩,
      good_views (t := r) (by simpa only [Ty.isList] using l) b i.2 fun x p => hf x (by simp [Val.ids]; omega)⟩

theorem own_views {live F} : ∀ {t vs}, Good D P live F (views t) vs → ∀ x, owns (views t) vs x = 0
  | .arg _ _ r, .cons _ _, g, x => by simp [views, owns, own_views (t := r) g.2]
  | .nil, _, _, _ | .int, _, _, _ | .var _, _, _, _ | .con _, _, _, _ | .app _ _, _, _, _ | .eapp _ _, _, _, _ | .arr _ _ _ _, _, _, _ => by simp [views, owns]

/-- An owned field that isn't ordinary isn't checked here: these are for fields that
    are all owned, whose cells are nobody's until they're matched. -/
theorem good_owned {live F} : ∀ {t vs}, t.owned → VT D P vs t → vs.inside (· ∈ live) → Good D P live F (params t) vs
  | .nil, _, _, h, _ => by rw [h.of_nil]; trivial
  | .arg v _ r, _, l, h, i => by
    simp only [Ty.owned, Bool.and_eq_true, Bool.not_eq_true'] at l
    obtain ⟨rfl, l⟩ := l
    obtain ⟨_, _, rfl, a, b⟩ := h.of_arg
    exact ⟨⟨a, i.1⟩, good_owned (t := r) l b i.2⟩

theorem Captures.run (hD : D.Ok) {live F loc Γ m ct env} (h : Captures D none' loc Γ m ct) (g : Good D P live F Γ env) :
    VT D P (env.mask m) ct ∧ (env.mask m).inside (· ∈ live) ∧ capOk D loc ct ∧ ∀ x, 0 < (env.mask m).ids x → 0 < F x := by
  induction h generalizing env with
  | nil => cases env <;> first | exact ⟨.nil, trivial, trivial, fun x h => by simp [Val.mask, Val.ids] at h⟩ | exact g.elim
  | skip _ ih => cases env with
    | cons v e =>
      obtain ⟨a, b, c, d⟩ := ih g.2
      exact ⟨.cons .int a, ⟨trivial, b⟩, ⟨by simp [has], c⟩, fun x h => d x (by simpa [Val.mask, Val.ids] using h)⟩
    | _ => exact g.elim
  | @dup _ σ _ _ _ s hd _ ih => cases env with
    | cons v e =>
      obtain ⟨a, b, c, d⟩ := ih g.2
      have hv : VT D P v σ ∧ v.inside (· ∈ live) := by
        rcases s with rfl | rfl
        · exact g.1
        · exact ⟨g.1.1, g.1.2.1⟩
      exact ⟨.cons hv.1 a, ⟨hv.2, b⟩, ⟨by simpa using hd, c⟩, fun x h => d x (by simpa [Val.mask, Val.ids, hv.1.dup hD hd] using h)⟩
    | _ => exact g.elim
  | view l _ ih => cases env with
    | cons v e =>
      obtain ⟨a, b, c, d⟩ := ih g.2
      refine ⟨.cons g.1.1 a, ⟨g.1.2.1, b⟩, ⟨by simpa using l, c⟩, fun x h => ?_⟩
      by_cases hv : 0 < v.ids x
      · exact g.1.2.2 x hv
      · exact d x (by simp [Val.mask, Val.ids] at h; omega)
    | _ => exact g.elim

/-! ## drop and copy -/

theorem St.Ok.free {s : St} (h : s.Ok D P) (l) : (s.free l).Ok D P := by
  refine ⟨h.live, fun x => ?_, fun x hx => ?_, h.root, h.tops⟩ <;> simp only [St.free] <;> split
  · omega
  · exact h.once x
  · rfl
  · exact h.fresh x hx

theorem St.Ok.new {s : St} (h : s.Ok D P) : s.new.Ok D P := by
  refine ⟨h.live, fun x => ?_, fun x hx => ?_, h.root, h.tops⟩ <;> simp only [St.new] at * <;> split
  · omega
  · exact h.once x
  · omega
  · exact h.fresh x (by omega)

theorem new_heap {s : St} (h : s.Ok D P) (x) : s.new.heap x = (if x = s.fresh then 1 else 0) + s.heap x := by
  simp only [St.new]
  split
  · subst x; simp [h.fresh _ (Nat.le_refl _)]
  · omega

/-- Freeing a cell takes it from its owner, and it can't have been anyone else's. -/
theorem free_heap {s : St} (h : s.Ok D P) {l x G} (e : s.heap x = (if x = l then 1 else 0) + G) : (s.free l).heap x = G := by
  have := h.once x
  simp only [St.free]
  split <;> simp_all <;> omega

theorem dropVal_ok (hD : D.Ok) {v τ} (h : VT D P v τ) : has D .drop none' τ → ∀ {s : St} {G : Nat → Nat}, s.Ok D P → v.inside (· ∈ s.live) →
    (∀ x, s.heap x = v.ids x + G x) → ∃ s', dropVal v s = some s' ∧ s'.Ok D P ∧ s'.live = s.live ∧ s'.log = s.log ∧ ∀ x, s'.heap x = G x := by
  induction h with
  | int | nil | fn => exact fun _ s G ok _ e => ⟨s, rfl, ok, rfl, rfl, fun x => by simpa [Val.ids] using e x⟩
  | @cons v t vs r _ _ _ i j =>
    intro h s G ok hi e
    simp only [has, Bool.and_eq_true] at h
    obtain ⟨s₁, e₁, ok₁, l₁, g₁, h₁⟩ := i h.2.1 (G := fun x => vs.ids x + G x) ok hi.1 (fun x => by rw [e x, Val.ids, Nat.add_assoc])
    obtain ⟨s₂, e₂, ok₂, l₂, g₂, h₂⟩ := j h.2.2 ok₁ (by rw [l₁]; exact hi.2) h₁
    exact ⟨s₂, by simp [dropVal, e₁, e₂], ok₂, l₂.trans l₁, g₂.trans g₁, h₂⟩
  | @con fs d tag τ p hd _ a b ih =>
    intro h s G ok hi e
    have hf := has_fields hD rfl hd h tag
    cases p with
    | rgn α =>
      obtain ⟨s', e', r⟩ := ih hf ok hi.2 (by simpa [Val.ids] using e)
      exact ⟨s', by simpa [dropVal, hi.1] using e', r⟩
    | lin l =>
      have hl : s.heap l ≠ 0 := by have := e l; simp [Val.ids] at this; omega
      obtain ⟨s', e', ok', l', g', h'⟩ := ih hf (G := G) (ok.free l) hi (fun x => free_heap ok (by rw [e x, Val.ids, Nat.add_assoc]))
      exact ⟨s', by simpa [dropVal, hl] using e', ok', l', g', h'⟩
  | clo a b c d q f g e₀ ih =>
    intro h s G ok _ e
    have := VT.dup hD (VT.clo (α := 0) a b c d (loc := false) (fun l => by have := q l; simp [has, this] at h) f g e₀) rfl
    exact ⟨s, rfl, ok, rfl, rfl, fun x => by rw [e x]; have := this x; simp only [Val.ids] at this ⊢; omega⟩

theorem copyVal_ok (hD : D.Ok) {v τ} (h : VT D P v τ) : has D .copy none' τ → ∀ {s : St} {cur}, s.Ok D P → cur ∈ s.live →
    v.inside (· ∈ s.live) → (∀ x, 0 < v.ids x → 0 < s.heap x) →
    ∃ s' v', copyVal cur v s = some (s', v') ∧ VT D P v' τ ∧ v'.inside (· = cur) ∧ s'.Ok D P ∧ s'.live = s.live ∧ s'.log = s.log ∧
      ∀ x, s'.heap x = v'.ids x + s.heap x := by
  induction h with
  | int => exact fun _ s _ ok _ _ _ => ⟨s, _, rfl, .int, trivial, ok, rfl, rfl, fun x => by simp [Val.ids]⟩
  | nil => exact fun _ s _ ok _ _ _ => ⟨s, _, rfl, .nil, trivial, ok, rfl, rfl, fun x => by simp [Val.ids]⟩
  | fn => intro h; simp [has] at h
  | clo => intro h; simp [has] at h
  | cons _ _ i j =>
    intro h s cur ok hc hi e
    simp only [has, Bool.and_eq_true] at h
    obtain ⟨s₁, v₁, e₁, t₁, i₁, ok₁, l₁, g₁, h₁⟩ := i h.2.1 ok hc hi.1 (fun x p => e x (by simp [Val.ids]; omega))
    obtain ⟨s₂, v₂, e₂, t₂, i₂, ok₂, l₂, g₂, h₂⟩ := j h.2.2 (cur := cur) ok₁ (by rw [l₁]; exact hc) (by rw [l₁]; exact hi.2)
      (fun x p => by have := e x (by simp [Val.ids]; omega); have := h₁ x; omega)
    exact ⟨s₂, .cons v₁ v₂, by simp [copyVal, e₁, e₂], .cons t₁ t₂, ⟨i₁, i₂⟩, ok₂, l₂.trans l₁, g₂.trans g₁,
      fun x => by simp [Val.ids, h₂, h₁]; omega⟩
  | @con fs d tag τ p hd _ a b ih =>
    intro h s cur ok hc hi e
    have hf := has_fields hD rfl hd h tag
    cases p with
    | rgn α =>
      obtain ⟨s', v', e', t', i', ok', l', g', h'⟩ := ih hf ok hc hi.2 (by simpa [Val.ids] using e)
      exact ⟨s', .con (.rgn cur) tag v', by simp [copyVal, usable, hi.1, hc, e'], .con hd t' (fun _ _ => a α rfl) (by simp),
        ⟨rfl, i'⟩, ok', l', g', by simpa [Val.ids] using h'⟩
    | lin l =>
      have hl := e l (by simp [Val.ids]; omega)
      obtain ⟨s', v', e', t', i', ok', l', g', h'⟩ := ih hf ok hc hi (fun x p => e x (by simp [Val.ids]; omega))
      refine ⟨s'.new, .con (.lin s'.fresh) tag v', ?_, .con hd t' (by simp) (fun _ _ => b l rfl), i', ok'.new, l', g', fun x => ?_⟩
      · have : s.heap l ≠ 0 := by omega
        simp [copyVal, usable, this, e']
      · rw [new_heap ok', h', Val.ids]; omega

/-! ## What a value can need that it wasn't given -/

/-- The variables `K` need only arenas like this, or have been used up. -/
def Clean (A : Nat → Prop) (K : Nat → Bool) (Γ : List Slot) (env : Val) : Prop :=
  ∀ (i : Nat) s v, K i → Γ[i]? = some s → s ≠ .gone → env.get i = some v → v.inside A

theorem Clean.shrink {A K Γ Γ' env} (h : Clean A K Γ env) (hs : Shrinks Γ Γ') : Clean A K Γ' env :=
  fun i s v k a g e => h i s v k ((hs.2 i s a).resolve_left g) g e

theorem get_inside {A} : ∀ {v : Val} {i w}, v.inside A → v.get i = some w → w.inside A
  | .cons _ _, 0, _, h, e => by simp [Val.get] at e; subst e; exact h.1
  | .cons _ _, i + 1, _, h, e => get_inside h.2 (by simpa [Val.get] using e)

theorem app_get {live F} : ∀ {Γ v env}, Good D P live F Γ v → ∀ i, (v.app env).get i = if i < Γ.length then v.get i else env.get (i - Γ.length)
  | [], .nil, _, _, i => by simp [Val.app]
  | _ :: Γ, .cons _ r, env, g, i => by
    cases i with
    | zero => simp [Val.app, Val.get]
    | succ i => simp [Val.app, Val.get, app_get (env := env) g.2 i, Nat.succ_lt_succ_iff, Nat.succ_sub_succ]

theorem Clean.push {A K Γ env live F T fs bs} (g : Good D P live F T fs) (hl : bs.length = T.length)
    (hb : ∀ (i : Nat) v, bs[i]? = some true → fs.get i = some v → v.inside A) (h : Clean A K Γ env) :
    Clean A (Core.push bs K) (T ++ Γ) (fs.app env) := by
  intro i s v k a hg e
  rw [app_get g] at e
  simp only [Core.push, hl] at k
  by_cases hi : i < T.length
  · simp only [hi, ite_true] at e
    rw [List.getElem?_eq_getElem (by omega)] at k
    exact hb i v (by rw [List.getElem?_eq_getElem (by omega)]; exact congrArg some k) e
  · simp only [hi, ite_false] at e
    rw [List.getElem?_eq_none (by omega)] at k
    exact h _ s v k (by rwa [List.getElem?_append_right (by omega)] at a) hg e

/-- All of it, if all that's new is. -/
theorem Clean.all {A Γ env live F T fs} (g : Good D P live F T fs) (hb : fs.inside A) (h : Clean A (fun _ => true) Γ env) :
    Clean A (fun _ => true) (T ++ Γ) (fs.app env) := by
  have := h.push (bs := List.replicate T.length true) g (by simp) (fun i v _ e => get_inside hb e)
  exact fun i s v _ => this i s v (by simp only [Core.push, List.getElem?_replicate]; split <;> rfl)

theorem one {A : Nat → Prop} {b : Bool} {w : Val} (h : b = true → w.inside A) :
    ∀ (i : Nat) v, [b][i]? = some true → (Val.cons w .nil).get i = some v → v.inside A
  | 0, _, e, e' => by simp [Val.get] at e e'; subst e'; exact h e
  | i + 1, _, e, _ => by simp at e

theorem push_nil (K) : push [] K = K := by funext i; simp [push]

/-- What's in something needs what it does, and what's flat needs nothing. -/
theorem fields_clean (hD : D.Ok) {A : Nat → Prop} {c : Bool} : ∀ {bs t fs}, VT D P fs t → flats D none' bs t → (c = true → fs.inside A) →
    ∀ (i : Nat) v, (bs.map (· || c))[i]? = some true → fs.get i = some v → v.inside A
  | b :: bs, .arg _ t r, _, h, f, hc, i, v, e, e' => by
    obtain ⟨x, xs, rfl, hx, hxs⟩ := h.of_arg
    simp only [flats, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at f
    cases i with
    | zero =>
      simp only [List.map_cons, List.getElem?_cons_zero, Option.some.injEq, Bool.or_eq_true, Val.get] at e e'
      subst e'
      rcases e with e | e
      · exact hx.flat hD A (f.1.resolve_left (by simp [e]))
      · exact (hc e).1
    | succ i => exact fields_clean hD hxs f.2 (fun x => (hc x).2) i v (by simpa using e) (by simpa [Val.get] using e')
  | [], _, _, _, _, _, _, _, e, _ => by simp at e
theorem flats_params {Δ} : ∀ {bs t}, flats D Δ bs t → bs.length = (params t).length
  | [], .nil, _ => rfl
  | _ :: bs, .arg _ _ r, h => by
    simp only [flats, Bool.and_eq_true] at h
    simp [params, flats_params h.2]
theorem flats_views {Δ} : ∀ {bs t}, flats D Δ bs t → bs.length = (views t).length
  | [], .nil, _ => rfl
  | _ :: bs, .arg _ _ r, h => by
    simp only [flats, Bool.and_eq_true] at h
    simp [views, flats_views h.2]

theorem Use.clean {Δ A K Γ i τ Γ' env v} (h : Use D Δ Γ i τ Γ') (c : Clean A K Γ env) (k : K i) (e : env.get i = some v) : v.inside A := by
  cases h with
  | dup a => rcases a with a | a <;> exact c i _ v k a (by simp) e
  | move a => exact c i _ v k a (by simp) e
theorem See.clean {A K Γ i τ env v} (h : See Γ i τ) (c : Clean A K Γ env) (k : K i) (e : env.get i = some v) : v.inside A := by
  cases h with
  | mk a => rcases a with a | a <;> exact c i _ v k a (by simp) e

theorem Args.clean (hD : D.Ok) {A K live F Γ Γ' env xs ps vs} (h : Args D none' Γ' Γ xs ps) (g : Good D P live F Γ env) (c : Clean A K Γ env)
    (k : xs.all K) (e : pick env xs = some vs) : vs.inside A := by
  induction h generalizing vs with
  | nil => cases e; trivial
  | own a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at k
    simp only [pick] at e
    split at e
    · rename_i e₁ e₂; cases e
      obtain ⟨_, _, _, _, hs, _⟩ := a.run hD g
      exact ⟨a.clean c k.1 e₁, ih (g.shrink hs) (c.shrink hs) k.2 e₂⟩
    · cases e
  | view a t ih =>
    simp only [List.all_cons, Bool.and_eq_true] at k
    simp only [pick] at e
    split at e
    · rename_i e₁ e₂; cases e
      obtain ⟨_, _, _, _, hs, _⟩ := t.run hD g
      exact ⟨a.clean (c.shrink hs) k.1 e₁, ih g c k.2 e₂⟩
    · cases e

/-- As `Args.clean`, for those that are kept. -/
theorem Args.kept (hD : D.Ok) {A K live F Γ Γ' env xs ps vs} (h : Args D none' Γ' Γ xs ps) (g : Good D P live F Γ env) (c : Clean A K Γ env) :
    ∀ {ms}, gives K ms xs → pick env xs = some vs → ∀ (i : Nat) v, Core.kept ms i → vs.get i = some v → v.inside A := by
  have tail : ∀ {m ms i}, Core.kept (m :: ms) (i + 1) = Core.kept ms i := by
    intro m ms i; simp only [Core.kept, push, List.getElem?_cons_succ]
  have none_ : ∀ {i}, Core.kept [] i = true := by intro i; simp [Core.kept, push]
  have arg : ∀ {ms x xs}, gives K ms (x :: xs) → ∃ ms', gives K ms' xs ∧ (Core.kept ms 0 → K x) ∧ ∀ i, Core.kept ms (i + 1) → Core.kept ms' i := by
    intro ms x xs k
    cases ms with
    | nil => simp only [gives, Bool.and_eq_true] at k; exact ⟨[], k.2, fun _ => k.1, fun _ _ => none_⟩
    | cons m ms =>
      simp only [gives, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at k
      exact ⟨ms, k.2, fun h => k.1.resolve_left (by simpa [Core.kept, push] using h), fun _ h => tail ▸ h⟩
  induction h generalizing vs with
  | nil => intro ms _ e i v _ e'; cases e; cases i <;> simp [Val.get] at e'
  | own a t ih =>
    intro ms k e i v q e'
    obtain ⟨ms', k', h0, hs'⟩ := arg k
    simp only [pick] at e
    split at e
    · rename_i e₁ e₂; cases e
      obtain ⟨_, _, _, _, hs, _⟩ := a.run hD g
      cases i with
      | zero => simp only [Val.get, Option.some.injEq] at e'; subst e'; exact a.clean c (h0 q) e₁
      | succ i => exact ih (g.shrink hs) (c.shrink hs) k' e₂ i v (hs' i q) (by simpa [Val.get] using e')
    · cases e
  | view a t ih =>
    intro ms k e i v q e'
    obtain ⟨ms', k', h0, hs'⟩ := arg k
    simp only [pick] at e
    split at e
    · rename_i e₁ e₂; cases e
      obtain ⟨_, _, _, _, hs, _⟩ := t.run hD g
      cases i with
      | zero => simp only [Val.get, Option.some.injEq] at e'; subst e'; exact a.clean (c.shrink hs) (h0 q) e₁
      | succ i => exact ih g c k' e₂ i v (hs' i q) (by simpa [Val.get] using e')
    · cases e

theorem held_true : ∀ m, held (fun _ => true) m
  | [] => rfl
  | _ :: m => by simpa [held] using held_true m

theorem Captures.clean {Δ A loc Γ m ct} (h : Captures D Δ loc Γ m ct) : ∀ {K env}, Clean A K Γ env → held K m → (env.mask m).inside A := by
  induction h with
  | nil => intro K env _ _; cases env <;> trivial
  | skip _ ih => intro K env c q; simp only [held, Bool.and_eq_true] at q; cases env with
    | cons v e => exact ⟨trivial, ih (fun i s v k a g x => c (i + 1) s v k (by simpa using a) g (by simpa [Val.get] using x)) q.2⟩
    | _ => trivial
  | dup s _ _ ih => intro K env c q; simp only [held, Bool.and_eq_true] at q; cases env with
    | cons v e => exact ⟨c 0 _ v (by simpa using q.1) rfl (by rcases s with rfl | rfl <;> simp) rfl, ih (fun i s v k a g x => c (i + 1) s v k (by simpa using a) g (by simpa [Val.get] using x)) q.2⟩
    | _ => trivial
  | view _ _ ih => intro K env c q; simp only [held, Bool.and_eq_true] at q; cases env with
    | cons v e => exact ⟨c 0 _ v (by simpa using q.1) rfl (by simp) rfl, ih (fun i s v k a g x => c (i + 1) s v k (by simpa using a) g (by simpa [Val.get] using x)) q.2⟩
    | _ => trivial

theorem Clean.nil {A K} : Clean A K [] .nil := fun _ _ _ _ h => by simp at h
theorem Good.clean {live F} : ∀ {Γ env}, Good D P live F Γ env → Clean (· ∈ live) (fun _ => true) Γ env := fun g i s v _ a h e => by
  obtain ⟨w, e', o⟩ := g.get a
  rw [e] at e'; cases e'
  cases s with
  | own => exact o.2
  | view => exact o.2.1
  | gone => exact absurd rfl h

theorem set_view_clean {A K Γ env i σ} (a : Γ[i]? = some (.own σ)) (c : Clean A K Γ env) : Clean A K (Γ.set i (.view σ)) env := by
  intro j s v k h g e
  by_cases x : i = j
  · subst x; exact c i _ v k a (by simp) e
  · exact c j s v k (by simpa [List.getElem?_set, x] using h) g e

theorem take_sub {k N x : Nat} {as : List Nat} (h : k ≤ N) (m : x ∈ as.take k) : x ∈ as.take N := by
  rw [show as.take k = (as.take N).take k by rw [List.take_take, Nat.min_eq_left h]] at m
  exact List.mem_of_mem_take m

/-! ## What's made again for a call -/

theorem again_none {cur} : ∀ {v : Val}, v.again cur (fun _ => false) = v
  | .int _ | .nil | .fn _ _ | .clo _ _ _ _ _ _ _ => rfl
  | .con (.rgn _) _ _ | .con (.lin _) _ _ => by simp [Val.again, again_none]
  | .cons _ _ => by simp [Val.again, again_none]

theorem again_ids {cur x} : ∀ {v : Val} {m}, (v.again cur m).ids x = v.ids x
  | .int _, _ | .nil, _ | .fn _ _, _ | .clo _ _ _ _ _ _ _, _ => rfl
  | .con (.rgn _) _ _, _ | .con (.lin _) _ _, _ => by simp [Val.again, Val.ids, again_ids]
  | .cons _ _, _ => by simp [Val.again, Val.ids, again_ids]

/-- It needs nothing new but the call's arena, which what a call gives may always need. -/
theorem again_inside {cur} {A : Nat → Prop} (hc : A cur) : ∀ {v : Val} {m}, v.inside A → (v.again cur m).inside A
  | .int _, _, h | .nil, _, h | .fn _ _, _, h | .clo _ _ _ _ _ _ _, _, h => h
  | .con (.lin _) _ fs, _, h => again_inside (v := fs) hc h
  | .con (.rgn _) _ fs, m, h => by
    refine ⟨?_, again_inside (v := fs) hc h.2⟩
    split
    · exact hc
    · exact h.1
  | .cons _ _, _, h => ⟨again_inside hc h.1, again_inside hc h.2⟩

theorem VT.again {cur v τ} (h : VT D P v τ) : ∀ {m}, VT D P (v.again cur m) τ := by
  induction h with
  | int => exact .int
  | nil => exact .nil
  | cons _ _ i j => exact .cons i j
  | @con _ _ _ _ p a _ c d ih =>
    intro m
    cases p with
    | lin l => exact .con a ih (fun _ h => by cases h) (fun _ _ => d l rfl)
    | rgn α => exact .con a ih (fun _ _ => c α rfl) (fun _ h => by cases h)
  | clo a b c d e f g h => exact .clo a b c d e f g h
  | fn a b c d e => exact .fn a b c d e

theorem Good.again {live F cur} (hc : cur ∈ live) : ∀ {Γ v m}, Good D P live F Γ v → Good D P live F Γ (v.again cur m)
  | [], .nil, _, _ => trivial
  | s :: _, .cons _ _, _, g => ⟨by
      cases s with
      | own => exact ⟨g.1.1.again, again_inside hc g.1.2⟩
      | view => exact ⟨g.1.1.again, again_inside hc g.1.2.1, fun x h => g.1.2.2 x (by rwa [again_ids] at h)⟩
      | gone => trivial, Good.again hc g.2⟩

theorem again_owns {cur x} : ∀ {Γ v m}, owns Γ (v.again cur m) x = owns Γ v x
  | [], v, _ => by simp [owns]
  | s :: _, .cons _ _, _ => by cases s <;> simp [Val.again, owns, again_ids, again_owns]
  | _ :: _, .int _, _ | _ :: _, .nil, _ | _ :: _, .fn _ _, _ | _ :: _, .clo _ _ _ _ _ _ _, _ => rfl
  | _ :: _, .con (.rgn _) _ _, _ | _ :: _, .con (.lin _) _ _, _ => by simp [Val.again, owns]

theorem again_get {cur} : ∀ {v : Val} {i w m}, (v.again cur m).get i = some w → ∃ w' m', v.get i = some w' ∧ w = w'.again cur m'
  | .cons v _, 0, _, _, h => by simp only [Val.again, Val.get, Option.some.injEq] at h; exact ⟨v, _, rfl, h.symm⟩
  | .cons _ r, i + 1, _, _, h => again_get (v := r) (i := i) h
  | .int _, _, _, _, h | .nil, _, _, _, h | .fn _ _, _, _, _, h | .clo _ _ _ _ _ _ _, _, _, _, h => by simp [Val.again, Val.get] at h
  | .con (.rgn _) _ _, _, _, _, h | .con (.lin _) _ _, _, _, _, h => by simp [Val.again, Val.get] at h

theorem again_got {cur} {A : Nat → Prop} (hc : A cur) {v : Val} {i w m} (h : ∀ w, v.get i = some w → w.inside A)
    (e : (v.again cur m).get i = some w) : w.inside A := by
  obtain ⟨w', _, a, rfl⟩ := again_get e
  exact again_inside hc (h _ a)

/-! ## Running a program -/

/-- What's true once something has been run. -/
def Post (D : Data) (P : Prog) (s : St) (cur : Nat) (as : List Nat) (env : Val) (e : Tm) (τ : Ty) (ε : Eff) (Γ Γ' : List Slot) (F : Nat → Nat) : Res → Prop
  | .timeout => True
  | .fault => False
  | .abort log => .io ∉ ε → log = s.log
  | .ok s' v => VT D P v τ ∧ v.inside (· ∈ s.live) ∧ s'.live = s.live ∧ s'.Ok D P ∧ Shrinks Γ Γ' ∧
      (∀ x, s'.heap x = v.ids x + owns Γ' env x + F x) ∧ (.io ∉ ε → s'.log = s.log) ∧
      -- It needs nothing that it wasn't given, and less than that if it's clean.
      (∀ A : Nat → Prop, A 0 ∧ A cur → (∀ a ∈ as, A a) → Clean A (fun _ => true) Γ env → v.inside A) ∧
      (∀ (A : Nat → Prop) N K, N ≤ as.length → A 0 ∧ A cur → (∀ a ∈ as.take N, A a) → Clean A K Γ env → clean N K e → v.inside A)


theorem set_view_shrinks {Γ Γ' : List Slot} {i : Nat} {σ : Ty} (a : Γ[i]? = some (.own σ)) (b : Γ'[i]? = some (.own σ))
    (h : Shrinks (Γ.set i (.view σ)) (Γ'.set i (.view σ))) : Shrinks Γ Γ' := by
  refine ⟨by simpa using h.1, fun j s x => ?_⟩
  by_cases e : i = j
  · subst e; rw [b] at x; rw [a, x]; exact .inr rfl
  · simpa [List.getElem?_set, e] using h.2 j s (by simpa [List.getElem?_set, e] using x)

theorem Good.set_view {live F σ} : ∀ {Γ env i v}, Good D P live F Γ env → Γ[i]? = some (.own σ) → env.get i = some v →
    Good D P live (fun x => v.ids x + F x) (Γ.set i (.view σ)) env
  | _ :: _, .cons _ _, 0, _, g, h, h' => by
    simp [Val.get] at h h'; subst h h'
    exact ⟨⟨g.1.1, g.1.2, fun x p => Nat.lt_of_lt_of_le p (Nat.le_add_right ..)⟩, g.2.mono fun x p => Nat.lt_of_lt_of_le p (Nat.le_add_left ..)⟩
  | _ :: _, .cons _ _, i + 1, _, g, h, h' =>
    ⟨g.1.mono fun x p => Nat.lt_of_lt_of_le p (Nat.le_add_left ..), g.2.set_view (i := i) (by simpa using h) (by simpa [Val.get] using h')⟩

/-- What was bound goes out of scope with nothing left in it to use up. -/
theorem owns_scope (hD : D.Ok) {live live' F F' Γ env x} : ∀ {S T fs}, S.length = T.length → (∀ s ∈ S, s.done D none') →
    Good D P live F T fs → Good D P live' F' (S ++ Γ) (fs.app env) → owns (S ++ Γ) (fs.app env) x = owns Γ env x
  | [], [], .nil, _, _, _, _ => rfl
  | s :: S, _ :: T, .cons v r, l, h, gT, g => by
    have := owns_scope hD (Γ := Γ) (env := env) (x := x) (S := S) (T := T) (fs := r) (by simpa using l)
      (fun x m => h x (List.mem_cons_of_mem _ m)) gT.2 g.2
    have h0 := h s (List.mem_cons_self ..)
    cases s with
    | own t => simp [owns, Val.app, this, VT.dup hD g.1.1 h0]
    | _ => simpa [owns, Val.app] using this

/-- What a well-typed expression does, for any number of steps. -/
theorem run (hD : D.Ok) (hP : P.Ok D) : ∀ j {Ψ δ n s cur as env Γ e τ ε Γ' F}, HasTy D P none' Ψ n Γ e τ ε Γ' → DT D P none' [] δ (.many Ψ) → as.length = n →
    Good D P s.live F Γ env → s.Ok D P → cur ∈ s.live → (∀ a ∈ as, a ∈ s.live) → (∀ x, s.heap x = owns Γ env x + F x) →
    Post D P s cur as env e τ ε Γ Γ' F (evalWith R P j s cur as δ env e) := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
  intro Ψ δ n s cur as env Γ e τ ε Γ' F h hδ hn g ok hc ha hh
  /- What's bound by a match, or a let, goes out of scope. -/
  have scope : ∀ {n s s₁ : _} {T S Γ₁ : List Slot} {fs e e' F}, s₁.live = s.live → (.io ∉ ε → s₁.log = s.log) → 
        (∀ A : Nat → Prop, A 0 ∧ A cur → (∀ a ∈ as, A a) → Clean A (fun _ => true) Γ env → fs.inside A) →
        (∀ (A : Nat → Prop) N K, N ≤ as.length → A 0 ∧ A cur → (∀ a ∈ as.take N, A a) → Clean A K Γ env → clean N K e' →
          ∃ bs, bs.length = T.length ∧ (∀ (i : Nat) v, bs[i]? = some true → fs.get i = some v → v.inside A) ∧ clean N (push bs K) e) →
      HasTy D P none' Ψ n (T ++ Γ₁) e τ ε (S ++ Γ') → as.length = n → S.length = T.length → (∀ x ∈ S, x.done D none') →
      Good D P s.live F T fs → Good D P s.live F Γ₁ env → s₁.Ok D P → cur ∈ s.live → (∀ a ∈ as, a ∈ s.live) → Shrinks Γ Γ₁ →
      (∀ x, s₁.heap x = owns T fs x + owns Γ₁ env x + F x) →
      Post D P s cur as env e' τ ε Γ Γ' F (evalWith R P j s₁ cur as δ (fs.app env) e) := by
    intro n s s₁ T S Γ₁ fs e e' F hl hg q₁ q₂ h hn hS hd gT g₁ ok hc ha hs hh
    have := ih (F := F) (s := s₁) (cur := cur) h hδ hn (by rw [hl]; exact gT.append g₁) ok (by rw [hl]; exact hc) (by rw [hl]; exact ha)
      (fun x => by rw [hh, own_append gT])
    revert this
    cases evalWith R P j s₁ cur as δ (fs.app env) e with
    | timeout => exact id
    | fault => exact id
    | abort l => exact fun x h => (x h).trans (hg h)
    | ok s' v =>
      rintro ⟨a, b, c, d, e₁, f, g', i₁, i₂⟩
      have hs' := Shrinks.drop hS e₁
      refine ⟨a, by rw [← hl]; exact b, c.trans hl, d, hs.trans hs', fun x => ?_, fun h => (g' h).trans (hg h), fun A k₁ k₂ k₃ => ?_, fun A N K l k₁ k₂ k₃ k₄ => ?_⟩
      have gg := (gT.append g₁).shrink e₁
      · rw [f, owns_scope hD hS hd gT gg]
      · exact i₁ A k₁ k₂ (Clean.all gT (q₁ A k₁ k₂ k₃) (k₃.shrink hs))
      · obtain ⟨b, hl, hb, hb'⟩ := q₂ A N K l k₁ k₂ k₃ k₄
        exact i₂ A N _ l k₁ k₂ (Clean.push gT hl hb (k₃.shrink hs)) hb'
  /- A call, of anything of the right type. -/
  have call : ∀ {Ψ' δ' vs ps ε' r body T S cur' as' env' k f xs}, HasTy D P none' Ψ' as'.length (params ps ++ T) body r ε' S → DT D P none' [] δ' (.many Ψ') → (∀ x ∈ S, x.done D none') →
      Good D P s.live (fun x => owns Γ' env x + F x) (params ps) vs → Good D P s.live (fun x => owns Γ' env x + F x) T env' →
      (∀ x, owns T env' x = 0) → (∀ a ∈ ε', a ∈ ε) → cur' ∈ s.live → (∀ a ∈ as', a ∈ s.live) → Shrinks Γ Γ' →
      (∀ x, owns Γ env x = owns (params ps) vs x + owns Γ' env x) →
      (∀ A : Nat → Prop, A 0 ∧ A cur → (∀ a ∈ as, A a) → Clean A (fun _ => true) Γ env → vs.inside A ∧ env'.inside A ∧ (A 0 ∧ A cur') ∧ ∀ a ∈ as', A a) →
      (∀ (A : Nat → Prop) N K, A 0 ∧ A cur → (∀ a ∈ as.take N, A a) → Clean A K Γ env → clean N K (.app k f xs) → vs.inside A ∧ env'.inside A ∧ (A 0 ∧ A cur') ∧ ∀ a ∈ as', A a) →
      Post D P s cur as env (.app k f xs) r ε Γ Γ' F (evalWith R P j s cur' as' δ' ((vs.again cur' (R body)).app env') body) := by
    intro Ψ' δ' vs ps ε' r body T S cur' as' env' k f xs h hδ' hd g₁ g₂ h0 hε hc ha hs ho n₁ n₂
    have g₁ := g₁.again (m := R body) hc
    have := ih h hδ' rfl (g₁.append g₂) ok hc ha (fun x => by rw [hh, ho, own_append g₁, h0, again_owns]; omega)
    revert this
    cases evalWith R P j s cur' as' δ' ((vs.again cur' (R body)).app env') body with
    | timeout => exact id
    | fault => exact id
    | abort l => exact fun x h => x fun m => h (hε _ m)
    | ok s' v =>
      rintro ⟨a, b, c, d, e₁, f, g', i, _⟩
      have all : ∀ A : Nat → Prop, (vs.inside A ∧ env'.inside A ∧ (A 0 ∧ A cur') ∧ ∀ a ∈ as', A a) → v.inside A := fun A h => by
        refine i A h.2.2.1 h.2.2.2 (Clean.all g₁ (again_inside h.2.2.1.2 h.1) ?_)
        exact fun i s v _ _ _ e => get_inside h.2.1 e
      refine ⟨a, b, c, d, hs, fun x => ?_, fun h => g' fun m => h (hε _ m), fun A k₁ k₂ k₃ => all A (n₁ A k₁ k₂ k₃), fun A N K _ k₁ k₂ k₃ k₄ => all A (n₂ A N K k₁ k₂ k₃ k₄)⟩
      rw [f, own_done hD ((g₁.append g₂).shrink e₁) hd]; show _ + 0 + (_ + _) = _; omega
  /- The arena that a call is in. -/
  have callee : ∀ {k : Option Nat}, (∀ i, k = some i → i < n) → ∃ cur', callIn cur as k = some cur' ∧ cur' ∈ s.live ∧
      (∀ A : Nat → Prop, A 0 ∧ A cur → (∀ a ∈ as, A a) → A 0 ∧ A cur') ∧
      ∀ (A : Nat → Prop) N, A 0 ∧ A cur → (∀ a ∈ as.take N, A a) → k.all (· < N) → A 0 ∧ A cur' := by
    intro k c
    cases k with
    | none => exact ⟨cur, rfl, hc, fun _ x _ => x, fun _ _ x _ _ => x⟩
    | some k =>
      have := c k rfl
      have hk : as[k]? = some (as[k]'(by omega)) := List.getElem?_eq_getElem _
      refine ⟨_, hk, ha _ (List.getElem_mem _), fun A x y => ⟨x.1, y _ (List.getElem_mem _)⟩, fun A N x y q => ⟨x.1, ?_⟩⟩
      simp only [Option.all_some, decide_eq_true_eq] at q
      exact y _ (List.mem_of_getElem? (i := k) (by simp [q]))
  cases h with
  | var a =>
    obtain ⟨v, hv, ht, hi, hs, ho⟩ := a.run hD g
    simp only [evalWith, hv]
    exact ⟨ht, hi, rfl, ok, hs, fun x => by rw [hh, ho], fun _ => rfl, fun A _ _ c => a.clean c rfl hv, fun A N K _ _ _ c k => a.clean c k hv⟩
  | lit => exact ⟨.int, trivial, rfl, ok, .refl _, fun x => by simp [hh, Val.ids], fun _ => rfl, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  | arith a b =>
    obtain ⟨v, hv, ht, _⟩ := a.run g
    obtain ⟨w, hw, ht', _⟩ := b.run g
    obtain ⟨_, rfl⟩ := ht.of_int; obtain ⟨_, rfl⟩ := ht'.of_int
    simp only [evalWith, hv, hw]
    exact ⟨.int, trivial, rfl, ok, .refl _, fun x => by simp [hh, Val.ids], fun _ => rfl, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  | say a b =>
    obtain ⟨v, hv, ht, _⟩ := a.run g
    obtain ⟨_, rfl⟩ := ht.of_int
    simp only [evalWith, hv]
    exact ⟨.int, trivial, rfl, ⟨ok.live, ok.once, ok.fresh, ok.root, ok.tops⟩, .refl _, fun x => by simp [hh, Val.ids], fun h => absurd b h, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  | glob θ η a b c =>
    obtain ⟨l, S, hb, hd⟩ := hP.glob _ _ _ a
    have hb' := hb.sub hD (η := η) (Δ' := none') ⟨b, hD.drop⟩
    rw [← params_sub θ η l] at hb'
    exact ⟨.fn (by simp [Prog.code, a]) hb' (done_sub ⟨b, hD.drop⟩ hd) (fun _ h => h) (c.close hδ), trivial, rfl, ok, .refl _,
      fun x => by simp [hh, Val.ids], fun _ => rfl, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  | top θ η a b c =>
    rename_i g₀ σ body ds
    obtain ⟨hp, hε, hd, hok⟩ := hP.top _ _ _ a
    have c' := c.close hδ
    have hd' : has D .dup none' (σ.r.sub θ η) := Inst.at (Δ := σ.caps) ⟨b, hD.drop⟩ hd
    simp only [evalWith]
    split
    · -- It's been made, and what it is does for these types too.
      rename_i v hv
      obtain ⟨hi, σ', _, a', t⟩ := ok.tops _ _ _ hv
      rw [a] at a'; cases a'
      have t := t θ η b c'
      exact ⟨t, hi.mono (fun _ e => e ▸ ok.root) _, rfl, ok, .refl _, fun x => by rw [hh, t.dup hD hd' x]; omega, fun _ => rfl,
        fun A x _ _ => hi.mono (fun _ e => e ▸ x.1) _, fun A N K _ x _ _ _ => hi.mono (fun _ e => e ▸ x.1) _⟩
    · exact fun _ => rfl
    · -- It's made now. What that gives is the same whatever types it's for, so it's right for them all.
      simp only [a]
      have ok₁ : (s.mark g₀ (ds.sub δ) .busy).Ok D P := ⟨ok.live, ok.once, ok.fresh, ok.root, fun g' δ' v h => by
        simp only [St.mark] at h; split at h
        · cases h
        · exact ok.tops _ _ _ h⟩
      have made : ∀ θ' η', (∀ a c, σ.caps a c → has D c none' (θ' a)) → DT D P none' [] (ds.sub δ) (.many (σ.preds.map (psub θ' η'))) →
          ∃ S, Post D P (s.mark g₀ (ds.sub δ) .busy) 0 [] .nil body (σ.r.sub θ' η') [] [] S (fun x => owns Γ env x + F x)
            (evalWith R P j (s.mark g₀ (ds.sub δ) .busy) 0 [] (ds.sub δ) .nil body) := fun θ' η' b' c' => by
        obtain ⟨S, t, _⟩ := hok.at hD (θ := θ') (η := η') b'
        rw [hp, hε] at t
        exact ⟨S, ih t c' rfl trivial ok₁ ok.root (by simp) (fun x => by simpa [St.mark, owns, params, Ty.sub] using hh x)⟩
      obtain ⟨S, this⟩ := made θ η b c'
      revert this made
      cases evalWith R P j (s.mark g₀ (ds.sub δ) .busy) 0 [] (ds.sub δ) .nil body with
      | timeout => exact fun _ => id
      | fault => exact fun _ => id
      | abort l => exact fun _ x _ => x (by simp)
      | ok s' v =>
        rintro made ⟨t, _, l', ok', hs, hh', hg, i, _⟩
        have hi : v.inside (· = 0) := i _ ⟨rfl, rfl⟩ (by simp) .nil
        have hS : S = [] := by simpa using hs.1
        refine ⟨t, hi.mono (fun _ e => e ▸ ok.root) _, l', ⟨ok'.live, ok'.once, ok'.fresh, ok'.root, fun g' δ' w h => ?_⟩, .refl _,
          fun x => ?_, fun _ => hg (by simp), fun A x _ _ => hi.mono (fun _ e => e ▸ x.1) _, fun A N K _ x _ _ _ => hi.mono (fun _ e => e ▸ x.1) _⟩
        · simp only [St.mark] at h; split at h
          · rename_i e; obtain ⟨rfl, rfl⟩ := e; cases h
            exact ⟨hi, σ, body, a, fun θ' η' b' c' => (made θ' η' b' c').elim fun _ h => h.1⟩
          · exact ok'.tops _ _ _ h
        · have := hh' x; subst hS; simp only [St.mark, owns] at this ⊢; omega
  | meth θ η a b c d =>
    rename_i d₀ c₀ m σ ds
    have a' := a.close hδ
    have d' := d.close hδ
    generalize hg : Goal.one c₀ (θ 0) = g₀ at a'
    simp only [evalWith]
    generalize d₀.sub δ = D₀ at a' ⊢
    cases a' with
    | param h => simp at h
    | nil | cons => cases hg
    | @inst k I ds' θ₁ η₁ e f h =>
      injection hg with hc₀ h0; subst hc₀
      obtain ⟨body, hbody, l, S, hb, hd⟩ := hP.inst _ _ e _ _ b
      have I' : Inst D (I.method σ).caps none' (meet θ₁ θ) := by
        refine ⟨fun x k h => ?_, hD.drop⟩
        simp only [Instance.method] at h
        simp only [meet]
        split at h
        · rw [ite_eq_left ‹_›]; exact f _ _ h
        · rw [ite_eq_right ‹_›]; exact c _ _ h
      have hb' := hb.sub hD (η := emeet η₁ η) I'
      rw [← params_sub _ _ l] at hb'
      simp only [Instance.method, self_meet h0, self_emeet] at hb'
      refine ⟨.fn (by simp [Prog.code, e, hbody]) hb' (done_sub I' hd) (fun _ h => h) ?_, trivial, rfl, ok, .refl _,
        fun x => by simp [hh, Val.ids], fun _ => rfl, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
      have := h.append d'
      have e₁ : ∀ ps : List Pred, (ps.map (psub evens eevens)).map (psub (meet θ₁ θ) (emeet η₁ η)) = ps.map (psub θ₁ η₁) := fun ps => by simp [psub, evens_meet]
      have e₂ : ∀ ps : List Pred, (ps.map (psub I.self eodds)).map (psub (meet θ₁ θ) (emeet η₁ η)) = ps.map (psub θ η) := fun ps => by simp [psub, self_meet h0]
      simpa only [Instance.method, List.map_append, e₁, e₂] using this
  | lam hk' l a b d =>
    rename_i k _ _ _ _ _ _ _
    obtain ⟨ht, hi, hk, _⟩ := a.run hD g
    have hn' : k = (as.take k).length := by simp [hn, hk']
    have ha' : ∀ a ∈ as.take k, a ∈ s.live := fun x m => ha x (List.mem_of_mem_take m)
    rw [hn'] at b
    have hv := VT.clo (α := cur) (as := as.take k) (loc := false) (loc' := false) (m := 1) (i := 0) (ps := fun _ => _) (ε' := fun _ => _) (r := fun _ => _) (fs := fun _ => _) (S := fun _ => _) (ε := _) ht hk (fun _ _ => b) (fun _ _ => d) (by simp) (fun _ h => h) hδ Nat.one_pos
    simp only [evalWith, hc, ite_true]
    exact ⟨hv, ⟨hc, ha', hi⟩, rfl, ok, .refl _, fun x => by simp [hh, hv.dup hD rfl], fun _ => rfl,
      fun A x y c => ⟨x.2, fun z m => y z (List.mem_of_mem_take m), a.clean c (held_true _)⟩,
      fun A N K _ x y c q => by
        simp only [clean, Bool.and_eq_true, decide_eq_true_eq] at q
        exact ⟨x.2, fun z m => y z (take_sub q.1 m), a.clean c q.2⟩⟩
  | locl hk' l a b d b' d' =>
    rename_i k _ _ _ _ _ _ _ _ _
    obtain ⟨ht, hi, hk, hf⟩ := a.run hD g
    have hn' : k = (as.take k).length := by simp [hn, hk']
    have ha' : ∀ a ∈ as.take k, a ∈ s.live := fun x m => ha x (List.mem_of_mem_take m)
    rw [hn'] at b
    have hv := VT.clo (α := cur) (as := as.take k) (loc := true) (loc' := true) (m := 1) (i := 0) (ps := fun _ => _) (ε' := fun _ => _) (r := fun _ => _) (fs := fun _ => _) (S := fun _ => _) ht hk (fun _ _ => b) (fun _ _ => d) (by simp) (fun _ h => h) hδ Nat.one_pos
    simp only [evalWith, hc, ite_true]
    exact scope (T := [_]) (S := [_]) (fs := .cons _ .nil) rfl (fun _ => rfl) (fun A x y c => ⟨⟨x.2, fun z m => y z (List.mem_of_mem_take m), a.clean c (held_true _)⟩, trivial⟩)
      (fun A N K _ x y c q => ⟨_, rfl, one fun h => by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact ⟨x.2, fun z m => y z (take_sub h.1 m), a.clean c h.2⟩, q⟩) b' hn rfl (by simpa using d')
      ⟨⟨hv, ⟨hc, ha', hi⟩, hf⟩, trivial⟩ g ok hc ha (.refl _) (fun x => by simp [hh, owns])
  | group hk' l a b d b' e d' =>
    rename_i k m loc mask ct fs b₀ S₀ ps ε' r S
    obtain ⟨ht, hi, hk, hf⟩ := a.run hD g
    have hn' : k = (as.take k).length := by simp [hn, hk']
    have ha' : ∀ a ∈ as.take k, a ∈ s.live := fun x m => ha x (List.mem_of_mem_take m)
    rw [hn'] at b
    have hv : ∀ i, i < m → VT D P (.clo cur (as.take k) δ (env.mask mask) m fs i) (.arr loc (ps i) (ε' i) (r i)) :=
      fun i h => .clo ht hk b d id (fun _ h => h) hδ h
    simp only [evalWith, hc, ite_true]
    have gs := selves_good (F := F) hv ⟨hc, ha', hi⟩ (fun _ => hf) (m := m) (i := 0) (by omega)
    exact scope (T := group loc ps ε' r 0 m) rfl (fun _ => rfl)
      (fun A x y c => selves_inside ⟨x.2, fun z m => y z (List.mem_of_mem_take m), a.clean c (held_true _)⟩)
      (fun A N K _ x y c q => ⟨List.replicate m (k ≤ N && held K mask), by simp [group_length], (by
        intro i v h h'
        rw [List.getElem?_replicate] at h; split at h
        · simp only [Option.some.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
          exact get_inside (selves_inside ⟨x.2, fun z m => y z (take_sub h.1 m), a.clean c h.2⟩) h'
        · cases h), q⟩) b' hn (by simp [group_length, e]) d'
      gs g ok hc ha (.refl _) (fun x => by rw [selves_owns hD gs, Nat.zero_add]; exact hh x)
  | app a b c d =>
    rename_i f loc ps ε' k xs
    obtain ⟨vs, hvs, _, _, hs, gv, ho⟩ := d.run hD g
    obtain ⟨vf, hvf, ht, hi, hf⟩ := a.run (g.shrink hs)
    obtain ⟨cur', hk, hc', called, called'⟩ := callee c
    simp only [evalWith, hvf, hvs, hk]
    cases ht with
    | con h => simp [Ty.isData] at h
    | clo t k' h d' l m hδ' hi' =>
      rename_i env' ct loc' n' Ψ' fs i' δ' α as' ps' ε'' r' S _
      show Post D P s cur as env _ _ ε Γ Γ' F (if α ∈ s.live then _ else _)
      rw [ite_eq_left hi.1]
      have gs := selves_good (F := fun x => owns Γ' env x + F x) (loc := loc') (ps := ps') (ε := ε'') (r := r')
        (fun i h' => VT.clo (α := α) t k' h d' id (fun _ h => h) hδ' h') hi (fun _ => hf) (m := n') (i := 0) (by omega)
      have gc := good_params (F := fun x => owns Γ' env x + F x) (capOk_isList k') t hi.2.2 hf
      have all : ∀ {A : Nat → Prop}, (Val.clo α as' δ' env' n' fs i').inside A → ((selves α as' δ' env' n' fs 0 n').app env').inside A :=
        fun h => inside_app (selves_inside h) h.2.2
      refine call (h i' hi') hδ' (d' i' hi') gv (gs.append gc) ?_ (fun x h => b _ (m x h)) hc' hi.2.1 hs ho ?_ ?_
      · intro x; rw [own_append gs, selves_owns hD gs, capOk_owns hD k' t x]
      · intro A x y c
        have := a.clean (c.shrink hs) rfl hvf
        exact ⟨d.clean hD g c (by simp) hvs, all this, called A x y, this.2.1⟩
      · intro A N K x y w q
        simp only [clean, Bool.and_eq_true] at q
        have := a.clean (w.shrink hs) q.2.1 hvf
        exact ⟨d.clean hD g w q.2.2 hvs, all this, called' A N x y q.1, this.2.1⟩
    | fn e h d' m hδ' =>
      show Post D P s cur as env _ _ ε Γ Γ' F (match P.code _ with | some b => _ | none => _)
      rw [e]
      have := call (T := []) (env' := .nil) (as' := []) (cur' := cur') (k := k) (f := f) (xs := xs) (by simpa using h) hδ' d' gv trivial (fun x => rfl) (fun x h => b _ (m x h)) hc' (by simp) hs ho
        (fun A x y c => ⟨d.clean hD g c (by simp) hvs, trivial, called A x y, by simp⟩)
        (fun A N K x y w q => by
          simp only [clean, Bool.and_eq_true] at q
          exact ⟨d.clean hD g w q.2.2 hvs, trivial, called' A N x y q.1, by simp⟩)
      rwa [show (vs.again cur' _).app .nil = vs.again cur' _ from good_app_nil (gv.again hc')] at this
  | call θ η a b c e hk d q =>
    rename_i g₀ σ body ds k xs ms
    obtain ⟨vs, hvs, _, _, hs, gv, ho⟩ := d.run hD g
    obtain ⟨cur', hk', hc', called, called'⟩ := callee hk
    obtain ⟨l, S, hb, hd⟩ := hP.glob _ _ _ a
    have hb' := hb.sub hD (η := η) (Δ' := none') ⟨b, hD.drop⟩
    rw [← params_sub θ η l] at hb'
    have := ih (as := []) (cur := cur') hb' (c.close hδ) rfl (gv.again (m := R body) hc') ok hc' (by simp) (fun x => by rw [hh, ho, again_owns]; omega)
    simp only [evalWith, hvs, hk', Prog.code, a, Option.map_some]
    revert this
    cases evalWith R P j s cur' [] (ds.sub δ) (vs.again cur' (R body)) body with
    | timeout => exact id
    | fault => exact id
    | abort l => exact fun x h => x fun m => h (e _ m)
    | ok s' v =>
      rintro ⟨a₁, b₁, c₁, d₁, e₁, f₁, g₁, i₁, i₂⟩
      refine ⟨a₁, b₁, c₁, d₁, hs, fun x => ?_, fun h => g₁ fun m => h (e _ m), fun A x y w => ?_, fun A N K _ x y w p => ?_⟩
      · rw [f₁, own_done hD ((gv.again hc').shrink e₁) (done_sub ⟨b, hD.drop⟩ hd)]; show _ + 0 + (_ + _) = _; omega
      · exact i₁ A (called A x y) (by simp) fun i s v _ _ _ e => get_inside (again_inside (called A x y).2 (d.clean hD g w (by simp) hvs)) e
      · simp only [clean, Bool.and_eq_true] at p
        rcases q with rfl | q
        · exact i₁ A (called' A N x y p.1) (by simp) fun i s v _ _ _ e => again_got (called' A N x y p.1).2 (fun v e => d.kept hD g w p.2 hvs i v (by simp [Core.kept, push]) e) e
        · exact i₂ A 0 _ (Nat.zero_le _) (called' A N x y p.1) (by simp) (fun i s v k _ _ e => again_got (called' A N x y p.1).2 (fun v e => d.kept hD g w p.2 hvs i v k e) e) q
  | con l a k =>
    rename_i xs d tag
    obtain ⟨vs, hvs, ht, hi, hs, gv, ho⟩ := a.run hD g
    have hw : (D.fieldsAt d tag τ).owned := owned_sub (hD.owned d tag)
    simp only [evalWith, hvs]
    cases hl : D.lin d with
    | true =>
      simp only [ite_true]
      exact ⟨.con l ht (by simp) (fun _ _ => hl), hi, rfl, ok.new, hs, fun x => by rw [new_heap ok, hh, ho, own_fields hw gv, Val.ids]; omega,
        fun _ => rfl, fun A _ _ c => inside_lin.2 (a.clean hD g c (by simp) hvs), fun A N K _ _ _ c k => inside_lin.2 (a.clean hD g c k hvs)⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, hc, ite_true]
      exact ⟨.con l ht (fun _ _ => ⟨hl, k.resolve_left (by simp [hl])⟩) (by simp), ⟨hc, hi⟩, rfl, ok, hs, fun x => by rw [hh, ho, own_fields hw gv, Val.ids],
        fun _ => rfl, fun A x _ c => ⟨x.2, a.clean hD g c (by simp) hvs⟩, fun A N K _ x _ c k => ⟨x.2, a.clean hD g c k hvs⟩⟩
  | «open» l k u₁ u₂ a b₁ c₁ d₁ b₂ c₂ d₂ =>
    rename_i d p ρ q i Γ₁ t S₁ f S₂
    obtain ⟨v, hv, ht, hi, hs, ho⟩ := a.run hD g
    cases ht with
    | int | nil | cons | clo | fn => simp [Ty.isData] at l
    | @con fs d' tag _ p hd ht q₁ q₂ =>
    obtain rfl := isData_unique l hd
    have hw : (D.fieldsAt d tag ρ).owned := owned_sub (hD.owned d tag)
    cases p with
    | rgn α => simp [k] at q₁
    | lin c =>
      have hl : s.heap c ≠ 0 := by rw [hh, ho]; simp [Val.ids]
      simp only [evalWith, hv, hl, ite_false, ite_true]
      have gf := good_owned (F := F) hw ht hi
      have hh' : ∀ x, (s.free c).heap x = owns (params (D.fieldsAt d tag ρ)) fs x + owns Γ₁ env x + F x := fun x =>
        free_heap ok (by rw [hh, ho, own_fields hw gf, Val.ids]; omega)
      cases tag
      · exact scope rfl (fun _ => rfl) (fun A _ _ c => inside_lin.1 (a.clean c rfl hv)) (fun A N K _ _ _ c k => ⟨_, by simpa using flats_params u₂, fields_clean hD ht u₂ (fun x => inside_lin.1 (a.clean c x hv)), by simp only [clean, Bool.and_eq_true] at k; exact k.2⟩) b₂ hn c₂ d₂ gf (g.shrink hs) (ok.free c) hc ha hs hh'
      · exact scope rfl (fun _ => rfl) (fun A _ _ c => inside_lin.1 (a.clean c rfl hv)) (fun A N K _ _ _ c k => ⟨_, by simpa using flats_params u₁, fields_clean hD ht u₁ (fun x => inside_lin.1 (a.clean c x hv)), by simp only [clean, Bool.and_eq_true] at k; exact k.1⟩) b₁ hn c₁ d₁ gf (g.shrink hs) (ok.free c) hc ha hs hh'
  | lookAny _ hk => simp [none'] at hk
  | look l u₁ u₂ a b₁ c₁ d₁ b₂ c₂ d₂ =>
    rename_i p d ρ q i t S₁ f S₂
    obtain ⟨v, hv, ht, hi, hf⟩ := g.get a
    cases ht with
    | int | nil | cons | clo | fn => simp [Ty.isData] at l
    | @con fs d' tag _ p hd ht q₁ q₂ =>
    obtain rfl := isData_unique l hd
    cases p with
    | rgn α =>
      simp only [evalWith, hv, hi.1, ite_true]
      have gf := good_views (F := F) (fields_isList hD) ht hi.2 hf
      have hh' : ∀ x, s.heap x = owns (views (D.fieldsAt d tag ρ)) fs x + owns Γ env x + F x := fun x => by
        rw [hh, own_views gf, Nat.zero_add]
      cases tag
      · exact scope rfl (fun _ => rfl) (fun A _ _ c => (c i _ _ rfl a (by simp) hv).2) (fun A N K _ _ _ c k => ⟨_, by simpa using flats_views u₂, fields_clean hD ht u₂ (fun x => (c i _ _ x a (by simp) hv).2), by simp only [clean, Bool.and_eq_true] at k; exact k.2⟩) b₂ hn c₂ d₂ gf g ok hc ha (.refl _) hh'
      · exact scope rfl (fun _ => rfl) (fun A _ _ c => (c i _ _ rfl a (by simp) hv).2) (fun A N K _ _ _ c k => ⟨_, by simpa using flats_views u₁, fields_clean hD ht u₁ (fun x => (c i _ _ x a (by simp) hv).2), by simp only [clean, Bool.and_eq_true] at k; exact k.1⟩) b₁ hn c₁ d₁ gf g ok hc ha (.refl _) hh'
    | lin c =>
      have hl : s.heap c ≠ 0 := by rw [hh]; have := hf c (by simp [Val.ids]; omega); omega
      simp only [evalWith, hv, hl, ite_false, Bool.false_eq_true]
      have gf := good_views (F := F) (fields_isList hD) ht hi (fun x p => hf x (by simp [Val.ids]; omega))
      have hh' : ∀ x, s.heap x = owns (views (D.fieldsAt d tag ρ)) fs x + owns Γ env x + F x := fun x => by
        rw [hh, own_views gf, Nat.zero_add]
      cases tag
      · exact scope rfl (fun _ => rfl) (fun A _ _ c => inside_lin.1 (c i _ _ rfl a (by simp) hv)) (fun A N K _ _ _ c k => ⟨_, by simpa using flats_views u₂, fields_clean hD ht u₂ (fun x => inside_lin.1 (c i _ _ x a (by simp) hv)), by simp only [clean, Bool.and_eq_true] at k; exact k.2⟩) b₂ hn c₂ d₂ gf g ok hc ha (.refl _) hh'
      · exact scope rfl (fun _ => rfl) (fun A _ _ c => inside_lin.1 (c i _ _ rfl a (by simp) hv)) (fun A N K _ _ _ c k => ⟨_, by simpa using flats_views u₁, fields_clean hD ht u₁ (fun x => inside_lin.1 (c i _ _ x a (by simp) hv)), by simp only [clean, Bool.and_eq_true] at k; exact k.1⟩) b₁ hn c₁ d₁ gf g ok hc ha (.refl _) hh'
  | ifz a b₁ b₂ =>
    obtain ⟨v, hv, ht, _⟩ := a.run g
    obtain ⟨z, rfl⟩ := ht.of_int
    simp only [evalWith, hv]
    by_cases hz : z = 0
    · simp only [hz, ite_true]
      exact scope (T := []) (S := []) (fs := .nil) rfl (fun _ => rfl) (fun _ _ _ _ => trivial) (fun A N K _ _ _ _ k => ⟨[], rfl, by simp, by simp only [clean, Bool.and_eq_true] at k; simpa only [push_nil] using k.1⟩) b₁ hn rfl (by simp) trivial g ok hc ha (.refl _) (by simpa [owns] using hh)
    · simp only [hz, ite_false]
      exact scope (T := []) (S := []) (fs := .nil) rfl (fun _ => rfl) (fun _ _ _ _ => trivial) (fun A N K _ _ _ _ k => ⟨[], rfl, by simp, by simp only [clean, Bool.and_eq_true] at k; simpa only [push_nil] using k.2⟩) b₂ hn rfl (by simp) trivial g ok hc ha (.refl _) (by simpa [owns] using hh)
  | lett a b d fl =>
    have := ih a hδ hn g ok hc ha hh
    revert this
    simp only [evalWith]
    cases evalWith R P j s cur as δ env _ with
    | timeout => exact id
    | fault => exact id
    | abort l => exact id
    | ok s₁ v =>
      rintro ⟨t₁, i₁, l₁, ok₁, hs, hh₁, hg, j₁, j₂⟩
      exact scope (T := [_]) (S := [_]) (fs := .cons v .nil) l₁ hg (fun A x y c => ⟨j₁ A x y c, trivial⟩)
        (fun A N K l x y c k => ⟨_, rfl, one fun h => by
          rcases Bool.or_eq_true_iff.1 h with h | h
          · exact t₁.flat hD A (fl h)
          · exact j₂ A N K l x y c h, k⟩) b hn rfl (by simpa using d)
        ⟨⟨t₁, i₁⟩, trivial⟩ (g.shrink hs) ok₁ hc ha hs (by simpa [owns] using hh₁)
  | arena b hf =>
    have old : ∀ α ∈ s.live, α ∈ s.next :: s.live := fun _ h => List.mem_cons_of_mem _ h
    have := ih (s := { s with live := s.next :: s.live, next := s.next + 1 }) (cur := cur) (as := as ++ [s.next]) (F := F) b hδ (by simp [hn])
      (g.live old) ⟨fun α h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (ok.live α h), ok.once, ok.fresh, old _ ok.root, ok.tops⟩ (old _ hc)
      (fun a h => by
        rcases List.mem_append.1 h with h | h
        · exact old _ (ha a h)
        · simp at h; simp [h]) hh
    revert this
    simp only [evalWith]
    cases evalWith R P j _ cur (as ++ [s.next]) δ env _ with
    | timeout => exact id
    | fault => exact id
    | abort l => exact id
    | ok s₁ v =>
      rintro ⟨t₁, i₁, l₁, ok₁, hs, hh₁, hg, j₁, j₂⟩
      have out : ∀ A : Nat → Prop, A 0 ∧ A cur → (∀ a ∈ as, A a) → Clean A (fun _ => true) _ env → v.inside A := fun A x y c => by
        rcases hf with hf | hf
        · exact t₁.flat hD _ hf
        · exact j₂ A _ _ (by simp [hn]) x (by simpa [← hn] using y) c hf
      have hl : s₁.live.erase s.next = s.live := by rw [l₁]; simp
      exact ⟨t₁, out _ ⟨ok.root, hc⟩ ha g.clean, hl, ⟨fun α h => ok₁.live α (List.mem_of_mem_erase h), ok₁.once, ok₁.fresh, hl ▸ ok.root, ok₁.tops⟩, hs, hh₁, hg,
        out, fun A N K l x y c k => j₂ A N K (by simp; omega) x (by rwa [List.take_append_of_le_length l]) c k⟩
  | lend a b c =>
    rename_i i b' σ
    obtain ⟨v, hv, ht, hi⟩ := g.get a
    have := ih (F := fun x => v.ids x + F x) b hδ hn (g.set_view a hv) ok hc ha
      (fun x => by rw [hh, own_set (s := .view σ) g a hv (by simp)]; omega)
    revert this
    simp only [evalWith]
    cases evalWith R P j s cur as δ env _ with
    | timeout => exact id
    | fault => exact id
    | abort l => exact id
    | ok s₁ w =>
      rintro ⟨t₁, i₁, l₁, ok₁, hs, hh₁, hg, j₁, j₂⟩
      have hs' := set_view_shrinks a c hs
      exact ⟨t₁, i₁, l₁, ok₁, hs', fun x => by
        have h₁ : s₁.heap x = w.ids x + owns _ env x + (v.ids x + F x) := hh₁ x
        rw [h₁, own_set (s := .view σ) (g.shrink hs') c hv (by simp)]; omega, hg,
        fun A x y c => j₁ A x y (set_view_clean a c), fun A N K l x y c k => j₂ A N K l x y (set_view_clean a c) k⟩
  | drop a b =>
    rename_i i σ
    obtain ⟨v, hv, ht, hi⟩ := g.get a
    obtain ⟨s', e, ok', l', g', h'⟩ := dropVal_ok hD ht b (G := fun x => owns (Γ.set i .gone) env x + F x) ok hi
      (fun x => by rw [hh, own_set (s := .gone) g a hv (by simp)]; omega)
    simp only [evalWith, hv, e]
    exact ⟨.int, trivial, l', ok', .set _ _, fun x => by simp [h', Val.ids], fun _ => g', fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ => trivial⟩
  | copy a b =>
    obtain ⟨v, hv, ht, hi, hf⟩ := a.run g
    obtain ⟨s', v', e, t', i', ok', l', g', h'⟩ := copyVal_ok hD ht b ok hc hi (fun x p => by rw [hh]; exact hf x p)
    simp only [evalWith, hv, e]
    exact ⟨t', i'.mono (fun a e => by rw [e]; exact hc) _, l', ok', .refl _, fun x => by rw [h', hh]; omega, fun _ => g',
      fun A x _ _ => i'.mono (fun a e => by rw [e]; exact x.2) _, fun A N K _ x _ _ _ => i'.mono (fun a e => by rw [e]; exact x.2) _⟩
  | error => exact fun _ => rfl

/-! ## The theorem -/

def St.start : St := { live := [0], next := 1, heap := fun _ => 0, fresh := 0, log := [], tops := fun _ _ => .unmade }

theorem St.start_ok : St.start.Ok D P := ⟨by simp [St.start], by simp [St.start], by simp [St.start], by simp [St.start], by simp [St.start]⟩

/-- Running a program, which starts in one arena. Whatever it does:

    - It never uses what's been freed, frees anything twice, or gets stuck (it isn't a fault).
    - The arenas in use at the end are the ones that there were, and all of its result is in them.
    - The linear cells in use are the ones in its result, each there once.
    - If its type is pure, it says nothing, even if it ends in an error. -/
theorem safety (hD : D.Ok) (hP : P.Ok D) (h : HasTy D P none' [] 0 [] e τ ε []) (j : Nat) :
    match evalWith R P j .start 0 [] .nil .nil e with
    | .timeout => True
    | .fault => False
    | .abort log => .io ∉ ε → log = []
    | .ok s v => VT D P v τ ∧ s.live = [0] ∧ v.inside (· = 0) ∧ (∀ x, s.heap x = v.ids x) ∧ (∀ x, v.ids x ≤ 1) ∧ (.io ∉ ε → s.log = []) := by
  have := run (R := R) hD hP j (s := .start) (cur := 0) (as := []) (env := .nil) (F := fun _ => 0) h .nil rfl trivial
    St.start_ok (by simp [St.start]) (by simp) (by simp [St.start, owns])
  revert this
  cases evalWith R P j .start 0 [] .nil .nil e with
  | timeout | fault | abort => exact id
  | ok s v =>
    rintro ⟨a, b, c, d, _, f, g, _, _⟩
    have f' : ∀ x, s.heap x = v.ids x := fun x => by simpa [owns] using f x
    exact ⟨a, c, b.mono (by simp [St.start]) _, f', fun x => by rw [← f']; exact d.once x, g⟩

/-- So a program that gives a number has freed everything linear. -/
theorem no_leaks (hD : D.Ok) (hP : P.Ok D) (h : HasTy D P none' [] 0 [] e .int ε []) (hr : evalWith R P j .start 0 [] .nil .nil e = .ok s v) :
    ∀ x, s.heap x = 0 := by
  have := safety (R := R) hD hP h j
  rw [hr] at this
  obtain ⟨a, _, _, b, _⟩ := this
  obtain ⟨_, rfl⟩ := a.of_int
  exact b

/-! ## Top-level values -/

/-- Nothing that's been made is changed. -/
def Keeps (s s' : St) : Prop := ∀ g δ v, s.tops g δ = .done v → s'.tops g δ = .done v

theorem Keeps.trans {a b c : St} (h : Keeps a b) (h' : Keeps b c) : Keeps a c := fun g δ v x => h' g δ v (h g δ v x)
theorem Keeps.of {s s' : St} (h : s'.tops = s.tops) : Keeps s s' := fun _ _ _ x => h ▸ x

theorem dropVal_tops : ∀ {v s s'}, dropVal v s = some s' → s'.tops = s.tops
  | .int _, _, _, h | .nil, _, _, h | .clo _ _ _ _ _ _ _, _, _, h | .fn _ _, _, _, h => by simp [dropVal] at h; rw [h]
  | .con (.rgn _) _ fs, _, _, h => by
    simp only [dropVal] at h; split at h
    · exact dropVal_tops h
    · cases h
  | .con (.lin _) _ fs, _, _, h => by
    simp only [dropVal] at h; split at h
    · cases h
    · exact (dropVal_tops h).trans rfl
  | .cons v r, _, _, h => by
    simp only [dropVal] at h; split at h
    · exact (dropVal_tops h).trans (dropVal_tops ‹_›)
    · cases h

theorem copyVal_tops {cur} : ∀ {v s s' v'}, copyVal cur v s = some (s', v') → s'.tops = s.tops
  | .int _, _, _, _, h | .nil, _, _, _, h => by simp [copyVal] at h; rw [h.1]
  | .clo _ _ _ _ _ _ _, _, _, _, h | .fn _ _, _, _, _, h => by simp [copyVal] at h
  | .con p _ fs, _, _, _, h => by
    simp only [copyVal] at h; split at h
    · split at h
      · rename_i e
        have := copyVal_tops e
        cases p <;> (cases h; exact this)
      · cases h
    · cases h
  | .cons v r, _, _, _, h => by
    simp only [copyVal] at h; split at h
    · split at h
      · cases h; exact (copyVal_tops ‹copyVal cur r _ = _›).trans (copyVal_tops ‹copyVal cur v _ = _›)
      · cases h
    · cases h

/-- Whatever is run, typed or not, a top-level value that's been made stays what it was. -/
theorem eval_keeps : ∀ j {s cur as δ env e s' v}, evalWith R P j s cur as δ env e = .ok s' v → Keeps s s' := by
  intro j
  induction j with
  | zero => intro _ _ _ _ _ _ _ _ h; cases h
  | succ j ih =>
    intro s cur as δ env e s' v h
    cases e with
    | top g ds =>
      simp only [evalWith] at h; split at h
      · cases h; exact .of rfl
      · cases h
      · rename_i hu; split at h
        · split at h
          · rename_i e; cases h
            intro g' δ' w x
            have n : ¬(g' = g ∧ δ' = ds.sub δ) := by rintro ⟨rfl, rfl⟩; simp [hu] at x
            have := ih e g' δ' w (by simpa only [St.mark, n, ite_false] using x)
            simpa only [St.mark, n, ite_false] using this
          · rename_i hn; exact absurd h (hn _ _)
        · cases h
    | lett _ e b =>
      simp only [evalWith] at h; split at h
      · rename_i e; exact (ih e).trans (ih h)
      · rename_i hn; exact absurd h (hn _ _)
    | arena b =>
      simp only [evalWith] at h; split at h
      · rename_i e; cases h; exact fun g δ v x => ih e g δ v x
      · rename_i hn; exact absurd h (hn _ _)
    | drop i =>
      simp only [evalWith] at h; split at h
      · split at h
        · rename_i e; cases h; exact .of (dropVal_tops e)
        · cases h
      · cases h
    | copy i =>
      simp only [evalWith] at h; split at h
      · split at h
        · rename_i e; cases h; exact .of (copyVal_tops e)
        · cases h
      · cases h
    | case own i _ _ t f =>
      simp only [evalWith] at h
      repeat' split at h
      all_goals first | (cases h; done) | exact fun g δ v x => ih h g δ v x
    | _ =>
      simp only [evalWith] at h
      repeat' split at h
      all_goals first | (cases h; exact .of rfl) | (cases h; done) | exact ih h

/-- So it's only made once. After its first use, it's there for any other, from anywhere, and
    using it does nothing. -/
theorem top_once {j s cur as δ env g ds s₁ v} (h : evalWith R P j s cur as δ env (.top g ds) = .ok s₁ v)
    {j' s₂ cur' as' δ' env' e w} (h' : evalWith R P j' s₁ cur' as' δ' env' e = .ok s₂ w)
    {k cur'' as'' δ'' env'' ds'} (hd : ds'.sub δ'' = ds.sub δ) : evalWith R P (k + 1) s₂ cur'' as'' δ'' env'' (.top g ds') = .ok s₂ v := by
  have made : s₁.tops g (ds.sub δ) = .done v := by
    cases j with
    | zero => cases h
    | succ j =>
      simp only [evalWith] at h; split at h
      · cases h; assumption
      · cases h
      · split at h
        · split at h
          · cases h; simp [St.mark]
          · rename_i hn; exact absurd h (hn _ _)
        · cases h
  simp only [evalWith, hd, eval_keeps j' h' _ _ _ made]

/-! ## Ordinary and linear -/

/-- Everything ordinary in a value, however deep, and in what its functions captured too, has
    nothing linear in it. -/
def Val.pure : Val → Prop
  | .con (.rgn _) _ fs => (∀ x, fs.ids x = 0) ∧ fs.pure
  | .con (.lin _) _ fs => fs.pure
  | .clo _ _ _ env _ _ _ => env.pure
  | .cons v r => v.pure ∧ r.pure
  | _ => True

/-- An ordinary value never has anything linear in it. It's so whatever its type is of, so all
    that there can be of a `List File` is an empty one. -/
theorem VT.pure (hD : D.Ok) {v τ} (h : VT D P v τ) : v.pure := by
  induction h with
  | int | nil | fn => trivial
  | cons _ _ i j => exact ⟨i, j⟩
  | @con fs d tag τ p hd ht a b ih => cases p with
    | rgn α => exact ⟨ht.dup hD (a α rfl).2, ih⟩
    | lin l => exact ih
  | clo _ _ _ _ _ _ _ _ ih => exact ih

/-- The same by its type: something of a data type that isn't linear holds nothing that is. -/
theorem VT.ordinary (hD : D.Ok) {v τ d} (h : VT D P v τ) (hd : τ.isData d) (hl : D.lin d = false) : ∀ x, v.ids x = 0 := by
  cases h with
  | int | nil | cons | clo | fn => simp [Ty.isData] at hd
  | @con fs d' tag _ p hd' ht a b =>
    obtain rfl := isData_unique hd hd'
    cases p with
    | rgn α => exact ht.dup hD (a α rfl).2
    | lin l => simp [b l rfl] at hl

/-- And something linear is always a cell of its own, that isn't in an arena. -/
theorem VT.linear {v τ d} (h : VT D P v τ) (hd : τ.isData d) (hl : D.lin d = true) : ∃ l tag fs, v = .con (.lin l) tag fs := by
  cases h with
  | int | nil | cons | clo | fn => simp [Ty.isData] at hd
  | @con fs d' tag _ p hd' ht a b =>
    obtain rfl := isData_unique hd hd'
    cases p with
    | rgn α => simp [(a α rfl).1] at hl
    | lin l => exact ⟨l, tag, fs, rfl⟩

/-- It's so of what any expression gives, anywhere in a program, and not only at the end. -/
theorem run_pure (hD : D.Ok) (hP : P.Ok D) {j Ψ δ n s cur as env Γ e τ ε Γ' F s' v} (h : HasTy D P none' Ψ n Γ e τ ε Γ')
    (hδ : DT D P none' [] δ (.many Ψ)) (hn : as.length = n) (g : Good D P s.live F Γ env) (ok : s.Ok D P) (hc : cur ∈ s.live)
    (ha : ∀ a ∈ as, a ∈ s.live) (hh : ∀ x, s.heap x = owns Γ env x + F x) (hr : evalWith R P j s cur as δ env e = .ok s' v) : v.pure := by
  have := run (R := R) hD hP j h hδ hn g ok hc ha hh
  rw [hr] at this
  exact this.1.pure hD

/-- Only what's ordinary can be put in something ordinary. -/
theorem con_ordinary {Δ Ψ n Γ tag xs τ ε Γ'} (h : HasTy D P Δ Ψ n Γ (.con false tag xs) τ ε Γ') :
    ∃ d, τ.isData d ∧ D.lin d = false ∧ has D .dup Δ (D.fieldsAt d tag τ) := by
  generalize he : Tm.con false tag xs = e at h
  cases h with
  | con l _ k =>
    injection he with hl ht; subst ht
    exact ⟨_, l, hl.symm, k.resolve_left (by simp [← hl])⟩
  | _ => cases he

/-- What's opened is linear and owned, and is used up. -/
theorem open_linear (hD : D.Ok) {Δ Ψ n Γ i p q t f τ ε Γ'} (h : HasTy D P Δ Ψ n Γ (.case true i p q t f) τ ε Γ') :
    ∃ d ρ σ, ρ.isData d ∧ D.lin d = true ∧ Γ[i]? = some (.own σ) ∧ Use D Δ Γ i ρ (Γ.set i .gone) := by
  cases h with
  | «open» l k _ _ a =>
    have hn : has D .dup Δ _ = false := Bool.eq_false_iff.2 fun h => by have := hD.dup _ (has_data rfl l h).1; simp [k] at this
    cases a with
    | dup _ _ x => simp [hn] at x
    | move a b => exact ⟨_, _, _, l, k, a, .move a b⟩

/-- What isn't ordinary is used up by a use, so it can't be used again. It has to have been owned. -/
theorem use_once {Δ Γ i τ Γ'} (h : Use D Δ Γ i τ Γ') (hn : has D .dup Δ τ = false) :
    ∃ σ, Γ[i]? = some (.own σ) ∧ Γ' = Γ.set i .gone := by
  cases h with
  | dup _ _ k => simp [hn] at k
  | move a _ => exact ⟨_, a, rfl⟩

/-- And what isn't used up can't go out of scope, so it can't be ignored. -/
theorem not_ignored {Δ t} (hn : has D .dup Δ t = false) : ¬ (Slot.own t).done D Δ := by simp [Slot.done, hn]

end Core

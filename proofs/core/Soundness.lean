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

variable {D : Data} {P : Prog}

/-! ## What a value may need -/

/-- Its linear cells, each as many times as it's there. -/
def Val.ids : Val → Nat → Nat
  | .con (.lin l) _ fs, x => (if x = l then 1 else 0) + fs.ids x
  | .con (.rgn _) _ fs, x => fs.ids x
  | .clo _ _ env _, x => env.ids x
  | .cons v r, x => v.ids x + r.ids x
  | _, _ => 0

/-- All its ordinary memory is in arenas like this. -/
def Val.inside (A : Nat → Prop) : Val → Prop
  | .con (.lin _) _ fs => fs.inside A
  | .con (.rgn α) _ fs => A α ∧ fs.inside A
  | .clo α as env _ => A α ∧ (∀ a ∈ as, A a) ∧ env.inside A
  | .cons v r => v.inside A ∧ r.inside A
  | _ => True

theorem Val.inside.mono {A B : Nat → Prop} (h : ∀ a, A a → B a) (v : Val) : v.inside A → v.inside B := by
  induction v with
  | int | fn | nil => exact id
  | con p _ _ ih => cases p with
    | lin => exact ih
    | rgn => exact fun x => ⟨h _ x.1, ih x.2⟩
  | clo _ _ _ _ ih => exact fun x => ⟨h _ x.1, fun a m => h _ (x.2.1 a m), ih x.2.2⟩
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
  | con : VT D P fs (D.fieldsAt d tag args) → (∀ α, p = .rgn α → D.lin d = false) → (∀ l, p = .lin l → D.lin d = true) →
      VT D P (.con p tag fs) (.data d args)
  | clo : VT D P env ct → capOk D loc' ct →
      HasTy D P none' as.length (params ps ++ (if loc' then .view (.arr true ps ε' r) else .own (.arr false ps ε' r)) :: params ct) body r ε' S →
      (∀ s ∈ S, s.done D none') → (loc' = true → loc = true) → (∀ a ∈ ε', a ∈ ε) →
      VT D P (.clo α as env body) (.arr loc ps ε r)
  | fn : P g = some G → HasTy D P none' 0 (params ps) G.body r ε' S → (∀ s ∈ S, s.done D none') → (∀ a ∈ ε', a ∈ ε) →
      VT D P (.fn g) (.arr loc ps ε r)

theorem VT.sub {v σ τ} (h : VT D P v σ) (s : Sub σ τ) : VT D P v τ := by
  cases s with
  | refl => exact h
  | arr hl hε => cases h with
    | clo a b c d e f => exact .clo a b c d (fun x => hl (e x)) (fun x m => hε _ (f x m))
    | fn a b c d => exact .fn a b c (fun x m => hε _ (d x m))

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
  | .int | .nil | .var _ => rfl
  | .data _ a => by simp [Ty.sub, Ty.sub_sub θ θ' η η' a]
  | .arr _ a _ r => by simp [Ty.sub, Ty.sub_sub θ θ' η η' a, Ty.sub_sub θ θ' η η' r, esub_esub]
  | .arg _ a r => by simp [Ty.sub, Ty.sub_sub θ θ' η η' a, Ty.sub_sub θ θ' η η' r]
  | .earg _ r => by simp [Ty.sub, Ty.sub_sub θ θ' η η' r, esub_esub]

theorem has_sub {c Δ Δ' θ η} (h : ∀ a, Δ a c → has D c Δ' (θ a)) : ∀ {t : Ty}, has D c Δ t → has D c Δ' (t.sub θ η)
  | .int, _ | .nil, _ => rfl
  | .var a, x => h a x
  | .data _ _, x => by
    simp only [has, Ty.sub, Bool.and_eq_true] at x ⊢
    exact ⟨x.1, has_sub h x.2⟩
  | .arr _ _ _ _, x => x
  | .arg _ _ _, x => by
    simp only [has, Ty.sub, Bool.and_eq_true] at x ⊢
    exact ⟨has_sub h x.1, has_sub h x.2⟩
  | .earg _ _, x => by
    simp only [has, Ty.sub] at x ⊢
    exact has_sub h x

theorem has_nth {c Δ} : ∀ {t : Ty}, has D c Δ t → ∀ i, has D c Δ (t.nth i)
  | .arg _ _ _, x, 0 => by simp only [has, Bool.and_eq_true] at x; exact x.1
  | .arg _ _ _, x, i + 1 => by simp only [has, Bool.and_eq_true] at x; exact has_nth x.2 i
  | .earg _ _, x, i => by simp only [has] at x; simpa [Ty.nth] using has_nth x i
  | .int, _, _ | .nil, _, _ | .var _, _, _ | .data _ _, _, _ | .arr _ _ _ _, _, _ => rfl

/-- What a data type has, its fields have. -/
theorem has_fields (hD : D.Ok) {c Δ d args} (h : has D c Δ (.data d args)) (tag : Bool) :
    has D c Δ (D.fieldsAt d tag args) := by
  simp only [has, Bool.and_eq_true] at h
  exact has_sub (fun a _ => has_nth h.2 a) (hD.fields d tag c h.1)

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

theorem Inst.at {Δ Δ' θ η c t} (i : Inst D Δ Δ' θ) (h : Core.has D c Δ t) : Core.has D c Δ' (Ty.sub θ η t) :=
  has_sub (fun a => i.has a c) h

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

theorem isArgs_sub {θ η} : ∀ {t : Ty}, t.isArgs → (t.sub θ η).isArgs
  | .nil, _ => rfl
  | .arg _ _ r, h => isArgs_sub (t := r) (by simpa only [Ty.isArgs] using h)
  | .earg _ r, h => isArgs_sub (t := r) (by simpa only [Ty.isArgs] using h)

theorem nth_sub (θ η) : ∀ {t : Ty}, t.isArgs → ∀ i, (t.nth i).sub θ η = (t.sub θ η).nth i
  | .nil, _, _ => rfl
  | .arg _ _ _, _, 0 => rfl
  | .arg _ _ _, h, i + 1 => nth_sub θ η (t := _) (by simpa only [Ty.isArgs] using h) i
  | .earg _ _, h, i => by simpa [Ty.nth, Ty.sub] using nth_sub θ η (t := _) (by simpa only [Ty.isArgs] using h) i

theorem enth_sub (θ η) : ∀ {t : Ty}, t.isArgs → ∀ i, esub η (t.enth i) = (t.sub θ η).enth i
  | .nil, _, _ => rfl
  | .earg _ _, _, 0 => rfl
  | .earg _ _, h, i + 1 => enth_sub θ η (t := _) (by simpa only [Ty.isArgs] using h) i
  | .arg _ _ _, h, i => by simpa [Ty.enth, Ty.sub] using enth_sub θ η (t := _) (by simpa only [Ty.isArgs] using h) i

theorem fieldsAt_sub (θ η) {d tag} {args : Ty} (h : args.isArgs) :
    (D.fieldsAt d tag args).sub θ η = D.fieldsAt d tag (args.sub θ η) := by
  simp only [Data.fieldsAt, Ty.sub_sub]
  congr 1
  · funext a; exact nth_sub θ η h a
  · funext e; exact enth_sub θ η h e

section
variable {Δ Δ' : Caps} {θ : Nat → Ty} {η : Nat → Eff}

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

theorem fields_isList (hD : D.Ok) {d tag args} : (D.fieldsAt d tag args).isList :=
  owned_isList (owned_sub (hD.owned d tag))

theorem params_length_sub (θ η) {t : Ty} (h : t.isList) : (params (t.sub θ η)).length = (params t).length := by
  simp [params_sub θ η h]
theorem views_length_sub (θ η) {t : Ty} (h : t.isList) : (views (t.sub θ η)).length = (views t).length := by
  simp [views_sub θ η h]

/-- Whatever type checks with type variables does at any types and effects for them. -/
theorem HasTy.sub (hD : D.Ok) (I : Inst D Δ Δ' θ) (h : HasTy D P Δ n Γ e τ ε Γ') :
    HasTy D P Δ' n (Γ.map (Slot.sub θ η)) e (τ.sub θ η) (esub η ε) (Γ'.map (Slot.sub θ η)) := by
  induction h with
  | var a => exact .var (a.sub I)
  | lit => exact .lit
  | add a b => exact .add a.sub b.sub
  | say a b => exact .say a.sub (esub_io b)
  | glob θ' η' a b =>
    simp only [Ty.sub, Ty.sub_sub, esub_esub]
    exact .glob _ _ a (fun x c h => I.at (b x c h))
  | lam l a _ d ih =>
    have := ih
    simp only [List.map_append, List.map_cons, ← params_sub θ η l, ← params_sub θ η a.isList] at this
    exact .lam (isList_sub l) (a.sub I) this (done_sub I d)
  | locl l a _ d _ d' ih ih' =>
    have := ih
    simp only [List.map_append, List.map_cons, ← params_sub θ η l, ← params_sub θ η a.isList] at this
    exact .locl (isList_sub l) (a.sub I) this (done_sub I d) ih' (done_sub I (S := [_]) (by simpa using d') _ (List.mem_singleton.2 rfl))
  | app a b c d => exact .app a.sub (esub_sub b) c (d.sub I)
  | con l a => exact .con (isArgs_sub l) (by rw [← fieldsAt_sub θ η l]; exact a.sub I)
  | «open» l a _ c d _ c' d' ih ih' =>
    simp only [List.map_append, ← params_sub θ η (fields_isList hD), fieldsAt_sub θ η l] at ih ih'
    refine .open (isArgs_sub l) (a.sub I) ih ?_ (done_sub I d) ih' ?_ (done_sub I d')
    · rw [← fieldsAt_sub θ η l, params_length_sub θ η (fields_isList hD)]; simpa using c
    · rw [← fieldsAt_sub θ η l, params_length_sub θ η (fields_isList hD)]; simpa using c'
  | look l a _ c d _ c' d' ih ih' =>
    simp only [List.map_append, ← views_sub θ η (fields_isList hD), fieldsAt_sub θ η l] at ih ih'
    refine .look (isArgs_sub l) (get_sub a) ih ?_ (done_sub I d) ih' ?_ (done_sub I d')
    · rw [← fieldsAt_sub θ η l, views_length_sub θ η (fields_isList hD)]; simpa using c
    · rw [← fieldsAt_sub θ η l, views_length_sub θ η (fields_isList hD)]; simpa using c'
  | ifz a _ _ ih ih' => exact .ifz a.sub ih ih'
  | lett _ _ d ih ih' => exact .lett ih ih' (done_sub I (S := [_]) (by simpa using d) _ (List.mem_singleton.2 rfl))
  | arena _ a ih => exact .arena ih (a.imp I.at id)
  | lend a _ b ih =>
    simp only [List.map_set] at ih
    exact .lend (get_sub a) ih (get_sub b)
  | drop a b => rw [List.map_set]; exact .drop (get_sub a) (I.at b)
  | copy a b => exact .copy a.sub (I.at b)
  | error => exact .error
end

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

structure St.Ok (s : St) : Prop where
  live : ∀ α ∈ s.live, α < s.next
  once : ∀ x, s.heap x ≤ 1
  fresh : ∀ x, s.fresh ≤ x → s.heap x = 0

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
    simp [Val.ids, i h.1, j h.2]
  | @con fs d tag args p _ a b ih =>
    intro h x
    have hf := ih (has_fields hD h tag) x
    simp only [has, Bool.and_eq_true] at h
    have := hD.dup d h.1
    cases p with
    | rgn => simpa [Val.ids] using hf
    | lin l => simp [b l rfl] at this
  | clo _ hc _ _ hl _ ih =>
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
  | cons _ _ i j => intro h; simp only [has, Bool.and_eq_true] at h; exact ⟨i h.1, j h.2⟩
  | @con fs d tag args p _ a b ih =>
    intro h
    have hf := ih (has_fields hD h tag)
    simp only [has, Bool.and_eq_true] at h
    have := hD.flat d h.1
    cases p with
    | rgn α => simp [a α rfl] at this
    | lin l => exact hf
  | clo => intro h; simp [has] at h

theorem capOk_isList {loc} : ∀ {ct}, capOk D loc ct → ct.isList
  | .nil, _ => rfl
  | .arg _ _ r, h => capOk_isList (ct := r) h.2

theorem capOk_owns (hD : D.Ok) {loc} : ∀ {ct env}, capOk D loc ct → VT D P env ct → ∀ x, owns (params ct) env x = 0
  | .nil, _, _, h, _ => by cases h; rfl
  | .arg v _ r, _, k, h, x => by
    cases h with
    | cons a b =>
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
  | .nil, _, _, h, _, _ => by cases h; trivial
  | .arg v _ r, _, l, h, i, hf => by
    cases h with
    | cons a b =>
      refine ⟨?_, good_params (t := r) (by simpa only [Ty.isList] using l) b i.2 fun x p => hf x (by simp [Val.ids]; omega)⟩
      cases v
      · exact ⟨a, i.1⟩
      · exact ⟨a, i.1, fun x p => hf x (by simp [Val.ids]; omega)⟩

theorem good_views {live F} : ∀ {t vs}, t.isList → VT D P vs t → vs.inside (· ∈ live) → (∀ x, 0 < vs.ids x → 0 < F x) →
    Good D P live F (views t) vs
  | .nil, _, _, h, _, _ => by cases h; trivial
  | .arg v _ r, _, l, h, i, hf => by
    cases h with
    | cons a b =>
      exact ⟨⟨a, i.1, fun x p => hf x (by simp [Val.ids]; omega)⟩,
        good_views (t := r) (by simpa only [Ty.isList] using l) b i.2 fun x p => hf x (by simp [Val.ids]; omega)⟩

theorem own_views {live F} : ∀ {t vs}, Good D P live F (views t) vs → ∀ x, owns (views t) vs x = 0
  | .arg _ _ r, .cons _ _, g, x => by simp [views, owns, own_views (t := r) g.2]
  | .nil, _, _, _ | .int, _, _, _ | .var _, _, _, _ | .data _ _, _, _, _ | .arr _ _ _ _, _, _, _ | .earg _ _, _, _, _ => by simp [views, owns]

/-- An owned field that isn't ordinary isn't checked here: these are for fields that
    are all owned, whose cells are nobody's until they're matched. -/
theorem good_owned {live F} : ∀ {t vs}, t.owned → VT D P vs t → vs.inside (· ∈ live) → Good D P live F (params t) vs
  | .nil, _, _, h, _ => by cases h; trivial
  | .arg v _ r, _, l, h, i => by
    simp only [Ty.owned, Bool.and_eq_true, Bool.not_eq_true'] at l
    obtain ⟨rfl, l⟩ := l
    cases h with
    | cons a b => exact ⟨⟨a, i.1⟩, good_owned (t := r) l b i.2⟩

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

theorem St.Ok.free {s : St} (h : s.Ok) (l) : (s.free l).Ok := by
  refine ⟨h.live, fun x => ?_, fun x hx => ?_⟩ <;> simp only [St.free] <;> split
  · omega
  · exact h.once x
  · rfl
  · exact h.fresh x hx

theorem St.Ok.new {s : St} (h : s.Ok) : s.new.Ok := by
  refine ⟨h.live, fun x => ?_, fun x hx => ?_⟩ <;> simp only [St.new] at * <;> split
  · omega
  · exact h.once x
  · omega
  · exact h.fresh x (by omega)

theorem new_heap {s : St} (h : s.Ok) (x) : s.new.heap x = (if x = s.fresh then 1 else 0) + s.heap x := by
  simp only [St.new]
  split
  · subst x; simp [h.fresh _ (Nat.le_refl _)]
  · omega

/-- Freeing a cell takes it from its owner, and it can't have been anyone else's. -/
theorem free_heap {s : St} (h : s.Ok) {l x G} (e : s.heap x = (if x = l then 1 else 0) + G) : (s.free l).heap x = G := by
  have := h.once x
  simp only [St.free]
  split <;> simp_all <;> omega

theorem dropVal_ok (hD : D.Ok) {v τ} (h : VT D P v τ) : has D .drop none' τ → ∀ {s : St} {G : Nat → Nat}, s.Ok → v.inside (· ∈ s.live) →
    (∀ x, s.heap x = v.ids x + G x) → ∃ s', dropVal v s = some s' ∧ s'.Ok ∧ s'.live = s.live ∧ s'.log = s.log ∧ ∀ x, s'.heap x = G x := by
  induction h with
  | int | nil | fn => exact fun _ s G ok _ e => ⟨s, rfl, ok, rfl, rfl, fun x => by simpa [Val.ids] using e x⟩
  | @cons v t vs r _ _ _ i j =>
    intro h s G ok hi e
    simp only [has, Bool.and_eq_true] at h
    obtain ⟨s₁, e₁, ok₁, l₁, g₁, h₁⟩ := i h.1 (G := fun x => vs.ids x + G x) ok hi.1 (fun x => by rw [e x, Val.ids, Nat.add_assoc])
    obtain ⟨s₂, e₂, ok₂, l₂, g₂, h₂⟩ := j h.2 ok₁ (by rw [l₁]; exact hi.2) h₁
    exact ⟨s₂, by simp [dropVal, e₁, e₂], ok₂, l₂.trans l₁, g₂.trans g₁, h₂⟩
  | @con fs d tag args p _ a b ih =>
    intro h s G ok hi e
    have hf := has_fields hD h tag
    cases p with
    | rgn α =>
      obtain ⟨s', e', r⟩ := ih hf ok hi.2 (by simpa [Val.ids] using e)
      exact ⟨s', by simpa [dropVal, hi.1] using e', r⟩
    | lin l =>
      have hl : s.heap l ≠ 0 := by have := e l; simp [Val.ids] at this; omega
      obtain ⟨s', e', ok', l', g', h'⟩ := ih hf (G := G) (ok.free l) hi (fun x => free_heap ok (by rw [e x, Val.ids, Nat.add_assoc]))
      exact ⟨s', by simpa [dropVal, hl] using e', ok', l', g', h'⟩
  | clo a b c d q f ih =>
    intro h s G ok _ e
    have := VT.dup hD (VT.clo (α := 0) a b c d (loc := false) (fun l => by have := q l; simp [has, this] at h) f) rfl
    exact ⟨s, rfl, ok, rfl, rfl, fun x => by rw [e x]; have := this x; simp only [Val.ids] at this ⊢; omega⟩

theorem copyVal_ok (hD : D.Ok) {v τ} (h : VT D P v τ) : has D .copy none' τ → ∀ {s : St} {cur}, s.Ok → cur ∈ s.live →
    v.inside (· ∈ s.live) → (∀ x, 0 < v.ids x → 0 < s.heap x) →
    ∃ s' v', copyVal cur v s = some (s', v') ∧ VT D P v' τ ∧ v'.inside (· = cur) ∧ s'.Ok ∧ s'.live = s.live ∧ s'.log = s.log ∧
      ∀ x, s'.heap x = v'.ids x + s.heap x := by
  induction h with
  | int => exact fun _ s _ ok _ _ _ => ⟨s, _, rfl, .int, trivial, ok, rfl, rfl, fun x => by simp [Val.ids]⟩
  | nil => exact fun _ s _ ok _ _ _ => ⟨s, _, rfl, .nil, trivial, ok, rfl, rfl, fun x => by simp [Val.ids]⟩
  | fn => intro h; simp [has] at h
  | clo => intro h; simp [has] at h
  | cons _ _ i j =>
    intro h s cur ok hc hi e
    simp only [has, Bool.and_eq_true] at h
    obtain ⟨s₁, v₁, e₁, t₁, i₁, ok₁, l₁, g₁, h₁⟩ := i h.1 ok hc hi.1 (fun x p => e x (by simp [Val.ids]; omega))
    obtain ⟨s₂, v₂, e₂, t₂, i₂, ok₂, l₂, g₂, h₂⟩ := j h.2 (cur := cur) ok₁ (by rw [l₁]; exact hc) (by rw [l₁]; exact hi.2)
      (fun x p => by have := e x (by simp [Val.ids]; omega); have := h₁ x; omega)
    exact ⟨s₂, .cons v₁ v₂, by simp [copyVal, e₁, e₂], .cons t₁ t₂, ⟨i₁, i₂⟩, ok₂, l₂.trans l₁, g₂.trans g₁,
      fun x => by simp [Val.ids, h₂, h₁]; omega⟩
  | @con fs d tag args p _ a b ih =>
    intro h s cur ok hc hi e
    have hf := has_fields hD h tag
    cases p with
    | rgn α =>
      obtain ⟨s', v', e', t', i', ok', l', g', h'⟩ := ih hf ok hc hi.2 (by simpa [Val.ids] using e)
      exact ⟨s', .con (.rgn cur) tag v', by simp [copyVal, usable, hi.1, hc, e'], .con t' (fun _ _ => a α rfl) (by simp),
        ⟨rfl, i'⟩, ok', l', g', by simpa [Val.ids] using h'⟩
    | lin l =>
      have hl := e l (by simp [Val.ids]; omega)
      obtain ⟨s', v', e', t', i', ok', l', g', h'⟩ := ih hf ok hc hi (fun x p => e x (by simp [Val.ids]; omega))
      refine ⟨s'.new, .con (.lin s'.fresh) tag v', ?_, .con t' (by simp) (fun _ _ => b l rfl), i', ok'.new, l', g', fun x => ?_⟩
      · have : s.heap l ≠ 0 := by omega
        simp [copyVal, usable, this, e']
      · rw [new_heap ok', h', Val.ids]; omega

/-! ## Running a program -/

/-- What's true once something has been run. -/
def Post (D : Data) (P : Prog) (s : St) (cur : Nat) (env : Val) (e : Tm) (τ : Ty) (ε : Eff) (Γ Γ' : List Slot) (F : Nat → Nat) : Res → Prop
  | .timeout => True
  | .fault => False
  | .abort log => .io ∉ ε → log = s.log
  | .ok s' v => VT D P v τ ∧ v.inside (· ∈ s.live) ∧ s'.live = s.live ∧ s'.Ok ∧ Shrinks Γ Γ' ∧
      (∀ x, s'.heap x = v.ids x + owns Γ' env x + F x) ∧ (.io ∉ ε → s'.log = s.log) ∧ (endsCopy e → v.inside (· = cur))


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
theorem run (hD : D.Ok) (hP : P.Ok D) : ∀ j {n s cur as env Γ e τ ε Γ' F}, HasTy D P none' n Γ e τ ε Γ' → as.length = n →
    Good D P s.live F Γ env → s.Ok → cur ∈ s.live → (∀ a ∈ as, a ∈ s.live) → (∀ x, s.heap x = owns Γ env x + F x) →
    Post D P s cur env e τ ε Γ Γ' F (eval P j s cur as env e) := by
  intro j
  induction j with
  | zero => intros; trivial
  | succ j ih =>
  intro n s cur as env Γ e τ ε Γ' F h hn g ok hc ha hh
  /- What's bound by a match, or a let, goes out of scope. -/
  have scope : ∀ {n s s₁ : _} {T S Γ₁ : List Slot} {fs e e' F}, s₁.live = s.live → (.io ∉ ε → s₁.log = s.log) → (endsCopy e' → endsCopy e) →
      HasTy D P none' n (T ++ Γ₁) e τ ε (S ++ Γ') → as.length = n → S.length = T.length → (∀ x ∈ S, x.done D none') →
      Good D P s.live F T fs → Good D P s.live F Γ₁ env → s₁.Ok → cur ∈ s.live → (∀ a ∈ as, a ∈ s.live) → Shrinks Γ Γ₁ →
      (∀ x, s₁.heap x = owns T fs x + owns Γ₁ env x + F x) →
      Post D P s cur env e' τ ε Γ Γ' F (eval P j s₁ cur as (fs.app env) e) := by
    intro n s s₁ T S Γ₁ fs e e' F hl hg he h hn hS hd gT g₁ ok hc ha hs hh
    have := ih (F := F) (s := s₁) (cur := cur) h hn (by rw [hl]; exact gT.append g₁) ok (by rw [hl]; exact hc) (by rw [hl]; exact ha)
      (fun x => by rw [hh, own_append gT])
    revert this
    cases eval P j s₁ cur as (fs.app env) e with
    | timeout => exact id
    | fault => exact id
    | abort l => exact fun x h => (x h).trans (hg h)
    | ok s' v =>
      rintro ⟨a, b, c, d, e₁, f, g', i⟩
      have hs' := Shrinks.drop hS e₁
      refine ⟨a, by rw [← hl]; exact b, c.trans hl, d, hs.trans hs', fun x => ?_, fun h => (g' h).trans (hg h), fun h => i (he h)⟩
      have gg := (gT.append g₁).shrink e₁
      rw [f, owns_scope hD hS hd gT gg]
  /- A call, of anything of the right type. -/
  have call : ∀ {vs ps ε' r body T S cur' as' env' k f xs}, HasTy D P none' as'.length (params ps ++ T) body r ε' S → (∀ x ∈ S, x.done D none') →
      Good D P s.live (fun x => owns Γ' env x + F x) (params ps) vs → Good D P s.live (fun x => owns Γ' env x + F x) T env' →
      (∀ x, owns T env' x = 0) → (∀ a ∈ ε', a ∈ ε) → cur' ∈ s.live → (∀ a ∈ as', a ∈ s.live) → Shrinks Γ Γ' →
      (∀ x, owns Γ env x = owns (params ps) vs x + owns Γ' env x) →
      Post D P s cur env (.app k f xs) r ε Γ Γ' F (eval P j s cur' as' (vs.app env') body) := by
    intro vs ps ε' r body T S cur' as' env' k f xs h hd g₁ g₂ h0 hε hc ha hs ho
    have := ih h rfl (g₁.append g₂) ok hc ha (fun x => by rw [hh, ho, own_append g₁, h0]; omega)
    revert this
    cases eval P j s cur' as' (vs.app env') body with
    | timeout => exact id
    | fault => exact id
    | abort l => exact fun x h => x fun m => h (hε _ m)
    | ok s' v =>
      rintro ⟨a, b, c, d, e₁, f, g', _⟩
      refine ⟨a, b, c, d, hs, fun x => ?_, fun h => g' fun m => h (hε _ m), fun h => by simp [endsCopy] at h⟩
      rw [f, own_done hD ((g₁.append g₂).shrink e₁) hd]; show _ + 0 + (_ + _) = _; omega
  cases h with
  | var a =>
    obtain ⟨v, hv, ht, hi, hs, ho⟩ := a.run hD g
    simp only [eval, hv]
    exact ⟨ht, hi, rfl, ok, hs, fun x => by rw [hh, ho], fun _ => rfl, fun h => by simp [endsCopy] at h⟩
  | lit => exact ⟨.int, trivial, rfl, ok, .refl _, fun x => by simp [hh, Val.ids], fun _ => rfl, fun _ => trivial⟩
  | add a b =>
    obtain ⟨v, hv, ht, _⟩ := a.run g
    obtain ⟨w, hw, ht', _⟩ := b.run g
    cases ht; cases ht'
    simp only [eval, hv, hw]
    exact ⟨.int, trivial, rfl, ok, .refl _, fun x => by simp [hh, Val.ids], fun _ => rfl, fun _ => trivial⟩
  | say a b =>
    obtain ⟨v, hv, ht, _⟩ := a.run g
    cases ht
    simp only [eval, hv]
    exact ⟨.int, trivial, rfl, ⟨ok.live, ok.once, ok.fresh⟩, .refl _, fun x => by simp [hh, Val.ids], fun h => absurd b h, fun _ => trivial⟩
  | glob θ η a b =>
    obtain ⟨l, S, hb, hd⟩ := hP _ _ a
    have hb' := hb.sub hD (η := η) (Δ' := none') ⟨b⟩
    rw [← params_sub θ η l] at hb'
    exact ⟨.fn a hb' (done_sub ⟨b⟩ hd) (fun _ h => h), trivial, rfl, ok, .refl _, fun x => by simp [hh, Val.ids], fun _ => rfl, fun h => by simp [endsCopy] at h⟩
  | lam l a b d =>
    obtain ⟨ht, hi, hk, _⟩ := a.run hD g
    subst hn
    have hv := VT.clo (α := cur) (loc := false) (loc' := false) (ε := _) ht hk (by simpa using b) d (by simp) (fun _ h => h)
    simp only [eval, hc, ite_true]
    exact ⟨hv, ⟨hc, ha, hi⟩, rfl, ok, .refl _, fun x => by simp [hh, hv.dup hD rfl], fun _ => rfl, fun h => by simp [endsCopy] at h⟩
  | locl l a b d b' d' =>
    obtain ⟨ht, hi, hk, hf⟩ := a.run hD g
    subst hn
    have hv := VT.clo (α := cur) (loc := true) (loc' := true) ht hk (by simpa using b) d (by simp) (fun _ h => h)
    simp only [eval, hc, ite_true]
    exact scope (T := [_]) (S := [_]) (fs := .cons _ .nil) rfl (fun _ => rfl) (by simp [endsCopy]) b' rfl rfl (by simpa using d')
      ⟨⟨hv, ⟨hc, ha, hi⟩, hf⟩, trivial⟩ g ok hc ha (.refl _) (fun x => by simp [hh, owns])
  | app a b c d =>
    rename_i f loc ps ε' k xs
    obtain ⟨vs, hvs, _, _, hs, gv, ho⟩ := d.run hD g
    obtain ⟨vf, hvf, ht, hi, hf⟩ := a.run (g.shrink hs)
    have hk : ∃ cur', callIn cur as k = some cur' ∧ cur' ∈ s.live := by
      cases k with
      | none => exact ⟨cur, rfl, hc⟩
      | some k =>
        have := c k rfl
        exact ⟨as[k]'(by omega), List.getElem?_eq_getElem _, ha _ (List.getElem_mem _)⟩
    obtain ⟨cur', hk, hc'⟩ := hk
    simp only [eval, hvf, hvs, hk]
    cases ht with
    | clo t k' h d' l m =>
      rename_i env' ct loc' ε'' body S α as'
      show Post D P s cur env _ _ ε Γ Γ' F (if α ∈ s.live then _ else _)
      rw [ite_eq_left hi.1]
      have hself := VT.clo (α := α) t k' h d' (loc := loc') id (fun _ h => h)
      refine call h d' gv ?_ ?_ (fun x h => b _ (m x h)) hc' hi.2.1 hs ho
      · refine ⟨?_, ?_⟩
        · cases loc'
          · exact ⟨hself, hi⟩
          · exact ⟨hself, hi, hf⟩
        · refine good_params (capOk_isList k') t hi.2.2 hf
      · intro x
        cases loc' with
        | false =>
          have h1 := hself.dup hD rfl x
          have g1 := good_params (P := P) (capOk_isList k') t hi.2.2 hf
          simp only [Bool.false_eq_true, ite_false, owns, h1, Nat.zero_add]
          exact capOk_owns hD k' t x
        | true => simp only [ite_true, owns]; exact capOk_owns hD k' t x
    | fn e h d' m =>
      show Post D P s cur env _ _ ε Γ Γ' F (match P _ with | some G => _ | none => _)
      rw [e]
      have := call (T := []) (env' := .nil) (as' := []) (cur' := cur') (k := k) (f := f) (xs := xs) (by simpa using h) d' gv trivial (fun x => rfl) (fun x h => b _ (m x h)) hc' (by simp) hs ho
      rwa [show vs.app .nil = vs from good_app_nil gv] at this
  | con l a =>
    rename_i xs d tag args
    obtain ⟨vs, hvs, ht, hi, hs, gv, ho⟩ := a.run hD g
    have hw : (D.fieldsAt d tag args).owned := owned_sub (hD.owned d tag)
    simp only [eval, hvs]
    cases hl : D.lin d with
    | true =>
      simp only [ite_true]
      exact ⟨.con ht (by simp) (fun _ _ => hl), hi, rfl, ok.new, hs, fun x => by rw [new_heap ok, hh, ho, own_fields hw gv, Val.ids]; omega,
        fun _ => rfl, fun h => by simp [endsCopy] at h⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, hc, ite_true]
      exact ⟨.con ht (fun _ _ => hl) (by simp), ⟨hc, hi⟩, rfl, ok, hs, fun x => by rw [hh, ho, own_fields hw gv, Val.ids],
        fun _ => rfl, fun h => by simp [endsCopy] at h⟩
  | «open» l a b₁ c₁ d₁ b₂ c₂ d₂ =>
    rename_i i d args Γ₁ t S₁ f S₂
    obtain ⟨v, hv, ht, hi, hs, ho⟩ := a.run hD g
    cases ht with
    | @con fs _ tag _ p ht q₁ q₂ =>
    have hw : (D.fieldsAt d tag args).owned := owned_sub (hD.owned d tag)
    cases p with
    | rgn α =>
      simp only [eval, hv, hi.1, ite_true]
      have gf := good_owned (F := F) hw ht hi.2
      have hh' : ∀ x, s.heap x = owns (params (D.fieldsAt d tag args)) fs x + owns Γ₁ env x + F x := fun x => by
        rw [hh, ho, own_fields hw gf]; rfl
      cases tag
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₂ hn c₂ d₂ gf (g.shrink hs) ok hc ha hs hh'
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₁ hn c₁ d₁ gf (g.shrink hs) ok hc ha hs hh'
    | lin c =>
      have hl : s.heap c ≠ 0 := by rw [hh, ho]; simp [Val.ids]
      simp only [eval, hv, hl, ite_false, ite_true]
      have gf := good_owned (F := F) hw ht hi
      have hh' : ∀ x, (s.free c).heap x = owns (params (D.fieldsAt d tag args)) fs x + owns Γ₁ env x + F x := fun x =>
        free_heap ok (by rw [hh, ho, own_fields hw gf, Val.ids]; omega)
      cases tag
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₂ hn c₂ d₂ gf (g.shrink hs) (ok.free c) hc ha hs hh'
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₁ hn c₁ d₁ gf (g.shrink hs) (ok.free c) hc ha hs hh'
  | look l a b₁ c₁ d₁ b₂ c₂ d₂ =>
    rename_i i d args t S₁ f S₂
    obtain ⟨v, hv, ht, hi, hf⟩ := g.get a
    cases ht with
    | @con fs _ tag _ p ht q₁ q₂ =>
    cases p with
    | rgn α =>
      simp only [eval, hv, hi.1, ite_true]
      have gf := good_views (F := F) (fields_isList hD) ht hi.2 hf
      have hh' : ∀ x, s.heap x = owns (views (D.fieldsAt d tag args)) fs x + owns Γ env x + F x := fun x => by
        rw [hh, own_views gf, Nat.zero_add]
      cases tag
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₂ hn c₂ d₂ gf g ok hc ha (.refl _) hh'
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₁ hn c₁ d₁ gf g ok hc ha (.refl _) hh'
    | lin c =>
      have hl : s.heap c ≠ 0 := by rw [hh]; have := hf c (by simp [Val.ids]; omega); omega
      simp only [eval, hv, hl, ite_false, Bool.false_eq_true]
      have gf := good_views (F := F) (fields_isList hD) ht hi (fun x p => hf x (by simp [Val.ids]; omega))
      have hh' : ∀ x, s.heap x = owns (views (D.fieldsAt d tag args)) fs x + owns Γ env x + F x := fun x => by
        rw [hh, own_views gf, Nat.zero_add]
      cases tag
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₂ hn c₂ d₂ gf g ok hc ha (.refl _) hh'
      · exact scope rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₁ hn c₁ d₁ gf g ok hc ha (.refl _) hh'
  | ifz a b₁ b₂ =>
    obtain ⟨v, hv, ht, _⟩ := a.run g
    cases ht with
    | @int z =>
    simp only [eval, hv]
    by_cases hz : z = 0
    · simp only [hz, ite_true]
      exact scope (T := []) (S := []) (fs := .nil) rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₁ hn rfl (by simp) trivial g ok hc ha (.refl _) (by simpa [owns] using hh)
    · simp only [hz, ite_false]
      exact scope (T := []) (S := []) (fs := .nil) rfl (fun _ => rfl) (by simp +contextual [endsCopy]) b₂ hn rfl (by simp) trivial g ok hc ha (.refl _) (by simpa [owns] using hh)
  | lett a b d =>
    have := ih a hn g ok hc ha hh
    revert this
    simp only [eval]
    cases eval P j s cur as env _ with
    | timeout => exact id
    | fault => exact id
    | abort l => exact id
    | ok s₁ v =>
      rintro ⟨t₁, i₁, l₁, ok₁, hs, hh₁, hg, _⟩
      exact scope (T := [_]) (S := [_]) (fs := .cons v .nil) l₁ hg (by simp [endsCopy]) b hn rfl (by simpa using d)
        ⟨⟨t₁, i₁⟩, trivial⟩ (g.shrink hs) ok₁ hc ha hs (by simpa [owns] using hh₁)
  | arena b hf =>
    have old : ∀ α ∈ s.live, α ∈ s.next :: s.live := fun _ h => List.mem_cons_of_mem _ h
    have := ih (s := { s with live := s.next :: s.live, next := s.next + 1 }) (cur := cur) (as := as ++ [s.next]) (F := F) b (by simp [hn])
      (g.live old) ⟨fun α h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (ok.live α h), ok.once, ok.fresh⟩ (old _ hc)
      (fun a h => by
        rcases List.mem_append.1 h with h | h
        · exact old _ (ha a h)
        · simp at h; simp [h]) hh
    revert this
    simp only [eval]
    cases eval P j _ cur (as ++ [s.next]) env _ with
    | timeout => exact id
    | fault => exact id
    | abort l => exact id
    | ok s₁ v =>
      rintro ⟨t₁, i₁, l₁, ok₁, hs, hh₁, hg, he⟩
      have hl : s₁.live.erase s.next = s.live := by rw [l₁]; simp
      refine ⟨t₁, ?_, hl, ⟨fun α h => ok₁.live α (List.mem_of_mem_erase h), ok₁.once, ok₁.fresh⟩, hs, hh₁, hg, ?_⟩
      · rcases hf with hf | hf
        · exact t₁.flat hD _ hf
        · exact (he hf).mono (fun a e => by rw [e]; exact hc) _
      · intro h; simp [endsCopy] at h
  | lend a b c =>
    rename_i i b' σ
    obtain ⟨v, hv, ht, hi⟩ := g.get a
    have := ih (F := fun x => v.ids x + F x) b hn (g.set_view a hv) ok hc ha
      (fun x => by rw [hh, own_set (s := .view σ) g a hv (by simp)]; omega)
    revert this
    simp only [eval]
    cases eval P j s cur as env _ with
    | timeout => exact id
    | fault => exact id
    | abort l => exact id
    | ok s₁ w =>
      rintro ⟨t₁, i₁, l₁, ok₁, hs, hh₁, hg, he⟩
      have hs' := set_view_shrinks a c hs
      exact ⟨t₁, i₁, l₁, ok₁, hs', fun x => by
        have h₁ : s₁.heap x = w.ids x + owns _ env x + (v.ids x + F x) := hh₁ x
        rw [h₁, own_set (s := .view σ) (g.shrink hs') c hv (by simp)]; omega, hg, he⟩
  | drop a b =>
    rename_i i σ
    obtain ⟨v, hv, ht, hi⟩ := g.get a
    obtain ⟨s', e, ok', l', g', h'⟩ := dropVal_ok hD ht b (G := fun x => owns (Γ.set i .gone) env x + F x) ok hi
      (fun x => by rw [hh, own_set (s := .gone) g a hv (by simp)]; omega)
    simp only [eval, hv, e]
    exact ⟨.int, trivial, l', ok', .set _ _, fun x => by simp [h', Val.ids], fun _ => g', fun _ => trivial⟩
  | copy a b =>
    obtain ⟨v, hv, ht, hi, hf⟩ := a.run g
    obtain ⟨s', v', e, t', i', ok', l', g', h'⟩ := copyVal_ok hD ht b ok hc hi (fun x p => by rw [hh]; exact hf x p)
    simp only [eval, hv, e]
    exact ⟨t', i'.mono (fun a e => by rw [e]; exact hc) _, l', ok', .refl _, fun x => by rw [h', hh]; omega, fun _ => g', fun _ => i'⟩
  | error => exact fun _ => rfl

/-! ## The theorem -/

def St.start : St := { live := [0], next := 1, heap := fun _ => 0, fresh := 0, log := [] }

/-- Running a program, which starts in one arena. Whatever it does:

    - It never uses what's been freed, frees anything twice, or gets stuck (it isn't a fault).
    - The arenas in use at the end are the ones that there were, and all of its result is in them.
    - The linear cells in use are the ones in its result, each there once.
    - If its type is pure, it says nothing, even if it ends in an error. -/
theorem safety (hD : D.Ok) (hP : P.Ok D) (h : HasTy D P none' 0 [] e τ ε []) (j : Nat) :
    match eval P j .start 0 [] .nil e with
    | .timeout => True
    | .fault => False
    | .abort log => .io ∉ ε → log = []
    | .ok s v => VT D P v τ ∧ s.live = [0] ∧ v.inside (· = 0) ∧ (∀ x, s.heap x = v.ids x) ∧ (∀ x, v.ids x ≤ 1) ∧ (.io ∉ ε → s.log = []) := by
  have := run hD hP j (s := .start) (cur := 0) (as := []) (env := .nil) (F := fun _ => 0) h rfl trivial
    ⟨by simp [St.start], by simp [St.start], by simp [St.start]⟩ (by simp [St.start]) (by simp) (by simp [St.start, owns])
  revert this
  cases eval P j .start 0 [] .nil e with
  | timeout | fault | abort => exact id
  | ok s v =>
    rintro ⟨a, b, c, d, _, f, g, _⟩
    have f' : ∀ x, s.heap x = v.ids x := fun x => by simpa [owns] using f x
    exact ⟨a, c, b.mono (by simp [St.start]) _, f', fun x => by rw [← f']; exact d.once x, g⟩

/-- So a program that gives a number has freed everything linear. -/
theorem no_leaks (hD : D.Ok) (hP : P.Ok D) (h : HasTy D P none' 0 [] e .int ε []) (hr : eval P j .start 0 [] .nil e = .ok s v) :
    ∀ x, s.heap x = 0 := by
  have := safety hD hP h j
  rw [hr] at this
  obtain ⟨a, _, _, b, _⟩ := this
  cases a
  exact b

end Core

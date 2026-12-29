/-
  A checker that runs. It goes through a term that inference has put types in, and only
  says yes or no: it never works out or changes a type. `check_sound` is that what
  it accepts is well typed, so `accepted_safe`: what it accepts is safe to run.
-/
import Soundness
namespace Core

/-- Terms, with the types that inference finds. -/
inductive ATm
  | var (i : Nat) (τ : Ty) | lit (z : Int) | add (i j : Nat) | say (i : Nat)
  | glob (g : Nat) (ts : List Ty) (es : List Eff)
  | lam (ps : Ty) (ε : Eff) (r : Ty) (mask : List Bool) (body : ATm)
  | locl (ps : Ty) (ε : Eff) (r : Ty) (mask : List Bool) (body b : ATm)
  | app (k : Option Nat) (f : Nat) (xs : List Nat)
  | con (d : Nat) (lin tag : Bool) (args : Ty) (xs : List Nat)
  | case (own : Bool) (i : Nat) (t f : ATm)
  | ifz (i : Nat) (t f : ATm)
  | lett (e b : ATm) | arena (b : ATm) | lend (i : Nat) (b : ATm)
  | drop (i : Nat) | copy (i : Nat) | error (τ : Ty)
  deriving Repr

def ATm.erase : ATm → Tm
  | .var i _ => .var i | .lit z => .lit z | .add i j => .add i j | .say i => .say i
  | .glob g _ _ => .glob g
  | .lam _ _ _ m b => .lam m b.erase
  | .locl _ _ _ m b c => .locl m b.erase c.erase
  | .app k f xs => .app k f xs
  | .con _ l t _ xs => .con l t xs
  | .case o i t f => .case o i t.erase f.erase
  | .ifz i t f => .ifz i t.erase f.erase
  | .lett e b => .lett e.erase b.erase
  | .arena b => .arena b.erase | .lend i b => .lend i b.erase
  | .drop i => .drop i | .copy i => .copy i | .error _ => .error

structure AGlobal where
  name : String
  caps : List (Nat × Cap)
  ps : Ty
  ε : Eff
  r : Ty
  body : ATm

def capsOf (cs : List (Nat × Cap)) : Caps := fun a c => cs.contains (a, c)
def AGlobal.erase (g : AGlobal) : Global := ⟨capsOf g.caps, g.ps, g.ε, g.r, g.body.erase⟩
def progOf (gs : List AGlobal) : Prog := fun g => gs[g]?.map AGlobal.erase

section
variable (D : Data) (gs : List AGlobal) (Δ : Caps)

def subB : Ty → Ty → Bool
  | .arr l ps ε r, .arr l' ps' ε' r' => (!l || l') && ps == ps' && ε.all ε'.contains && r == r'
  | a, b => a == b

def Slot.ty : Slot → Option Ty
  | .own t | .view t => some t
  | .gone => none

def seeB (Γ : List Slot) (i : Nat) (τ : Ty) : Bool :=
  match Γ[i]? with
  | some (.own σ) => subB σ τ
  | some (.view σ) => subB σ τ
  | _ => false

def useB (Γ : List Slot) (i : Nat) (τ : Ty) : Option (List Slot) :=
  if seeB Γ i τ then
    if has D .dup Δ τ then some Γ
    else match Γ[i]? with
      | some (.own _) => some (Γ.set i .gone)
      | _ => none
  else none

def argsB : List Slot → List Nat → Ty → Option (List Slot)
  | Γ, [], .nil => some Γ
  | Γ, i :: xs, .arg false τ ps => match useB D Δ Γ i τ with
    | some Γ₁ => argsB Γ₁ xs ps
    | none => none
  | Γ, _ :: xs, .arg true _ ps => argsB Γ xs ps
  | _, _, _ => none

def viewsB (Γ' : List Slot) : List Nat → Ty → Bool
  | i :: xs, .arg true τ ps => seeB Γ' i τ && viewsB Γ' xs ps
  | _ :: xs, .arg false _ ps => viewsB Γ' xs ps
  | _, _ => true

def capB (loc : Bool) : List Slot → List Bool → Option Ty
  | [], [] => some .nil
  | _ :: Γ, false :: m => (capB loc Γ m).map (.arg false .int)
  | .own σ :: Γ, true :: m => if has D .dup Δ σ then (capB loc Γ m).map (.arg false σ) else none
  | .view σ :: Γ, true :: m =>
    if has D .dup Δ σ then (capB loc Γ m).map (.arg false σ)
    else if loc then (capB loc Γ m).map (.arg true σ) else none
  | _, _ => none

/-- A type, what's left, and whether it can't get to its end, in which case anything could be. -/
abbrev Out := Ty × List Slot × Bool

/-- What's left once what was bound goes out of scope. -/
def leave (k : Nat) : Out → Option Out
  | (τ, Γ', dv) =>
    if dv then some (τ, Γ'.drop k, true)
    else if k ≤ Γ'.length ∧ (Γ'.take k).all (·.done D Δ) then some (τ, Γ'.drop k, false) else none

/-- Two ways through have to leave the same things, unless one ends in an error. -/
def join : Out → Out → Option Out
  | (τ, Γ₁, d₁), (τ', Γ₂, d₂) =>
    if τ = τ' then
      if d₁ then some (τ, Γ₂, d₂)
      else if d₂ then some (τ, Γ₁, false)
      else if Γ₁ = Γ₂ then some (τ, Γ₁, false) else none
    else none

def bodyB (r : Ty) : Option Out → Bool
  | some (τ, S, dv) => τ == r && (dv || S.all (·.done D Δ))
  | none => false

def check (n : Nat) (Γ : List Slot) (e : ATm) (ε : Eff) : Option Out :=
  match e with
  | .var i τ => (useB D Δ Γ i τ).map fun Γ' => (τ, Γ', false)
  | .lit _ => some (.int, Γ, false)
  | .add i j => if seeB Γ i .int ∧ seeB Γ j .int then some (.int, Γ, false) else none
  | .say i => if seeB Γ i .int ∧ .io ∈ ε then some (.int, Γ, false) else none
  | .glob g ts es => match gs[g]? with
    | some G =>
      if G.caps.all fun (a, c) => has D c Δ (ts.getD a .int) then
        some (.arr false (G.ps.sub (ts.getD · .int) (es.getD · [])) (esub (es.getD · []) G.ε) (G.r.sub (ts.getD · .int) (es.getD · [])), Γ, false)
      else none
    | none => none
  | .lam ps ε' r m body => match capB D Δ false Γ m with
    | some ct =>
      if ps.isList ∧ bodyB D Δ r (check n (params ps ++ .own (.arr false ps ε' r) :: params ct) body ε') then
        some (.arr false ps ε' r, Γ, false) else none
    | none => none
  | .locl ps ε' r m body b => match capB D Δ true Γ m with
    | some ct =>
      if ps.isList ∧ bodyB D Δ r (check n (params ps ++ .view (.arr true ps ε' r) :: params ct) body ε') then
        match check n (.view (.arr true ps ε' r) :: Γ) b ε with
        | some o => leave D Δ 1 o
        | none => none
      else none
    | none => none
  | .app k f xs => match Γ[f]?.bind Slot.ty with
    | some (.arr loc ps ε' r) => match argsB D Δ Γ xs ps with
      | some Γ' =>
        if viewsB Γ' xs ps ∧ seeB Γ' f (.arr loc ps ε' r) ∧ ε'.all ε.contains ∧ k.all (· < n) then
          some (r, Γ', false) else none
      | none => none
    | _ => none
  | .con d lin tag args xs => match argsB D Δ Γ xs (D.fieldsAt d tag args) with
    | some Γ' =>
      if args.isArgs ∧ lin = D.lin d ∧ viewsB Γ' xs (D.fieldsAt d tag args) then some (.data d args, Γ', false) else none
    | none => none
  | .case true i t f => match Γ[i]?.bind Slot.ty with
    | some (.data d args) => match useB D Δ Γ i (.data d args) with
      | some Γ₁ =>
        if args.isArgs then
          match check n (params (D.fieldsAt d true args) ++ Γ₁) t ε, check n (params (D.fieldsAt d false args) ++ Γ₁) f ε with
          | some o₁, some o₂ =>
            match leave D Δ (params (D.fieldsAt d true args)).length o₁, leave D Δ (params (D.fieldsAt d false args)).length o₂ with
            | some o₁, some o₂ => join o₁ o₂
            | _, _ => none
          | _, _ => none
        else none
      | none => none
    | _ => none
  | .case false i t f => match Γ[i]? with
    | some (.view (.data d args)) =>
      if args.isArgs then
        match check n (views (D.fieldsAt d true args) ++ Γ) t ε, check n (views (D.fieldsAt d false args) ++ Γ) f ε with
        | some o₁, some o₂ =>
          match leave D Δ (views (D.fieldsAt d true args)).length o₁, leave D Δ (views (D.fieldsAt d false args)).length o₂ with
          | some o₁, some o₂ => join o₁ o₂
          | _, _ => none
        | _, _ => none
      else none
    | _ => none
  | .ifz i t f => if seeB Γ i .int then
      match check n Γ t ε, check n Γ f ε with
      | some o₁, some o₂ => join o₁ o₂
      | _, _ => none
    else none
  | .lett e b => match check n Γ e ε with
    | some (σ, Γ₁, _) => match check n (.own σ :: Γ₁) b ε with
      | some o => leave D Δ 1 o
      | none => none
    | none => none
  | .arena b => match check (n + 1) Γ b ε with
    | some (τ, Γ', dv) => if has D .flat Δ τ ∨ endsCopy b.erase then some (τ, Γ', dv) else none
    | none => none
  | .lend i b => match Γ[i]? with
    | some (.own σ) => match check n (Γ.set i (.view σ)) b ε with
      | some (τ, Γ₂, dv) =>
        if dv then some (τ, Γ, false)
        else if (Γ₂.set i (.own σ)).set i (.view σ) = Γ₂ ∧ (Γ₂.set i (.own σ))[i]? = some (.own σ) then
          some (τ, Γ₂.set i (.own σ), false) else none
      | none => none
    | _ => none
  | .drop i => match Γ[i]? with
    | some (.own σ) => if has D .drop Δ σ then some (.int, Γ.set i .gone, false) else none
    | _ => none
  | .copy i => match Γ[i]?.bind Slot.ty with
    | some τ => if has D .copy Δ τ then some (τ, Γ, false) else none
    | none => none
  | .error τ => some (τ, Γ, true)

def AGlobal.ok (g : AGlobal) : Bool :=
  g.ps.isList && bodyB D (capsOf g.caps) g.r (check D gs (capsOf g.caps) 0 (params g.ps) g.body g.ε)

end

/-! ## Declarations -/

structure Decl where
  lin : Bool
  can : List Cap
  t : Ty
  f : Ty
  deriving Repr

def dataOf (ds : List Decl) : Data where
  lin d := (ds[d]?.map (·.lin)).getD false
  can d c := (ds[d]?.map (·.can.contains c)).getD false
  fields d tag := (ds[d]?.map (if tag then Decl.t else Decl.f)).getD .nil

def dataB (ds : List Decl) : Bool := ds.all fun d =>
  d.t.owned && d.f.owned && d.can.all (fun c => has (dataOf ds) c (fun _ _ => true) d.t && has (dataOf ds) c (fun _ _ => true) d.f) &&
  (!d.can.contains .dup || !d.lin) && (!d.can.contains .flat || d.lin)

/-! ## It's right -/

section
variable {D : Data} {gs : List AGlobal} {Δ : Caps}

theorem subB_sound {σ τ} (h : subB σ τ) : Sub σ τ := by
  unfold subB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at h
    obtain ⟨⟨⟨a, rfl⟩, b⟩, rfl⟩ := h
    exact .arr (fun e => by simpa [e] using a) (fun x m => by simpa using b x m)
  · simp at h; subst h; exact .refl

theorem seeB_sound {Γ i τ} (h : seeB Γ i τ) : See Γ i τ := by
  unfold seeB at h
  split at h
  · exact .mk (.inl ‹_›) (subB_sound h)
  · exact .mk (.inr ‹_›) (subB_sound h)
  · simp at h

theorem useB_sound {Γ i τ Γ'} (h : useB D Δ Γ i τ = some Γ') : Use D Δ Γ i τ Γ' := by
  unfold useB at h
  split at h
  · rename_i hs
    split at h
    · cases h; cases seeB_sound hs with | mk a b => exact .dup a b ‹_›
    · split at h
      · rename_i e; cases h
        simp only [seeB, e] at hs
        exact .move e (subB_sound hs)
      · simp at h
  · simp at h

theorem argsB_sound {Γ'} : ∀ {ps Γ xs}, argsB D Δ Γ xs ps = some Γ' → viewsB Γ' xs ps → Args D Δ Γ' Γ xs ps
  | .nil, _, [], h, _ => by simp [argsB] at h; subst h; exact .nil
  | .arg false _ ps, _, _ :: _, h, v => by
    simp only [argsB] at h
    split at h
    · exact .own (useB_sound ‹_›) (argsB_sound (ps := ps) h (by simpa [viewsB] using v))
    · simp at h
  | .arg true _ ps, _, _ :: _, h, v => by
    simp only [viewsB, Bool.and_eq_true] at v
    exact .view (seeB_sound v.1) (argsB_sound (ps := ps) (by simpa [argsB] using h) v.2)
  | .int, _, [], h, _ | .int, _, _ :: _, h, _ | .var _, _, [], h, _ | .var _, _, _ :: _, h, _
  | .data _ _, _, [], h, _ | .data _ _, _, _ :: _, h, _ | .arr _ _ _ _, _, [], h, _ | .arr _ _ _ _, _, _ :: _, h, _
  | .earg _ _, _, [], h, _ | .earg _ _, _, _ :: _, h, _ | .nil, _, _ :: _, h, _
  | .arg true _ _, _, [], h, _ | .arg false _ _, _, [], h, _ => by simp [argsB] at h

theorem capB_sound {loc} : ∀ {Γ m ct}, capB D Δ loc Γ m = some ct → Captures D Δ loc Γ m ct := by
  intro Γ
  induction Γ with
  | nil => intro m ct h; cases m <;> simp [capB] at h; subst h; exact .nil
  | cons s Γ ih =>
    intro m ct h
    cases m with
    | nil => cases s <;> simp [capB] at h
    | cons b m => cases b with
      | false =>
        have h : (capB D Δ loc Γ m).map (Ty.arg false .int) = some ct := by cases s <;> simpa [capB] using h
        obtain ⟨ct', a, rfl⟩ := Option.map_eq_some_iff.1 h
        exact .skip (ih a)
      | true => cases s with
        | own σ =>
          simp only [capB] at h
          split at h
          · obtain ⟨ct', a, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .dup (.inl rfl) ‹_› (ih a)
          · simp at h
        | view σ =>
          simp only [capB] at h
          split at h
          · obtain ⟨ct', a, rfl⟩ := Option.map_eq_some_iff.1 h
            exact .dup (.inr rfl) ‹_› (ih a)
          · split at h
            · obtain ⟨ct', a, rfl⟩ := Option.map_eq_some_iff.1 h
              exact .view ‹_› (ih a)
            · simp at h
        | gone => simp [capB] at h

/-- What an answer means. -/
def Means (T : List Slot → Prop) (Γ' : List Slot) (dv : Bool) : Prop := T Γ' ∧ (dv = true → ∀ Γ'', T Γ'')

theorem Means.imp {T U : List Slot → Prop} {Γ' dv} (m : Means T Γ' dv) (h : ∀ Γ, T Γ → U Γ) : Means U Γ' dv :=
  ⟨h _ m.1, fun e Γ => h _ (m.2 e Γ)⟩

theorem leave_sound {k τ Γ' dv o} {T : List Slot → Prop} (h : leave D Δ k (τ, Γ', dv) = some o) (m : Means T Γ' dv) :
    o.1 = τ ∧ Means (fun Γ => ∃ S, S.length = k ∧ (∀ s ∈ S, s.done D Δ) ∧ T (S ++ Γ)) o.2.1 o.2.2 := by
  simp only [leave] at h
  split at h
  · rename_i hd
    cases h
    have : ∀ Γ : List Slot, ∃ S : List Slot, S.length = k ∧ (∀ s ∈ S, s.done D Δ) ∧ T (S ++ Γ) := fun Γ =>
      ⟨List.replicate k .gone, by simp, fun s hs => by rw [List.eq_of_mem_replicate hs]; rfl, m.2 hd _⟩
    exact ⟨rfl, this _, fun _ => this⟩
  · split at h
    · rename_i hk
      cases h
      exact ⟨rfl, ⟨Γ'.take k, by simp [hk.1], by simpa using hk.2, by simpa using m.1⟩, by simp⟩
    · simp at h

theorem join_sound {o₁ o₂ o} {T U : List Slot → Prop} (h : join o₁ o₂ = some o) (m₁ : Means T o₁.2.1 o₁.2.2) (m₂ : Means U o₂.2.1 o₂.2.2) :
    o.1 = o₁.1 ∧ o.1 = o₂.1 ∧ Means (fun Γ => T Γ ∧ U Γ) o.2.1 o.2.2 := by
  obtain ⟨τ, Γ₁, d₁⟩ := o₁
  obtain ⟨τ', Γ₂, d₂⟩ := o₂
  simp only [join] at h
  split at h
  · subst τ'
    split at h
    · cases h; exact ⟨rfl, rfl, ⟨m₁.2 ‹_› _, m₂.1⟩, fun e Γ => ⟨m₁.2 ‹_› _, m₂.2 e _⟩⟩
    · split at h
      · cases h; exact ⟨rfl, rfl, ⟨m₁.1, m₂.2 ‹_› _⟩, by simp⟩
      · split at h
        · cases h; subst Γ₂; exact ⟨rfl, rfl, ⟨m₁.1, m₂.1⟩, by simp⟩
        · simp at h
  · simp at h

theorem bodyB_sound {r o n Γ e ε P} (h : bodyB D Δ r o) (ih : ∀ {τ Γ' dv}, o = some (τ, Γ', dv) → Means (HasTy D P Δ n Γ e τ ε) Γ' dv) :
    ∃ S, HasTy D P Δ n Γ e r ε S ∧ ∀ s ∈ S, s.done D Δ := by
  unfold bodyB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    rcases h with h | h
    · exact ⟨[], (ih rfl).2 h _, by simp⟩
    · exact ⟨_, (ih rfl).1, h⟩
  · simp at h

/-- What the checker accepts is well typed. -/
theorem check_sound : ∀ {e n Γ ε τ Γ' dv}, check D gs Δ n Γ e ε = some (τ, Γ', dv) →
    Means (HasTy D (progOf gs) Δ n Γ e.erase τ ε) Γ' dv := by
  intro e
  induction e with
  | var i σ =>
    intro n Γ ε τ Γ' dv h
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨_, a, h⟩ := h; cases h
    exact ⟨.var (useB_sound a), by simp⟩
  | lit z => intro n Γ ε τ Γ' dv h; cases h; exact ⟨.lit, by simp⟩
  | add i j =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i a; cases h; exact ⟨.add (seeB_sound a.1) (seeB_sound a.2), by simp⟩
    · simp at h
  | say i =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i a; cases h; exact ⟨.say (seeB_sound a.1) a.2, by simp⟩
    · simp at h
  | glob g ts es =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i G hG
      split at h
      · rename_i a; cases h
        refine ⟨.glob (G := G.erase) _ _ (by simp [progOf, hG]) (fun x c m => ?_), by simp⟩
        have m : (x, c) ∈ G.caps := by simpa [AGlobal.erase, capsOf] using m
        simpa using List.all_eq_true.1 a _ m
      · simp at h
    · simp at h
  | lam ps ε' r m body ih =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · rename_i a; cases h
        obtain ⟨S, b, c⟩ := bodyB_sound a.2 ih
        exact ⟨.lam a.1 (capB_sound ‹_›) b c, by simp⟩
      · simp at h
    · simp at h
  | locl ps ε' r m body b₀ ih ih' =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · rename_i a; split at h
        · rename_i o ho
          obtain ⟨S, b, c⟩ := bodyB_sound a.2 ih
          obtain ⟨σ, Γ₂, d₂⟩ := o
          obtain ⟨rfl, q⟩ := leave_sound h (ih' ho)
          refine q.imp ?_
          rintro Γ' ⟨S, l, hd, t⟩
          match S, l with
          | [s], _ => exact .locl a.1 (capB_sound ‹_›) b c t (hd s (List.mem_singleton.2 rfl))
        · simp at h
      · simp at h
    · simp at h
  | app k f xs =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · split at h
        · rename_i a; cases h
          refine ⟨.app (seeB_sound a.2.1) (by simpa using a.2.2.1) ?_ (argsB_sound ‹_› a.1), by simp⟩
          rintro i rfl; simpa using a.2.2.2
        · simp at h
      · simp at h
    · simp at h
  | con d l tag args xs =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · rename_i a; cases h; obtain ⟨a, rfl, b⟩ := a
        exact ⟨.con a (argsB_sound ‹_› b), by simp⟩
      · simp at h
    · simp at h
  | case o i t f ih ih' =>
    intro n Γ ε τ Γ' dv h
    cases o with
    | true =>
      simp only [check] at h; split at h
      · split at h
        · split at h
          · rename_i ha; split at h
            · rename_i p₁ p₂ h₁ h₂
              obtain ⟨σ₁, Γ₁, d₁⟩ := p₁
              obtain ⟨σ₂, Γ₂, d₂⟩ := p₂
              split at h
              · rename_i l₁ l₂
                obtain ⟨rfl, m₁⟩ := leave_sound l₁ (ih h₁)
                obtain ⟨rfl, m₂⟩ := leave_sound l₂ (ih' h₂)
                obtain ⟨e₁, e₂, m⟩ := join_sound h m₁ m₂
                simp only at e₁ e₂; subst e₁
                refine m.imp ?_
                rintro Γ' ⟨⟨S, a, b, c⟩, ⟨S', a', b', c'⟩⟩
                exact .open ha (useB_sound ‹_›) c a b (e₂ ▸ c') a' b'
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    | false =>
      simp only [check] at h; split at h
      · split at h
        · rename_i ha; split at h
          · rename_i p₁ p₂ h₁ h₂
            obtain ⟨σ₁, Γ₁, d₁⟩ := p₁
            obtain ⟨σ₂, Γ₂, d₂⟩ := p₂
            split at h
            · rename_i l₁ l₂
              obtain ⟨rfl, m₁⟩ := leave_sound l₁ (ih h₁)
              obtain ⟨rfl, m₂⟩ := leave_sound l₂ (ih' h₂)
              obtain ⟨e₁, e₂, m⟩ := join_sound h m₁ m₂
              simp only at e₁ e₂; subst e₁
              refine m.imp ?_
              rintro Γ' ⟨⟨S, a, b, c⟩, ⟨S', a', b', c'⟩⟩
              exact .look ha ‹_› c a b (e₂ ▸ c') a' b'
            · simp at h
          · simp at h
        · simp at h
      · simp at h
  | ifz i t f ih ih' =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i hs; split at h
      · rename_i p₁ p₂ h₁ h₂
        obtain ⟨σ₁, Γ₁, d₁⟩ := p₁
        obtain ⟨σ₂, Γ₂, d₂⟩ := p₂
        obtain ⟨e₁, e₂, m⟩ := join_sound h (ih h₁) (ih' h₂)
        simp only at e₁ e₂; subst e₁ e₂
        exact ⟨.ifz (seeB_sound hs) m.1.1 m.1.2, fun e Γ => .ifz (seeB_sound hs) (m.2 e Γ).1 (m.2 e Γ).2⟩
      · simp at h
    · simp at h
  | lett e b ih ih' =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i h₁; split at h
      · rename_i o ho
        obtain ⟨σ, Γ₂, d₂⟩ := o
        obtain ⟨rfl, m⟩ := leave_sound h (ih' ho)
        refine m.imp ?_
        rintro Γ' ⟨S, l, hd, t⟩
        match S, l with
        | [s], _ => exact .lett (ih h₁).1 t (hd s (List.mem_singleton.2 rfl))
      · simp at h
    · simp at h
  | arena b ih =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i h₁; split at h
      · cases h; exact ⟨.arena (ih h₁).1 ‹_›, fun e Γ => .arena ((ih h₁).2 e Γ) ‹_›⟩
      · simp at h
    · simp at h
  | lend i b ih =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i ha; split at h
      · rename_i h₁; split at h
        · cases h; exact ⟨.lend ha ((ih h₁).2 ‹_› _) ha, by simp⟩
        · split at h
          · rename_i hb; cases h
            exact ⟨.lend ha (by rw [hb.1]; exact (ih h₁).1) hb.2, by simp⟩
          · simp at h
      · simp at h
    · simp at h
  | drop i =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · cases h; exact ⟨.drop ‹_› ‹_›, by simp⟩
      · simp at h
    · simp at h
  | copy i =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i hs; split at h
      · cases h
        obtain ⟨s, a, b⟩ := Option.bind_eq_some_iff.1 hs
        refine ⟨.copy (.mk ?_ .refl) ‹_›, by simp⟩
        cases s <;> simp_all [Slot.ty]
      · simp at h
    · simp at h
  | error σ => intro n Γ ε τ Γ' dv h; cases h; exact ⟨.error, fun _ _ => .error⟩

theorem prog_sound (h : ∀ g ∈ gs, g.ok D gs) : (progOf gs).Ok D := by
  intro g G hG
  simp only [progOf, Option.map_eq_some_iff] at hG
  obtain ⟨A, hA, rfl⟩ := hG
  have := h A (List.mem_of_getElem? hA)
  simp only [AGlobal.ok, Bool.and_eq_true] at this
  exact ⟨this.1, bodyB_sound this.2 check_sound⟩

theorem data_sound {ds} (h : dataB ds) : (dataOf ds).Ok := by
  simp only [dataB, List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have get : ∀ {d : Nat} {x}, ds[d]? = some x → x ∈ ds := fun e => List.mem_of_getElem? e
  refine ⟨fun d t => ?_, fun d t c hc => ?_, fun d hc => ?_, fun d hc => ?_⟩
  all_goals cases e : ds[d]? with
    | none => simp_all [dataOf, Ty.owned]
    | some x =>
      obtain ⟨⟨⟨⟨a, b⟩, f⟩, g⟩, k⟩ := h x (get e)
      simp only [dataOf, e, Option.map_some, Option.getD_some] at *
      first
        | (cases t <;> simpa using ‹_›)
        | (have := f c (by simpa using hc); cases t <;> simp_all)
        | simp_all

end

/-- The whole of it: a program that the checker accepts doesn't go wrong. -/
def accepts (ds : List Decl) (gs : List AGlobal) : Bool := dataB ds && gs.all fun g => g.ok (dataOf ds) gs

/-- What it comes to for a program whose main, g, takes nothing. -/
theorem accepted_safe {ds : List Decl} {gs : List AGlobal} {g : Nat} {G : AGlobal} (h : accepts ds gs) (hg : gs[g]? = some G) (hp : G.ps = .nil) (j : Nat) :
    match eval (progOf gs) j .start 0 [] .nil G.body.erase with
    | .timeout => True
    | .fault => False
    | .abort log => .io ∉ G.ε → log = []
    | .ok s v => s.live = [0] ∧ v.inside (· = 0) ∧ (∀ x, s.heap x = v.ids x) ∧ (.io ∉ G.ε → s.log = []) := by
  simp only [accepts, Bool.and_eq_true, List.all_eq_true] at h
  have hD := data_sound h.1
  have hP := prog_sound h.2
  obtain ⟨_, S, t, hd⟩ := hP g G.erase (by simp [progOf, hg])
  have t' := t.sub hD (Δ' := none') (θ := fun _ => .int) (η := fun e => [.var e]) ⟨fun _ _ _ => rfl⟩
  have r := run hD hP j (s := .start) (cur := 0) (as := []) (env := .nil) (F := fun _ => 0) t' rfl
    (by simp [AGlobal.erase, hp, params]; trivial) ⟨by simp [St.start], by simp [St.start], by simp [St.start]⟩ (by simp [St.start]) (by simp)
    (by simp [St.start, AGlobal.erase, hp, params, owns])
  have io : .io ∉ G.ε → .io ∉ esub (fun e => [.var e]) G.ε := by
    intro h m; simp only [esub, List.mem_flatMap] at m
    obtain ⟨a, b, c⟩ := m; cases a <;> simp_all
  revert r
  show Post _ _ _ _ _ _ _ _ _ _ _ (eval (progOf gs) j .start 0 [] .nil G.body.erase) → _
  cases eval (progOf gs) j .start 0 [] .nil G.body.erase with
  | timeout | fault => exact id
  | abort l => exact fun x h => x (io h)
  | ok s v =>
    rintro ⟨a, b, c, d, e, f, g', _⟩
    refine ⟨c, b.mono (by simp [St.start]) _, fun x => ?_, fun h => g' (io h)⟩
    have : S.map (Slot.sub (fun _ => .int) fun e => [.var e]) = [] := by
      have := e.1; simpa [AGlobal.erase, hp, params] using this
    rw [f, this]; simp [owns]

end Core

/-
  A checker that runs. It goes through a term that inference has put types in, and only
  says yes or no: it never works out or changes a type. `check_sound` is that what
  it accepts is well typed, so `accepted_safe`: what it accepts is safe to run.
-/
import Soundness
namespace Core

/-- Dictionaries, with the types that each instance is at. -/
inductive ADict
  | param (i : Nat) | inst (k : Nat) (ts : List Ty) (es : List Eff) (ds : ADict) | nil | cons (d rest : ADict)
  deriving Repr, Inhabited

def ADict.erase : ADict → Dict
  | .param i => .param i | .inst k _ _ ds => .inst k ds.erase
  | .nil => .nil | .cons d r => .cons d.erase r.erase

/-- Terms, with the types that inference finds. -/
inductive ATm
  | var (i : Nat) (τ : Ty) | lit (z : Int) | arith (minus : Bool) (i j : Nat) | say (i : Nat)
  | glob (g : Nat) (ts : List Ty) (es : List Eff) (ds : ADict)
  | top (g : Nat) (ts : List Ty) (es : List Eff) (ds : ADict)
  /-- The first of `ts` is the type that the class is at. -/
  | meth (c : Nat) (d : ADict) (m : Nat) (ts : List Ty) (es : List Eff) (ds : ADict)
  | lam (k : Nat) (ps : Ty) (ε : Eff) (r : Ty) (mask : List Bool) (body : ATm)
  | locl (k : Nat) (ps : Ty) (ε : Eff) (r : Ty) (mask : List Bool) (body b : ATm)
  /-- `sig` has the parameters, effects and result of each of the group. -/
  | group (loc : Bool) (k : Nat) (sig : List (Ty × Eff × Ty)) (mask : List Bool) (fs : Nat → ATm) (b : ATm)
  | app (k : Option Nat) (f : Nat) (xs : List Nat)
  | call (k : Option Nat) (g : Nat) (ts : List Ty) (es : List Eff) (ds : ADict) (ms : List Bool) (xs : List Nat)
  | con (d : Nat) (lin tag : Bool) (ρ : Ty) (xs : List Nat)
  /-- `d` and `ρ` are what's matched, which the flat fields, `p` and `q`, were worked out from. -/
  | case (own : Bool) (d : Nat) (ρ : Ty) (i : Nat) (p q : List Bool) (t f : ATm)
  /-- As `case false`, where nothing says which of `d` and its twin it is, and their fields differ: what it is for
      `d`, and then for its twin. They have to be the same code. -/
  | each (d : Nat) (ρ : Ty) (i : Nat) (p q : List Bool) (t f t' f' : ATm)
  | ifz (i : Nat) (t f : ATm)
  /-- `σ` is the type of `e`, which `flat` was worked out from. -/
  | lett (flat : Bool) (σ : Ty) (e b : ATm) | arena (b : ATm) | lend (i : Nat) (b : ATm)
  | drop (i : Nat) | copy (i : Nat) | error (τ : Ty)

def ATm.erase : ATm → Tm
  | .var i _ => .var i | .lit z => .lit z | .arith o i j => .arith o i j | .say i => .say i
  | .glob g _ _ ds => .glob g ds.erase
  | .top g _ _ ds => .top g ds.erase
  | .meth _ d m _ _ ds => .meth d.erase m ds.erase
  | .lam k _ _ _ m b => .lam k m b.erase
  | .locl k _ _ _ m b c => .locl k m b.erase c.erase
  | .group l k sig m fs b => .group l k m sig.length (fun i => (fs i).erase) b.erase
  | .app k f xs => .app k f xs
  | .call k g _ _ ds ms xs => .call k g ds.erase ms xs
  | .con _ l t _ xs => .con l t xs
  | .case o _ _ i p q t f => .case o i p q t.erase f.erase
  | .each _ _ i p q t f _ _ => .case false i p q t.erase f.erase
  | .ifz i t f => .ifz i t.erase f.erase
  | .lett o _ e b => .lett o e.erase b.erase
  | .arena b => .arena b.erase | .lend i b => .lend i b.erase
  | .drop i => .drop i | .copy i => .copy i | .error _ => .error

/-- That it's the same code. It doesn't look in groups, so it says that those aren't. -/
def Tm.sameB : Tm → Tm → Bool
  | .var i, .var j | .say i, .say j | .drop i, .drop j | .copy i, .copy j => i == j
  | .lit i, .lit j => i == j
  | .arith o i j, .arith o' i' j' => o == o' && i == i' && j == j'
  | .glob g d, .glob g' d' | .top g d, .top g' d' => g == g' && d == d'
  | .meth d m e, .meth d' m' e' => d == d' && m == m' && e == e'
  | .lam k m b, .lam k' m' b' => k == k' && m == m' && b.sameB b'
  | .locl k m b c, .locl k' m' b' c' => k == k' && m == m' && b.sameB b' && c.sameB c'
  | .app k f xs, .app k' f' xs' => k == k' && f == f' && xs == xs'
  | .call k g d ms xs, .call k' g' d' ms' xs' => k == k' && g == g' && d == d' && ms == ms' && xs == xs'
  | .con l t xs, .con l' t' xs' => l == l' && t == t' && xs == xs'
  | .case o i p q t f, .case o' i' p' q' t' f' => o == o' && i == i' && p == p' && q == q' && t.sameB t' && f.sameB f'
  | .ifz i t f, .ifz i' t' f' => i == i' && t.sameB t' && f.sameB f'
  | .lett l e b, .lett l' e' b' => l == l' && e.sameB e' && b.sameB b'
  | .arena b, .arena b' => b.sameB b'
  | .lend i b, .lend i' b' => i == i' && b.sameB b'
  | .error, .error => true
  | _, _ => false

theorem sameB_sound : ∀ {t t' : Tm}, t.sameB t' → t = t' := by
  intro t
  induction t <;> intro t' h <;> cases t' <;> simp only [Tm.sameB, Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h <;>
    grind

/-- Signatures, with their classes in a list, so that they can be gone through.
    A type variable is ordinary, so it has Dup, unless it's in `any`: `Any a =>`. That and
    everything in `caps` has to be written. -/
structure AScheme where
  any : List Nat := []
  caps : List (Nat × Cap) := []
  preds : List Pred := []
  ps : Ty
  ε : Eff := []
  r : Ty

structure AInst where
  cls : Nat
  any : List Nat := []
  caps : List (Nat × Cap) := []
  preds : List Pred := []
  head : Ty
  body : List ATm
  /-- For each class that its own extends. -/
  supers : List ADict := []

/-- `any` is for `class Any a =>`. Otherwise only something ordinary can have an instance. -/
structure AClass where
  any : Bool := false
  supers : List Nat := []
  scaps : List Cap := []
  methods : List AScheme

structure AProg where
  globs : List (AScheme × ATm)
  classes : List AClass
  insts : List AInst
  /-- Top-level values. -/
  tops : List (AScheme × ATm) := []

def capsOf (any : List Nat) (cs : List (Nat × Cap)) : Caps := fun a c => cs.contains (a, c) || (c == .dup && !any.contains a)
def AScheme.erase (σ : AScheme) : Scheme := ⟨capsOf σ.any σ.caps, σ.preds, σ.ps, σ.ε, σ.r⟩
def AInst.erase (I : AInst) : Instance := ⟨I.cls, capsOf I.any I.caps, I.preds, I.head, fun m => I.body[m]?.map ATm.erase⟩
def AProg.cls (A : AProg) (c m : Nat) : Option AScheme := A.classes[c]?.bind (·.methods[m]?)
def AProg.supers (A : AProg) (c : Nat) : List Nat := (A.classes[c]?.map (·.supers)).getD []
/-- A class that doesn't say `Any` extends Dup, in effect. -/
def AProg.scaps (A : AProg) (c : Nat) : List Cap := (A.classes[c]?.map fun C => if C.any then C.scaps else .dup :: C.scaps).getD []
def progOf (A : AProg) : Prog where
  glob g := A.globs[g]?.map fun (σ, b) => (σ.erase, b.erase)
  top g := A.tops[g]?.map fun (σ, b) => (σ.erase, b.erase)
  cls c m := (A.cls c m).map AScheme.erase
  supers := A.supers
  scaps := A.scaps
  inst k := A.insts[k]?.map AInst.erase

def tyAt (ts : List Ty) : Nat → Ty := (ts.getD · .int)
def effAt (es : List Eff) : Nat → Eff := (es.getD · [])

/-- The data type that something is. -/
def Ty.head : Ty → Option Nat
  | .con d => some d
  | .app f _ => f.head
  | .eapp f _ => f.head
  | _ => none

section
variable (D : Data) (A : AProg) (Δ : Caps) (Ψ : List Pred)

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

/-- The fields of what's viewed. If it's one of `d` and its twin, and nothing says which, they're
    from `d`, which only says where to look: that it's of that kind is checked, and that its twin's are the same. -/
def matched (d : Nat) (ρ : Ty) : Option (Bool → Ty) :=
  match ρ.hd with
  | .con d' => some (D.fieldsAt d' · ρ)
  | .var g => if Δ g (.kind d) ∧ D.fieldsAs (D.twin d) true ρ = D.fieldsAs d true ρ ∧ D.fieldsAs (D.twin d) false ρ = D.fieldsAs d false ρ then
      some (D.fieldsAs d · ρ) else none
  | _ => none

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

/-- That a signature can be used at these types: each has what's asked of it, and is ordinary
    unless `Any` is. Type variables past the end are Ints. -/
def capsB (any : List Nat) (caps : List (Nat × Cap)) (ts : List Ty) : Bool :=
  caps.all (fun (a, c) => has D c Δ (tyAt ts a)) && (List.range ts.length).all fun a => any.contains a || has D .dup Δ (tyAt ts a)

/-- What a dictionary is for. -/
def dictB : ADict → Option Goal
  | .param i => Ψ[i]?.map fun (c, τ) => .one c τ
  | .inst k ts es ds => match A.insts[k]?, dictB ds with
    | some I, some g =>
      if capsB D Δ I.any I.caps ts ∧ g = .many (I.preds.map (psub (tyAt ts) (effAt es))) then
        some (.one I.cls (I.head.sub (tyAt ts) (effAt es))) else none
    | _, _ => none
  | .nil => some (.many [])
  | .cons d ds => match dictB d, dictB ds with
    | some (.one c τ), some (.many ps) => some (.many ((c, τ) :: ps))
    | _, _ => none

/-- A signature is used at these types, with these dictionaries. -/
def useSig (σ : AScheme) (ts : List Ty) (es : List Eff) (ds : ADict) : Bool :=
  capsB D Δ σ.any σ.caps ts && dictB D A Δ Ψ ds == some (.many (σ.preds.map (psub (tyAt ts) (effAt es))))

def AScheme.at (σ : AScheme) (ts : List Ty) (es : List Eff) : Ty :=
  .arr false (σ.ps.sub (tyAt ts) (effAt es)) (esub (effAt es) σ.ε) (σ.r.sub (tyAt ts) (effAt es))

def bodyB (r : Ty) : Option Out → Bool
  | some (τ, S, dv) => τ == r && (dv || S.all (·.done D Δ))
  | none => false

/-- The parameters, effects and result of number `i`. -/
def sigAt (sig : List (Ty × Eff × Ty)) (i : Nat) : Ty × Eff × Ty := sig[i]?.getD (.nil, [], .nil)
def groupOf (loc : Bool) (sig : List (Ty × Eff × Ty)) : List Slot :=
  group loc (fun i => (sigAt sig i).1) (fun i => (sigAt sig i).2.1) (fun i => (sigAt sig i).2.2) 0 sig.length

def check (n : Nat) (Γ : List Slot) (e : ATm) (ε : Eff) : Option Out :=
  match e with
  | .var i τ => (useB D Δ Γ i τ).map fun Γ' => (τ, Γ', false)
  | .lit _ => some (.int, Γ, false)
  | .arith _ i j => if seeB Γ i .int ∧ seeB Γ j .int then some (.int, Γ, false) else none
  | .say i => if seeB Γ i .int ∧ .io ∈ ε then some (.int, Γ, false) else none
  | .glob g ts es ds => match A.globs[g]? with
    | some (σ, _) => if useSig D A Δ Ψ σ ts es ds then some (σ.at ts es, Γ, false) else none
    | none => none
  | .top g ts es ds => match A.tops[g]? with
    | some (σ, _) => if useSig D A Δ Ψ σ ts es ds then some (σ.r.sub (tyAt ts) (effAt es), Γ, false) else none
    | none => none
  | .meth c d m ts es ds => match A.cls c m with
    | some σ => if useSig D A Δ Ψ σ ts es ds ∧ dictB D A Δ Ψ d = some (.one c (tyAt ts 0)) then some (σ.at ts es, Γ, false) else none
    | none => none
  | .lam k ps ε' r m body => match capB D Δ false Γ m with
    | some ct =>
      if k ≤ n ∧ ps.isList ∧ bodyB D Δ r (check k (params ps ++ .own (.arr false ps ε' r) :: params ct) body ε') then
        some (.arr false ps ε' r, Γ, false) else none
    | none => none
  | .locl k ps ε' r m body b => match capB D Δ true Γ m with
    | some ct =>
      if k ≤ n ∧ ps.isList ∧ bodyB D Δ r (check k (params ps ++ .view (.arr true ps ε' r) :: params ct) body ε') then
        match check n (.view (.arr true ps ε' r) :: Γ) b ε with
        | some o => leave D Δ 1 o
        | none => none
      else none
    | none => none
  | .group loc k sig m fs b => match capB D Δ loc Γ m with
    | some ct =>
      if k ≤ n ∧ (List.range sig.length).all (fun i => (sigAt sig i).1.isList &&
          bodyB D Δ (sigAt sig i).2.2 (check k (params (sigAt sig i).1 ++ (groupOf loc sig ++ params ct)) (fs i) (sigAt sig i).2.1)) then
        match check n (groupOf loc sig ++ Γ) b ε with
        | some o => leave D Δ sig.length o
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
  | .call k g ts es ds ms xs => match A.globs[g]? with
    | some (σ, b) => match argsB D Δ Γ xs (σ.ps.sub (tyAt ts) (effAt es)) with
      | some Γ' =>
        if useSig D A Δ Ψ σ ts es ds ∧ viewsB Γ' xs (σ.ps.sub (tyAt ts) (effAt es)) ∧ (esub (effAt es) σ.ε).all ε.contains ∧ k.all (· < n) ∧
            (ms = [] ∨ clean 0 (kept ms) b.erase) then
          some (σ.r.sub (tyAt ts) (effAt es), Γ', false) else none
      | none => none
    | none => none
  | .con d lin tag ρ xs => match argsB D Δ Γ xs (D.fieldsAt d tag ρ) with
    | some Γ' =>
      if ρ.isData d ∧ lin = D.lin d ∧ viewsB Γ' xs (D.fieldsAt d tag ρ) ∧ (D.lin d = true ∨ has D .dup Δ (D.fieldsAt d tag ρ)) then some (ρ, Γ', false) else none
    | none => none
  | .case true _ _ i p q t f => match Γ[i]?.bind Slot.ty with
    | some ρ => match ρ.head, useB D Δ Γ i ρ with
      | some d, some Γ₁ =>
        if flats D Δ p (D.fieldsAt d true ρ) ∧ flats D Δ q (D.fieldsAt d false ρ) ∧ D.lin d = true then
        match check n (params (D.fieldsAt d true ρ) ++ Γ₁) t ε, check n (params (D.fieldsAt d false ρ) ++ Γ₁) f ε with
        | some o₁, some o₂ =>
          match leave D Δ (params (D.fieldsAt d true ρ)).length o₁, leave D Δ (params (D.fieldsAt d false ρ)).length o₂ with
          | some o₁, some o₂ => join o₁ o₂
          | _, _ => none
        | _, _ => none
        else none
      | _, _ => none
    | none => none
  | .case false d _ i p q t f => match Γ[i]? with
    | some (.view ρ) => match matched D Δ d ρ with
      | some fs =>
        if flats D Δ p (fs true) ∧ flats D Δ q (fs false) then
        match check n (views (fs true) ++ Γ) t ε, check n (views (fs false) ++ Γ) f ε with
        | some o₁, some o₂ =>
          match leave D Δ (views (fs true)).length o₁, leave D Δ (views (fs false)).length o₂ with
          | some o₁, some o₂ => join o₁ o₂
          | _, _ => none
        | _, _ => none
        else none
      | none => none
    | _ => none
  | .each d _ i p q t f t' f' => match Γ[i]? with
    | some (.view ρ) => match ρ.hd with
      | .var g =>
        if Δ g (.kind d) ∧ t.erase.sameB t'.erase ∧ f.erase.sameB f'.erase ∧
            (flats D Δ p (D.fieldsAs d true ρ) ∧ flats D Δ q (D.fieldsAs d false ρ)) ∧
            flats D Δ p (D.fieldsAs (D.twin d) true ρ) ∧ flats D Δ q (D.fieldsAs (D.twin d) false ρ) then
          match check n (views (D.fieldsAs d true ρ) ++ Γ) t ε, check n (views (D.fieldsAs d false ρ) ++ Γ) f ε,
              check n (views (D.fieldsAs (D.twin d) true ρ) ++ Γ) t' ε, check n (views (D.fieldsAs (D.twin d) false ρ) ++ Γ) f' ε with
          | some o₁, some o₂, some o₃, some o₄ =>
            match leave D Δ (views (D.fieldsAs d true ρ)).length o₁, leave D Δ (views (D.fieldsAs d false ρ)).length o₂,
                leave D Δ (views (D.fieldsAs (D.twin d) true ρ)).length o₃, leave D Δ (views (D.fieldsAs (D.twin d) false ρ)).length o₄ with
            | some o₁, some o₂, some o₃, some o₄ => match join o₁ o₂, join o₃ o₄ with
              | some a, some b => join a b
              | _, _ => none
            | _, _, _, _ => none
          | _, _, _, _ => none
        else none
      | _ => none
    | _ => none
  | .ifz i t f => if seeB Γ i .int then
      match check n Γ t ε, check n Γ f ε with
      | some o₁, some o₂ => join o₁ o₂
      | _, _ => none
    else none
  | .lett flat _ e b => match check n Γ e ε with
    | some (σ, Γ₁, _) => if flat = true → has D .flat Δ σ then match check n (.own σ :: Γ₁) b ε with
      | some o => leave D Δ 1 o
      | none => none
      else none
    | none => none
  | .arena b => match check (n + 1) Γ b ε with
    | some (τ, Γ', dv) => if has D .flat Δ τ ∨ clean n (fun _ => true) b.erase then some (τ, Γ', dv) else none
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

/-- A body does what a signature says. The signature's classes are given both ways, as an
    instance's method has them worked out. -/
def sigB (σ : Scheme) (b : ATm) : Bool :=
  σ.ps.isList && bodyB D σ.caps σ.r (check D A σ.caps σ.preds 0 (params σ.ps) b σ.ε)

/-- A top-level value has to be pure, and ordinary. -/
def topB (σ : AScheme) (b : ATm) : Bool :=
  σ.ps == .nil && σ.ε == [] && has D .dup σ.erase.caps σ.r && sigB D A σ.erase b

/-- That an instance's type has what its class extends. -/
def superB (I : AInst) : Bool :=
  (A.supers I.cls).zipIdx.all (fun (c, i) => (I.supers[i]?.bind (dictB D A (capsOf I.any I.caps) I.preds)) == some (.one c I.head)) &&
  (A.scaps I.cls).all fun k => has D k (capsOf I.any I.caps) I.head

def instB (I : AInst) : Bool :=
  superB D A I && (List.range ((A.classes[I.cls]?.map (·.methods.length)).getD 0)).all fun m => match A.cls I.cls m, I.body[m]? with
    | some σ, some b => sigB D A (I.erase.method σ.erase) b
    | _, _ => false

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
  -- The linear ones are in the second half, in the same order.
  twin d := d + ds.length / 2

/-- That each is what it's said to be a kind of, or its twin. -/
def kindsB (ds : List Decl) : Bool := ds.zipIdx.all fun (d, i) => d.can.all fun
  | .kind k => i == k || i == (dataOf ds).twin k
  | _ => true

def dataB (ds : List Decl) : Bool := kindsB ds && ds.all fun d =>
  d.t.owned && d.f.owned && d.can.all (fun c => c.isKind || (has (dataOf ds) c (fun _ _ => true) d.t && has (dataOf ds) c (fun _ _ => true) d.f)) &&
  (!d.can.contains .dup || !d.lin) && (!d.can.contains .dup || d.can.contains .drop) && (!d.can.contains .flat || d.lin)

/-! ## It's right -/

section
variable {D : Data} {A : AProg} {Δ : Caps} {Ψ : List Pred}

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
  | .con _, _, [], h, _ | .con _, _, _ :: _, h, _ | .app _ _, _, [], h, _ | .app _ _, _, _ :: _, h, _ | .arr _ _ _ _, _, [], h, _ | .arr _ _ _ _, _, _ :: _, h, _
  | .eapp _ _, _, [], h, _ | .eapp _ _, _, _ :: _, h, _ | .nil, _, _ :: _, h, _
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

theorem bodyB_sound {r o n Γ e ε P} (h : bodyB D Δ r o) (ih : ∀ {τ Γ' dv}, o = some (τ, Γ', dv) → Means (HasTy D P Δ Ψ n Γ e τ ε) Γ' dv) :
    ∃ S, HasTy D P Δ Ψ n Γ e r ε S ∧ ∀ s ∈ S, s.done D Δ := by
  unfold bodyB at h
  split at h
  · simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, List.all_eq_true] at h
    obtain ⟨rfl, h⟩ := h
    rcases h with h | h
    · exact ⟨[], (ih rfl).2 h _, by simp⟩
    · exact ⟨_, (ih rfl).1, h⟩
  · simp at h

theorem head_isData : ∀ {τ : Ty} {d}, τ.head = some d → τ.isData d
  | .con _, _, h => by simp [Ty.head] at h; simp [Ty.isData, h]
  | .app f _, _, h | .eapp f _, _, h => head_isData (τ := f) (by simpa only [Ty.head] using h)

theorem matched_sound {d ρ fs} (h : matched D Δ d ρ = some fs) :
    (∃ d', ρ.isData d' ∧ fs = (D.fieldsAt d' · ρ)) ∨ ∃ g, ρ.hd = .var g ∧ Δ g (.kind d) ∧ fs = (D.fieldsAs d · ρ) ∧ ∀ tag, D.fieldsAs (D.twin d) tag ρ = D.fieldsAs d tag ρ := by
  unfold matched at h
  split at h
  · cases h; exact .inl ⟨_, isData_hd ‹_›, rfl⟩
  · split at h
    · rename_i x; cases h; exact .inr ⟨_, ‹_›, x.1, rfl, fun tag => by cases tag <;> simp [x.2]⟩
    · simp at h
  · simp at h

theorem caps_sound {any : List Nat} {cs : List (Nat × Cap)} {ts : List Ty} (h : capsB D Δ any cs ts) :
    ∀ a c, capsOf any cs a c → has D c Δ (tyAt ts a) := fun x c m => by
  simp only [capsB, Bool.and_eq_true] at h
  simp only [capsOf, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at m
  rcases m with m | ⟨rfl, m⟩
  · have m : (x, c) ∈ cs := by simpa using m
    simpa using List.all_eq_true.1 h.1 _ m
  · by_cases hx : x < ts.length
    · have := List.all_eq_true.1 h.2 x (List.mem_range.2 hx)
      simpa only [m, Bool.false_or] using this
    · have : tyAt ts x = .int := by simp [tyAt, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt hx)]
      rw [this]; rfl

theorem dictB_sound : ∀ {d g}, dictB D A Δ Ψ d = some g → DT D (progOf A) Δ Ψ d.erase g := by
  intro d
  induction d with
  | param i =>
    intro g h
    simp only [dictB, Option.map_eq_some_iff] at h
    obtain ⟨⟨c, τ⟩, a, rfl⟩ := h
    exact .param a
  | inst k ts es ds ih =>
    intro g h
    simp only [dictB] at h; split at h
    · rename_i I g' hI hg; split at h
      · rename_i a; cases h
        exact .inst (I := I.erase) _ _ (by simp [progOf, hI]) (caps_sound a.1) (a.2 ▸ ih hg)
      · simp at h
    · simp at h
  | nil => intro g h; cases h; exact .nil
  | cons d ds i j =>
    intro g h
    simp only [dictB] at h; split at h
    · rename_i a b; cases h; exact .cons (i a) (j b)
    · simp at h

theorem useSig_sound {σ : AScheme} {ts es ds} (h : useSig D A Δ Ψ σ ts es ds) :
    (∀ a c, σ.erase.caps a c → has D c Δ (tyAt ts a)) ∧ DT D (progOf A) Δ Ψ ds.erase (.many (σ.erase.preds.map (psub (tyAt ts) (effAt es)))) := by
  simp only [useSig, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨caps_sound h.1, dictB_sound h.2⟩

/-- What a match has to be for its fields to be those of `d`. -/
def Arms (D : Data) (P : Prog) (Δ : Caps) (Ψ : List Pred) (n : Nat) (Γ : List Slot) (p q : List Bool) (t f : Tm) (τ : Ty) (ε : Eff) (Γ' : List Slot) (ρ : Ty) (d : Nat) : Prop :=
  (flats D Δ p (D.fieldsAs d true ρ) ∧ flats D Δ q (D.fieldsAs d false ρ)) ∧
  (∃ S, S.length = (views (D.fieldsAs d true ρ)).length ∧ (∀ s ∈ S, s.done D Δ) ∧ HasTy D P Δ Ψ n (views (D.fieldsAs d true ρ) ++ Γ) t τ ε (S ++ Γ')) ∧
  ∃ S, S.length = (views (D.fieldsAs d false ρ)).length ∧ (∀ s ∈ S, s.done D Δ) ∧ HasTy D P Δ Ψ n (views (D.fieldsAs d false ρ) ++ Γ) f τ ε (S ++ Γ')

/-- If it's right for a data type and for its twin, then it is whichever it is. -/
theorem lookAll {P n Γ p q t f τ ε Γ' ρ g k i} (hk : ∀ d k, D.can d (.kind k) → d = k ∨ d = D.twin k) (h : ρ.hd = .var g) (c : Δ g (.kind k)) (hi : Γ[i]? = some (.view ρ))
    (a : Arms D P Δ Ψ n Γ p q t f τ ε Γ' ρ k) (b : Arms D P Δ Ψ n Γ p q t f τ ε Γ' ρ (D.twin k)) :
    HasTy D P Δ Ψ n Γ (.case false i p q t f) τ ε Γ' := by
  have all : ∀ d, ∃ S : List Slot × List Slot, D.can d (.kind k) → (flats D Δ p (D.fieldsAs d true ρ) ∧ flats D Δ q (D.fieldsAs d false ρ)) ∧
      (S.1.length = (views (D.fieldsAs d true ρ)).length ∧ (∀ s ∈ S.1, s.done D Δ) ∧ HasTy D P Δ Ψ n (views (D.fieldsAs d true ρ) ++ Γ) t τ ε (S.1 ++ Γ')) ∧
      (S.2.length = (views (D.fieldsAs d false ρ)).length ∧ (∀ s ∈ S.2, s.done D Δ) ∧ HasTy D P Δ Ψ n (views (D.fieldsAs d false ρ) ++ Γ) f τ ε (S.2 ++ Γ')) := fun d => by
    by_cases x : D.can d (.kind k)
    · have : Arms D P Δ Ψ n Γ p q t f τ ε Γ' ρ d := by rcases hk d k x with rfl | rfl <;> assumption
      obtain ⟨u, ⟨S, s⟩, ⟨S', s'⟩⟩ := this
      exact ⟨(S, S'), fun _ => ⟨u, s, s'⟩⟩
    · exact ⟨([], []), fun y => absurd y x⟩
  obtain ⟨S, s⟩ := Classical.axiomOfChoice all
  exact .lookAny (S₁ := fun d => (S d).1) (S₂ := fun d => (S d).2) h c hi (fun d x => (s d x).1.1) (fun d x => (s d x).1.2)
    (fun d x => (s d x).2.1.2.2) (fun d x => (s d x).2.1.1) (fun d x => (s d x).2.1.2.1)
    (fun d x => (s d x).2.2.2.2) (fun d x => (s d x).2.2.1) (fun d x => (s d x).2.2.2.1)

/-- What the checker accepts is well typed. -/
theorem check_sound (hk : ∀ d k, D.can d (.kind k) → d = k ∨ d = D.twin k) : ∀ {e n Γ ε τ Γ' dv}, check D A Δ Ψ n Γ e ε = some (τ, Γ', dv) →
    Means (HasTy D (progOf A) Δ Ψ n Γ e.erase τ ε) Γ' dv := by
  intro e
  induction e with
  | var i σ =>
    intro n Γ ε τ Γ' dv h
    simp only [check, Option.map_eq_some_iff] at h
    obtain ⟨_, a, h⟩ := h; cases h
    exact ⟨.var (useB_sound a), by simp⟩
  | lit z => intro n Γ ε τ Γ' dv h; cases h; exact ⟨.lit, by simp⟩
  | arith o i j =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i a; cases h; exact ⟨.arith (seeB_sound a.1) (seeB_sound a.2), by simp⟩
    · simp at h
  | say i =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i a; cases h; exact ⟨.say (seeB_sound a.1) a.2, by simp⟩
    · simp at h
  | glob g ts es ds =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i σ b hG
      split at h
      · rename_i a; cases h
        have a := useSig_sound a
        exact ⟨.glob (σ := σ.erase) (b := b.erase) _ _ (by simp [progOf, hG]) a.1 a.2, by simp⟩
      · simp at h
    · simp at h
  | top g ts es ds =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i σ b hG
      split at h
      · rename_i a; cases h
        have a := useSig_sound a
        exact ⟨.top (σ := σ.erase) (b := b.erase) _ _ (by simp [progOf, hG]) a.1 a.2, by simp⟩
      · simp at h
    · simp at h
  | meth c d m ts es ds =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i σ hG
      split at h
      · rename_i a; cases h
        have a₁ := useSig_sound a.1
        exact ⟨.meth (σ := σ.erase) (c := c) _ _ (dictB_sound a.2) (by simp [progOf, hG]) a₁.1 a₁.2, by simp⟩
      · simp at h
    · simp at h
  | lam k ps ε' r m body ih =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · rename_i a; cases h
        obtain ⟨S, b, c⟩ := bodyB_sound a.2.2 ih
        exact ⟨.lam a.1 a.2.1 (capB_sound ‹_›) b c, by simp⟩
      · simp at h
    · simp at h
  | locl k ps ε' r m body b₀ ih ih' =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · rename_i a; split at h
        · rename_i o ho
          obtain ⟨S, b, c⟩ := bodyB_sound a.2.2 ih
          obtain ⟨σ, Γ₂, d₂⟩ := o
          obtain ⟨rfl, q⟩ := leave_sound h (ih' ho)
          refine q.imp ?_
          rintro Γ' ⟨S, l, hd, t⟩
          match S, l with
          | [s], _ => exact .locl a.1 a.2.1 (capB_sound ‹_›) b c t (hd s (List.mem_singleton.2 rfl))
        · simp at h
      · simp at h
    · simp at h
  | group loc k sig m fs b₀ ih ih' =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i ct hct; split at h
      · rename_i a; split at h
        · rename_i o ho
          have a' : ∀ i, i < sig.length → _ := fun i hi => List.all_eq_true.1 a.2 i (List.mem_range.2 hi)
          simp only [Bool.and_eq_true] at a'
          have hb : ∀ i, ∃ S, i < sig.length → HasTy D (progOf A) Δ Ψ k (params (sigAt sig i).1 ++ (groupOf loc sig ++ params ct)) (fs i).erase
              (sigAt sig i).2.2 (sigAt sig i).2.1 S ∧ ∀ s ∈ S, s.done D Δ := fun i => by
            by_cases hi : i < sig.length
            · obtain ⟨S, b, c⟩ := bodyB_sound (a' i hi).2 (ih i)
              exact ⟨S, fun _ => ⟨b, c⟩⟩
            · exact ⟨[], fun h => absurd h hi⟩
          obtain ⟨S, hS⟩ := Classical.axiomOfChoice hb
          obtain ⟨σ, Γ₂, d₂⟩ := o
          obtain ⟨rfl, q⟩ := leave_sound h (ih' ho)
          refine q.imp ?_
          rintro Γ' ⟨S₀, l, hd, t⟩
          exact .group (S := S) a.1 (fun i hi => (a' i hi).1) (capB_sound hct) (fun i hi => (hS i hi).1) (fun i hi => (hS i hi).2) t l hd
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
  | call k g ts es ds ms xs =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i σ b hG
      split at h
      · split at h
        · rename_i a; cases h
          have u := useSig_sound a.1
          refine ⟨.call (σ := σ.erase) (b := b.erase) _ _ (by simp [progOf, hG]) u.1 u.2 (by simpa [AScheme.erase] using a.2.2.1) ?_ (argsB_sound ‹_› a.2.1) a.2.2.2.2, by simp⟩
          rintro i rfl; simpa using a.2.2.2.1
        · simp at h
      · simp at h
    · simp at h
  | con d l tag ρ xs =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · split at h
      · rename_i a; cases h; obtain ⟨a, rfl, b, k⟩ := a
        exact ⟨.con a (argsB_sound ‹_› b) k, by simp⟩
      · simp at h
    · simp at h
  | case o _ _ i p q t f ih ih' =>
    intro n Γ ε τ Γ' dv h
    cases o with
    | true =>
      simp only [check] at h; split at h
      · split at h
        · rename_i ha hu; split at h
          · rename_i hl; split at h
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
                exact .open (head_isData ha) hl.2.2 hl.1 hl.2.1 (useB_sound hu) c a b (e₂ ▸ c') a' b'
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    | false =>
      simp only [check] at h; split at h
      · rename_i hs; split at h
        · rename_i ha; split at h
          · rename_i hl; split at h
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
                rcases matched_sound ha with ⟨_, x, rfl⟩ | ⟨_, x, y, rfl, z⟩
                · exact .look x hl.1 hl.2 hs c a b (e₂ ▸ c') a' b'
                · have r : Arms D (progOf A) Δ Ψ n Γ p q t.erase f.erase _ ε Γ' _ _ := ⟨hl, ⟨S, a, b, c⟩, S', a', b', e₂ ▸ c'⟩
                  exact lookAll hk x y hs r (by simpa only [Arms, z] using r)
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
  | each d _ i p q t f t' f' i₁ i₂ i₃ i₄ =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i hs; split at h
      · rename_i hg; split at h
        · rename_i hl; split at h
          · rename_i p₁ p₂ p₃ p₄ h₁ h₂ h₃ h₄
            split at h
            · rename_i l₁ l₂ l₃ l₄; split at h
              · rename_i ja jb
                obtain ⟨c, e, e', u, u'⟩ := hl
                obtain ⟨x₁, m₁⟩ := leave_sound l₁ (i₁ h₁)
                obtain ⟨x₂, m₂⟩ := leave_sound l₂ (i₂ h₂)
                obtain ⟨x₃, m₃⟩ := leave_sound l₃ (i₃ h₃)
                obtain ⟨x₄, m₄⟩ := leave_sound l₄ (i₄ h₄)
                obtain ⟨y₁, y₂, ma⟩ := join_sound ja m₁ m₂
                obtain ⟨y₃, y₄, mb⟩ := join_sound jb m₃ m₄
                obtain ⟨z₁, z₂, m⟩ := join_sound h ma mb
                have r₁ := x₁.symm.trans (y₁.symm.trans z₁.symm)
                have r₂ := x₂.symm.trans (y₂.symm.trans z₁.symm)
                have r₃ := x₃.symm.trans (y₃.symm.trans z₂.symm)
                have r₄ := x₄.symm.trans (y₄.symm.trans z₂.symm)
                refine m.imp ?_
                rintro Γ' ⟨⟨a, b⟩, a', b'⟩
                simp only at r₁ r₂ r₃ r₄
                rw [r₁] at a; rw [r₂] at b; rw [r₃, ← sameB_sound e] at a'; rw [r₄, ← sameB_sound e'] at b'
                exact lookAll hk hg c hs ⟨u, a, b⟩ ⟨u', a', b'⟩
              · simp at h
            · simp at h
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
  | lett flat _ e b ih ih' =>
    intro n Γ ε τ Γ' dv h
    simp only [check] at h; split at h
    · rename_i h₁; split at h
      · rename_i hf; split at h
        · rename_i o ho
          obtain ⟨σ, Γ₂, d₂⟩ := o
          obtain ⟨rfl, m⟩ := leave_sound h (ih' ho)
          refine m.imp ?_
          rintro Γ' ⟨S, l, hd, t⟩
          match S, l with
          | [s], _ => exact .lett (ih h₁).1 t (hd s (List.mem_singleton.2 rfl)) hf
        · simp at h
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

theorem sigB_sound (hk : ∀ d k, D.can d (.kind k) → d = k ∨ d = D.twin k) {σ : Scheme} {b : ATm} (h : sigB D A σ b) : σ.Ok D (progOf A) b.erase := by
  simp only [sigB, Bool.and_eq_true] at h
  exact ⟨h.1, bodyB_sound h.2 (check_sound hk)⟩

theorem superB_sound {I : AInst} (h : superB D A I) :
    (∀ c ∈ A.supers I.cls, ∃ d, DT D (progOf A) (capsOf I.any I.caps) I.preds d (.one c I.head)) ∧ ∀ k ∈ A.scaps I.cls, has D k (capsOf I.any I.caps) I.head := by
  simp only [superB, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun c m => ?_, h.2⟩
  obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
  have := h.1 (c, i) (List.mem_zipIdx_iff_getElem?.2 m)
  simp only [beq_iff_eq, Option.bind_eq_some_iff] at this
  obtain ⟨d, _, h⟩ := this
  exact ⟨_, dictB_sound h⟩

theorem data_sound {ds} (h : dataB ds) : (dataOf ds).Ok := by
  rw [dataB, Bool.and_eq_true] at h
  obtain ⟨hk, h⟩ := h
  simp only [List.all_eq_true, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  have get : ∀ {d : Nat} {x}, ds[d]? = some x → x ∈ ds := fun e => List.mem_of_getElem? e
  refine ⟨fun d t => ?_, fun d t c hn hc => ?_, fun d hc => ?_, fun d hc => ?_, fun d hc => ?_, fun d k hc => ?_⟩
  case refine_6 =>
    cases e : ds[d]? with
    | none => simp [dataOf, e] at hc
    | some x =>
      have m := List.all_eq_true.1 hk (x, d) (List.mem_zipIdx_iff_getElem?.2 e)
      have := List.all_eq_true.1 m (.kind k) (by simpa [dataOf, e] using hc)
      simpa using this
  all_goals cases e : ds[d]? with
    | none => simp_all [dataOf, Ty.owned]
    | some x =>
      obtain ⟨⟨⟨⟨⟨a, b⟩, f⟩, g⟩, g'⟩, k⟩ := h x (get e)
      simp only [dataOf, e, Option.map_some, Option.getD_some] at *
      first
        | (cases t <;> simpa using ‹_›)
        | (have := (f c (by simpa using hc)).resolve_left (by simp [hn]); cases t <;> simp_all)
        | simp_all

end

/-- The whole of it: a program that the checker accepts doesn't go wrong. -/
def accepts (ds : List Decl) (A : AProg) : Bool :=
  dataB ds && A.globs.all (fun (σ, b) => sigB (dataOf ds) A σ.erase b) && A.tops.all (fun (σ, b) => topB (dataOf ds) A σ b) && A.insts.all (instB (dataOf ds) A)

theorem prog_sound {ds A} (h : accepts ds A) : (progOf A).Ok (dataOf ds) := by
  have hk := (data_sound (by simp only [accepts, Bool.and_eq_true] at h; exact h.1.1.1)).kind
  simp only [accepts, Bool.and_eq_true, List.all_eq_true] at h
  have super : ∀ k I, (progOf A).inst k = some I → ∃ I' : AInst, I'.erase = I ∧ superB (dataOf ds) A I' := fun k I hI => by
    simp only [progOf, Option.map_eq_some_iff] at hI
    obtain ⟨I', a, rfl⟩ := hI
    have := h.2 _ (List.mem_of_getElem? a)
    simp only [instB, Bool.and_eq_true] at this
    exact ⟨I', rfl, this.1⟩
  refine ⟨fun g σ b hG => ?_, fun g σ b hG => ?_, fun k I hI m σ hσ => ?_, fun k I hI => ?_, fun k I hI => ?_⟩
  · simp only [progOf, Option.map_eq_some_iff] at hG
    obtain ⟨⟨σ', b'⟩, a, e⟩ := hG
    cases e
    exact sigB_sound hk (h.1.1.2 _ (List.mem_of_getElem? a))
  · simp only [progOf, Option.map_eq_some_iff] at hG
    obtain ⟨⟨σ', b'⟩, a, e⟩ := hG
    cases e
    have := h.1.2 _ (List.mem_of_getElem? a)
    simp only [topB, Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, sigB_sound hk this.2⟩
  · simp only [progOf, Option.map_eq_some_iff] at hI hσ
    obtain ⟨I', a, rfl⟩ := hI
    obtain ⟨σ', b, rfl⟩ := hσ
    have := h.2 _ (List.mem_of_getElem? a)
    simp only [instB, Bool.and_eq_true, List.all_eq_true, List.mem_range] at this
    have this := this.2
    have b' : A.cls I'.cls m = some σ' := b
    have hm : m < (A.classes[I'.cls]?.map (·.methods.length)).getD 0 := by
      simp only [AProg.cls, Option.bind_eq_some_iff] at b'
      obtain ⟨ms, e, e'⟩ := b'
      simp only [e, Option.map_some, Option.getD_some]
      exact (List.getElem?_eq_some_iff.1 e').1
    have := this m hm
    rw [b'] at this
    split at this
    · rename_i σ₂ b₂ e₁ e₂
      cases e₁
      exact ⟨b₂.erase, by simp [AInst.erase, e₂], sigB_sound hk this⟩
    · simp at this
  · obtain ⟨I', rfl, s⟩ := super k I hI
    exact (superB_sound s).1
  · obtain ⟨I', rfl, s⟩ := super k I hI
    exact (superB_sound s).2

/-- Its type variables that are a data type or its twin. Only a `view` parameter gives it any. -/
def AScheme.kinds (σ : AScheme) : List (Nat × Cap) := σ.caps.filter (·.2.isKind)

/-- With none of those, any of its type variables can be an Int. -/
theorem at_int {D : Data} {Δ : Caps} {σ : AScheme} (h : σ.kinds = []) {a c} (hc : σ.erase.caps a c) : has D c Δ .int := by
  cases c with
  | kind k =>
    have m : (a, Cap.kind k) ∈ σ.caps := by simpa [AScheme.erase, capsOf] using hc
    have : (a, Cap.kind k) ∈ σ.kinds := List.mem_filter.2 ⟨m, rfl⟩
    simp [h] at this
  | _ => rfl

/-- What it comes to for a program whose main, g, takes nothing, and has no type variables. -/
theorem accepted_safe {ds : List Decl} {A : AProg} {g : Nat} {σ : AScheme} {b : ATm} (h : accepts ds A) (hg : A.globs[g]? = some (σ, b))
    (hp : σ.ps = .nil) (hc : σ.preds = []) (hv : σ.kinds = []) (j : Nat) :
    match eval (progOf A) j .start 0 [] .nil .nil b.erase with
    | .timeout => True
    | .fault => False
    | .abort log => .io ∉ σ.ε → log = []
    | .ok s v => s.live = [0] ∧ v.inside (· = 0) ∧ (∀ x, s.heap x = v.ids x) ∧ (.io ∉ σ.ε → s.log = []) := by
  have hP := prog_sound h
  simp only [accepts, Bool.and_eq_true] at h
  have hD := data_sound h.1.1.1
  obtain ⟨_, S, t, hd⟩ := hP.glob g σ.erase b.erase (by simp [progOf, hg])
  have t' := t.sub hD (Δ' := none') (θ := fun _ => .int) (η := fun e => [.var e]) ⟨fun _ _ h => at_int hv h, hD.drop⟩
  have r := run (R := fun _ _ => false) hD hP j (s := .start) (cur := 0) (as := []) (env := .nil) (F := fun _ => 0) t'
    (by simp only [AScheme.erase, hc]; exact .nil) rfl
    (by simp [AScheme.erase, hp, params]; trivial) St.start_ok (by simp [St.start]) (by simp)
    (by simp [St.start, AScheme.erase, hp, params, owns])
  have io : .io ∉ σ.ε → .io ∉ esub (fun e => [.var e]) σ.ε := by
    intro h m; simp only [esub, List.mem_flatMap] at m
    obtain ⟨a, b, c⟩ := m; cases a <;> simp_all
  revert r
  show Post _ _ _ _ _ _ _ _ _ _ _ _ (eval (progOf A) j .start 0 [] .nil .nil b.erase) → _
  cases eval (progOf A) j .start 0 [] .nil .nil b.erase with
  | timeout | fault => exact id
  | abort l => exact fun x h => x (io h)
  | ok s v =>
    rintro ⟨a, b, c, d, e, f, g', _⟩
    refine ⟨c, b.mono (by simp [St.start]) _, fun x => ?_, fun h => g' (io h)⟩
    have : S.map (Slot.sub (fun _ => .int) fun e => [.var e]) = [] := by
      have := e.1; simpa [AScheme.erase, hp, params] using this
    rw [f, this]; simp [owns]

/-! ## `Any` -/

section
variable {D : Data} {A : AProg} {Δ : Caps} {Ψ : List Pred}

/-- In a body, a type variable is ordinary unless its signature says `Any`. -/
theorem plain_dup {σ : AScheme} {a : Nat} (h : σ.any.contains a = false) : has D .dup σ.erase.caps (.var a) := by
  have h' : a ∉ σ.any := by simpa using h
  simp only [has, AScheme.erase, capsOf]; simp [h']

/-- With `Any`, and nothing else said, it has none of Dup, Drop and Copy. So by `use_once` and `not_ignored`,
    it's used exactly once, and by `any_not_held` it can't be put in something ordinary. -/
theorem any_nothing {σ : AScheme} {a : Nat} (h : σ.any.contains a = true) (hc : ∀ c, (a, c) ∉ σ.caps) (c : Cap) :
    has D c σ.erase.caps (.var a) = false := by
  have h' : a ∈ σ.any := by simpa using h
  simp only [has, AScheme.erase, capsOf]; simp [h', hc]

/-- What a signature's `view List a` is of can't be shared, dropped or copied, and doesn't count as having nothing
    ordinary in it. So whichever it is, it can't get out of the function, or be taken for the other. -/
theorem either_nothing {σ : AScheme} {a : Nat} (h : σ.any.contains a = true) (hc : ∀ c, (a, c) ∈ σ.caps → c.isKind) (c : Cap) (hk : c.isKind = false) :
    has D c σ.erase.caps (.var a) = false := by
  have h' : a ∈ σ.any := by simpa using h
  have n : ∀ c, c.isKind = false → (a, c) ∉ σ.caps := fun c k m => by simp [hc c m] at k
  simp only [has, AScheme.erase, capsOf]; simp [h', n c hk, n .dup rfl]

/-- It takes `Drop a` to drop it. -/
theorem any_drop {σ : AScheme} {a : Nat} (h : σ.any.contains a = true) (hd : (a, .dup) ∉ σ.caps) :
    has D .dup σ.erase.caps (.var a) = false ∧ (has D .drop σ.erase.caps (.var a) = true ↔ (a, .drop) ∈ σ.caps) := by
  have h' : a ∈ σ.any := by simpa using h
  simp only [has, AScheme.erase, capsOf]; simp [h', hd]

/-- Nothing with a field that isn't ordinary can be made in an ordinary type. -/
theorem any_not_held {P Δ Ψ n Γ tag xs τ ε Γ' d} (hd : τ.isData d) (hn : has D .dup Δ (D.fieldsAt d tag τ) = false) :
    ¬ HasTy D P Δ Ψ n Γ (.con false tag xs) τ ε Γ' := fun h => by
  obtain ⟨d', a, _, c⟩ := con_ordinary h
  obtain rfl := isData_unique hd a
  simp [hn] at c

/-- Neither is inferred: wherever a signature is used, what a plain type variable is used at has Dup. Something linear
    there is refused, and so is an `Any a` of the caller's. -/
theorem plain_at {σ : AScheme} {ts es ds} (h : useSig D A Δ Ψ σ ts es ds) {a : Nat} (ha : σ.any.contains a = false) :
    has D .dup Δ (tyAt ts a) := (useSig_sound h).1 a .dup (by
  have h' : a ∉ σ.any := by simpa using ha
  simp only [AScheme.erase, capsOf]; simp [h'])

/-- A class that doesn't say `Any` only has instances for what's ordinary, -/
theorem class_plain {c : Nat} {C : AClass} {I : AInst} (h : instB D A I) (hc : I.cls = c) (hC : A.classes[c]? = some C) (hn : C.any = false) :
    has D .dup (capsOf I.any I.caps) I.head := by
  simp only [instB, Bool.and_eq_true] at h
  exact (superB_sound h.1).2 .dup (by simp [hc, AProg.scaps, hC, hn])

/-- so anything that's found to have the class is ordinary. -/
theorem class_plain_at {ds : List Decl} (h : accepts ds A) {c : Nat} {C : AClass} {d τ} (hC : A.classes[c]? = some C) (hn : C.any = false)
    (hΨ : Closed (dataOf ds) (progOf A) Δ Ψ) (hd : DT (dataOf ds) (progOf A) Δ Ψ d (.one c τ)) : has (dataOf ds) .dup Δ τ := by
  have hD := data_sound (by simp only [accepts, Bool.and_eq_true] at h; exact h.1.1.1)
  exact hd.scaps hD (prog_sound h) hΨ .refl (by simp [progOf, AProg.scaps, hC, hn])

/-- What a program gives has nothing linear in anything ordinary. -/
theorem accepted_pure {ds : List Decl} {g : Nat} {σ : AScheme} {b : ATm} (h : accepts ds A) (hg : A.globs[g]? = some (σ, b))
    (hp : σ.ps = .nil) (hc : σ.preds = []) (hv : σ.kinds = []) {j s v} (hr : eval (progOf A) j .start 0 [] .nil .nil b.erase = .ok s v) : v.pure := by
  have hP := prog_sound h
  have hD := data_sound (by simp only [accepts, Bool.and_eq_true] at h; exact h.1.1.1)
  obtain ⟨_, t, _⟩ := (hP.glob g σ.erase b.erase (by simp [progOf, hg])).at hD (Δ := none') (θ := fun _ => .int) (η := fun e => [.var e]) (fun _ _ h => at_int hv h)
  exact run_pure hD hP (F := fun _ => 0) t (by simp only [AScheme.erase, hc]; exact .nil) rfl (by simp [AScheme.erase, hp, Ty.sub, params]; trivial)
    St.start_ok (by simp [St.start]) (by simp)
    (by simp [St.start, AScheme.erase, hp, Ty.sub, params, owns]) hr

end

end Core

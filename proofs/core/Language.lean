/-
  A small core language with Hindley-Milner types, effects on arrows, arenas, linear
  types, views and Drop/Dup/Copy. This file has its types, terms and evaluator, and
  the typing rules. That they're sound is in Soundness.lean.

  Programs are in A-normal form: what's called or given is a variable. So the order that
  things are used in is the order of the lets.
-/
namespace Core

/-! ## Types -/

/-- What a call may do: a set, written as a list. -/
inductive Atom | io | var (e : Nat)
  deriving DecidableEq, Repr
abbrev Eff := List Atom

/-- `nil`, `arg` and `earg` make lists of types: a function's parameters, a data type's
    arguments, a constructor's fields. In one type, they keep this free of nesting. -/
inductive Ty
  | int
  | var (a : Nat)
  | data (d : Nat) (args : Ty)
  /-- A `loc`al function may have views in it, so it can itself only be viewed. -/
  | arr (loc : Bool) (ps : Ty) (ε : Eff) (r : Ty)
  | nil
  | arg (view : Bool) (t rest : Ty)
  | earg (ε : Eff) (rest : Ty)
  deriving DecidableEq, Repr, Inhabited

/-- The compiler's classes. `flat` has no syntax: a type with no ordinary memory in it. -/
inductive Cap | dup | drop | copy | flat
  deriving DecidableEq, Repr

/-- A signature's context: which classes its type variables have. -/
abbrev Caps := Nat → Cap → Bool

/-- The data types. Each has two constructors, and a field's type variables are the
    type's arguments. -/
structure Data where
  lin : Nat → Bool
  can : Nat → Cap → Bool
  fields : Nat → Bool → Ty

def has (D : Data) (c : Cap) (Δ : Caps) : Ty → Bool
  | .int => true
  | .var a => Δ a c
  | .data d args => D.can d c && has D c Δ args
  | .arr loc _ _ _ => (c == .dup || c == .drop) && !loc
  | .nil => true
  | .arg _ t r => has D c Δ t && has D c Δ r
  | .earg _ r => has D c Δ r

def esub (η : Nat → Eff) (ε : Eff) : Eff :=
  ε.flatMap fun | .io => [.io] | .var e => η e

def Ty.sub (θ : Nat → Ty) (η : Nat → Eff) : Ty → Ty
  | .int => .int
  | .var a => θ a
  | .data d args => .data d (args.sub θ η)
  | .arr loc ps ε r => .arr loc (ps.sub θ η) (esub η ε) (r.sub θ η)
  | .nil => .nil
  | .arg v t r => .arg v (t.sub θ η) (r.sub θ η)
  | .earg ε r => .earg (esub η ε) (r.sub θ η)

/-- A list's i-th type, and its i-th effect. -/
def Ty.nth : Ty → Nat → Ty
  | .arg _ t _, 0 => t
  | .arg _ _ r, i + 1 => r.nth i
  | .earg _ r, i => r.nth i
  | _, _ => .int
def Ty.enth : Ty → Nat → Eff
  | .earg ε _, 0 => ε
  | .earg _ r, i + 1 => r.enth i
  | .arg _ _ r, i => r.enth i
  | _, _ => []

def Data.fieldsAt (D : Data) (d : Nat) (tag : Bool) (args : Ty) : Ty :=
  (D.fields d tag).sub args.nth args.enth

/-- No field is a view. -/
def Ty.owned : Ty → Bool
  | .nil => true
  | .arg v _ r => !v && r.owned
  | _ => false

/-- A list of types, and maybe effects. -/
def Ty.isArgs : Ty → Bool
  | .nil => true
  | .arg _ _ r => r.isArgs
  | .earg _ r => r.isArgs
  | _ => false

/-- A list of types only. -/
def Ty.isList : Ty → Bool
  | .nil => true
  | .arg _ _ r => r.isList
  | _ => false

/-- What has to be true of the declarations: what a type is said to have, its fields
    have, if its arguments do. -/
structure Data.Ok (D : Data) : Prop where
  owned : ∀ d t, (D.fields d t).owned
  fields : ∀ d t c, D.can d c → has D c (fun _ _ => true) (D.fields d t)
  /-- Something linear can't be shared, -/
  dup : ∀ d, D.can d .dup → D.lin d = false
  /-- and something ordinary is in an arena. -/
  flat : ∀ d, D.can d .flat → D.lin d = true

/-! ## Terms -/

/-- Variables are numbered from the innermost. Terms have no types in them. -/
inductive Tm
  | var (i : Nat)
  | lit (z : Int)
  | add (i j : Nat)
  /-- The one primitive with an effect. -/
  | say (i : Nat)
  | glob (g : Nat)
  /-- `mask` is which variables it captures. In its body are its parameters, then
      itself, then what was in scope. -/
  | lam (mask : List Bool) (body : Tm)
  /-- `let f = \... in b`, where f may capture views. -/
  | locl (mask : List Bool) (body b : Tm)
  /-- f x y, or f @k x y. -/
  | app (k : Option Nat) (f : Nat) (xs : List Nat)
  | con (lin tag : Bool) (xs : List Nat)
  /-- With `own`, it uses up what's matched, and frees its cell if it's linear. -/
  | case (own : Bool) (i : Nat) (t f : Tm)
  | ifz (i : Nat) (t f : Tm)
  | lett (e b : Tm)
  /-- @tmp, and the rest of its block. -/
  | arena (b : Tm)
  /-- In b, i is only viewed. It does nothing when it's run. -/
  | lend (i : Nat) (b : Tm)
  | drop (i : Nat)
  | copy (i : Nat)
  | error
  deriving Repr

/-! ## Running -/

inductive Place | rgn (α : Nat) | lin (l : Nat)
  deriving DecidableEq, Repr

/-- Ordinary memory is never changed, and has no cycles, so a value can be seen as a
    tree, with each object saying where it is. What's shared is there more than once.
    `nil` and `cons` make lists of values. -/
inductive Val
  | int (z : Int)
  | con (p : Place) (tag : Bool) (fs : Val)
  | clo (α : Nat) (as : List Nat) (env : Val) (body : Tm)
  | fn (g : Nat)
  | nil
  | cons (v rest : Val)
  deriving Repr

structure St where
  /-- The arenas that haven't been freed, innermost first. Numbers aren't used again. -/
  live : List Nat
  next : Nat
  /-- 1 for each linear cell that's in use. -/
  heap : Nat → Nat
  fresh : Nat
  /-- What's been said. -/
  log : List Int

inductive Res
  | timeout | fault | abort (log : List Int) | ok (s : St) (v : Val)

structure Global where
  caps : Caps
  ps : Ty
  ε : Eff
  r : Ty
  body : Tm

abbrev Prog := Nat → Option Global

def Val.get : Val → Nat → Option Val
  | .cons v _, 0 => some v
  | .cons _ r, i + 1 => r.get i
  | _, _ => none

def Val.app : Val → Val → Val
  | .cons v r, w => .cons v (r.app w)
  | _, w => w

def Val.mask : Val → List Bool → Val
  | .cons v r, b :: m => .cons (if b then v else .int 0) (r.mask m)
  | _, _ => .nil

def pick (env : Val) : List Nat → Option Val
  | [] => some .nil
  | i :: xs => match env.get i, pick env xs with
    | some v, some vs => some (.cons v vs)
    | _, _ => none

/-- The allocator that a call is in. -/
def callIn (cur : Nat) (as : List Nat) : Option Nat → Option Nat
  | none => some cur
  | some k => as[k]?

def St.new (s : St) : St := { s with heap := fun x => if x = s.fresh then 1 else s.heap x, fresh := s.fresh + 1 }
def St.free (s : St) (l : Nat) : St := { s with heap := fun x => if x = l then 0 else s.heap x }

/-- Frees every linear cell in a value. Each has to be in use. -/
def dropVal : Val → St → Option St
  | .con p _ fs, s => match p with
    | .rgn α => if α ∈ s.live then dropVal fs s else none
    | .lin l => if s.heap l = 0 then none else dropVal fs (s.free l)
  | .cons v r, s => match dropVal v s with
    | some s => dropVal r s
    | none => none
  | _, s => some s

def usable (cur : Nat) (s : St) : Place → Bool
  | .rgn α => α ∈ s.live && cur ∈ s.live
  | .lin l => s.heap l != 0

/-- A copy, with its ordinary memory in the arena `cur`, and linear cells of its own.
    A function can't be copied. -/
def copyVal (cur : Nat) : Val → St → Option (St × Val)
  | .int z, s => some (s, .int z)
  | .con p tag fs, s =>
    if usable cur s p then
      match copyVal cur fs s with
      | some (s, fs') => match p with
        | .rgn _ => some (s, .con (.rgn cur) tag fs')
        | .lin _ => some (s.new, .con (.lin s.fresh) tag fs')
      | none => none
    else none
  | .nil, s => some (s, .nil)
  | .cons v r, s => match copyVal cur v s with
    | some (s, v') => match copyVal cur r s with
      | some (s, r') => some (s, .cons v' r')
      | none => none
    | none => none
  | _, _ => none

/-- `cur` is the function's own allocator, and `as` the ones that it can name. Using
    freed memory is a fault, and so is anything that makes no sense. -/
def eval (P : Prog) : Nat → St → Nat → List Nat → Val → Tm → Res
  | 0, _, _, _, _, _ => .timeout
  | j + 1, s, cur, as, env, e => match e with
    | .var i => match env.get i with
      | some v => .ok s v
      | none => .fault
    | .lit z => .ok s (.int z)
    | .add i k => match env.get i, env.get k with
      | some (.int x), some (.int y) => .ok s (.int (x + y))
      | _, _ => .fault
    | .say i => match env.get i with
      | some (.int x) => .ok { s with log := x :: s.log } (.int 0)
      | _ => .fault
    | .glob g => .ok s (.fn g)
    | .lam m body => if cur ∈ s.live then .ok s (.clo cur as (env.mask m) body) else .fault
    | .locl m body b =>
      if cur ∈ s.live then eval P j s cur as (.cons (.clo cur as (env.mask m) body) env) b else .fault
    | .app k f xs =>
      match env.get f, pick env xs, callIn cur as k with
      | some vf, some vs, some cur' => match vf with
        | .clo α as' env' body =>
          if α ∈ s.live then eval P j s cur' as' (vs.app (.cons vf env')) body else .fault
        | .fn g => match P g with
          | some G => eval P j s cur' [] vs G.body
          | none => .fault
        | _ => .fault
      | _, _, _ => .fault
    | .con lin tag xs => match pick env xs with
      | some vs =>
        if lin then .ok s.new (.con (.lin s.fresh) tag vs)
        else if cur ∈ s.live then .ok s (.con (.rgn cur) tag vs) else .fault
      | none => .fault
    | .case own i t f => match env.get i with
      | some (.con (.rgn α) tag fs) =>
        if α ∈ s.live then eval P j s cur as (fs.app env) (if tag then t else f) else .fault
      | some (.con (.lin l) tag fs) =>
        if s.heap l = 0 then .fault
        else eval P j (if own then s.free l else s) cur as (fs.app env) (if tag then t else f)
      | _ => .fault
    | .ifz i t f => match env.get i with
      | some (.int x) => eval P j s cur as env (if x = 0 then t else f)
      | _ => .fault
    | .lett e b => match eval P j s cur as env e with
      | .ok s v => eval P j s cur as (.cons v env) b
      | r => r
    | .arena b =>
      match eval P j { s with live := s.next :: s.live, next := s.next + 1 } cur (as ++ [s.next]) env b with
      | .ok s' v => .ok { s' with live := s'.live.erase s.next } v
      | r => r
    | .lend _ b => eval P j s cur as env b
    | .drop i => match env.get i with
      | some v => match dropVal v s with
        | some s => .ok s (.int 0)
        | none => .fault
      | none => .fault
    | .copy i => match env.get i with
      | some v => match copyVal cur v s with
        | some (s, v) => .ok s v
        | none => .fault
      | none => .fault
    | .error => .abort s.log

/-! ## Typing -/

/-- What's known of a variable: that it's owned, that it can only be viewed, or that
    it's been used up. -/
inductive Slot | own (t : Ty) | view (t : Ty) | gone
  deriving DecidableEq, Repr

def params : Ty → List Slot
  | .arg v t r => (if v then .view t else .own t) :: params r
  | _ => []

/-- As `params`, if all that's done with the whole is to view it. -/
def views : Ty → List Slot
  | .arg _ t r => .view t :: views r
  | _ => []

/-- A function that does less can be used for one that may do more, and one that has no
    views for one that may. -/
inductive Sub : Ty → Ty → Prop
  | refl : Sub t t
  | arr : (loc = true → loc' = true) → (∀ a ∈ ε, a ∈ ε') → Sub (.arr loc ps ε r) (.arr loc' ps ε' r)

section
variable (D : Data) (Δ : Caps)

/-- Something ordinary can be used, and is still there. Otherwise it's used up. What's
    after is what's left. -/
inductive Use : List Slot → Nat → Ty → List Slot → Prop
  | dup : Γ[i]? = some (.own σ) ∨ Γ[i]? = some (.view σ) → Sub σ τ → has D .dup Δ τ → Use Γ i τ Γ
  | move : Γ[i]? = some (.own σ) → Sub σ τ → Use Γ i τ (Γ.set i .gone)

inductive See : List Slot → Nat → Ty → Prop
  | mk : Γ[i]? = some (.own σ) ∨ Γ[i]? = some (.view σ) → Sub σ τ → See Γ i τ

/-- What a call is given. What it views has to be there still once it's used up the
    rest, so `f (view x) x` is refused. -/
inductive Args (Γ' : List Slot) : List Slot → List Nat → Ty → Prop
  | nil : Args Γ' Γ' [] .nil
  | own : Use D Δ Γ i τ Γ₁ → Args Γ' Γ₁ xs ps → Args Γ' Γ (i :: xs) (.arg false τ ps)
  | view : See Γ' i τ → Args Γ' Γ xs ps → Args Γ' Γ (i :: xs) (.arg true τ ps)

/-- What a function captures has to be ordinary, or for a local one, a view. -/
inductive Captures (loc : Bool) : List Slot → List Bool → Ty → Prop
  | nil : Captures loc [] [] .nil
  | skip : Captures loc Γ m ct → Captures loc (s :: Γ) (false :: m) (.arg false .int ct)
  | dup : s = .own σ ∨ s = .view σ → has D .dup Δ σ → Captures loc Γ m ct →
      Captures loc (s :: Γ) (true :: m) (.arg false σ ct)
  | view : loc = true → Captures loc Γ m ct → Captures loc (.view σ :: Γ) (true :: m) (.arg true σ ct)

/-- What has to be true of a variable when it goes out of scope: nothing linear is left. -/
def Slot.done : Slot → Bool
  | .own t => has D .dup Δ t
  | _ => true

end

/-- Every way through ends in a copy. -/
def endsCopy : Tm → Bool
  | .copy _ => true
  | .lett _ b => endsCopy b
  | .locl _ _ b => endsCopy b
  | .lend _ b => endsCopy b
  | .case _ _ t f => endsCopy t && endsCopy f
  | .ifz _ t f => endsCopy t && endsCopy f
  | .error => true
  | _ => false

/-- `HasTy D P Δ n Γ e τ ε Γ'`: with n arenas that can be named, e is a τ, does no more
    than ε, and leaves Γ' of Γ. -/
inductive HasTy (D : Data) (P : Prog) (Δ : Caps) : Nat → List Slot → Tm → Ty → Eff → List Slot → Prop
  | var : Use D Δ Γ i τ Γ' → HasTy D P Δ n Γ (.var i) τ ε Γ'
  | lit : HasTy D P Δ n Γ (.lit z) .int ε Γ
  | add : See Γ i .int → See Γ j .int → HasTy D P Δ n Γ (.add i j) .int ε Γ
  | say : See Γ i .int → .io ∈ ε → HasTy D P Δ n Γ (.say i) .int ε Γ
  /-- Every use of a top level can be at other types. They have to have the classes
      that its signature asks for. -/
  | glob (θ : Nat → Ty) (η : Nat → Eff) : P g = some G → (∀ a c, G.caps a c → has D c Δ (θ a)) →
      HasTy D P Δ n Γ (.glob g) (.arr false (G.ps.sub θ η) (esub η G.ε) (G.r.sub θ η)) ε Γ
  | lam : ps.isList → Captures D Δ false Γ m ct →
      HasTy D P Δ n (params ps ++ .own (.arr false ps ε' r) :: params ct) body r ε' S → (∀ s ∈ S, s.done D Δ) →
      HasTy D P Δ n Γ (.lam m body) (.arr false ps ε' r) ε Γ
  | locl : ps.isList → Captures D Δ true Γ m ct →
      HasTy D P Δ n (params ps ++ .view (.arr true ps ε' r) :: params ct) body r ε' S → (∀ s ∈ S, s.done D Δ) →
      HasTy D P Δ n (.view (.arr true ps ε' r) :: Γ) b τ ε (s :: Γ') → s.done D Δ →
      HasTy D P Δ n Γ (.locl m body b) τ ε Γ'
  | app : See Γ' f (.arr loc ps ε' r) → (∀ a ∈ ε', a ∈ ε) → (∀ i, k = some i → i < n) → Args D Δ Γ' Γ xs ps →
      HasTy D P Δ n Γ (.app k f xs) r ε Γ'
  | con : args.isArgs → Args D Δ Γ' Γ xs (D.fieldsAt d tag args) → HasTy D P Δ n Γ (.con (D.lin d) tag xs) (.data d args) ε Γ'
  | open : args.isArgs → Use D Δ Γ i (.data d args) Γ₁ →
      HasTy D P Δ n (params (D.fieldsAt d true args) ++ Γ₁) t τ ε (S₁ ++ Γ') →
      S₁.length = (params (D.fieldsAt d true args)).length → (∀ s ∈ S₁, s.done D Δ) →
      HasTy D P Δ n (params (D.fieldsAt d false args) ++ Γ₁) f τ ε (S₂ ++ Γ') →
      S₂.length = (params (D.fieldsAt d false args)).length → (∀ s ∈ S₂, s.done D Δ) →
      HasTy D P Δ n Γ (.case true i t f) τ ε Γ'
  /-- What's matched in a view is viewed. -/
  | look : args.isArgs → Γ[i]? = some (.view (.data d args)) →
      HasTy D P Δ n (views (D.fieldsAt d true args) ++ Γ) t τ ε (S₁ ++ Γ') →
      S₁.length = (views (D.fieldsAt d true args)).length → (∀ s ∈ S₁, s.done D Δ) →
      HasTy D P Δ n (views (D.fieldsAt d false args) ++ Γ) f τ ε (S₂ ++ Γ') →
      S₂.length = (views (D.fieldsAt d false args)).length → (∀ s ∈ S₂, s.done D Δ) →
      HasTy D P Δ n Γ (.case false i t f) τ ε Γ'
  | ifz : See Γ i .int → HasTy D P Δ n Γ t τ ε Γ' → HasTy D P Δ n Γ f τ ε Γ' → HasTy D P Δ n Γ (.ifz i t f) τ ε Γ'
  | lett : HasTy D P Δ n Γ e σ ε Γ₁ → HasTy D P Δ n (.own σ :: Γ₁) b τ ε (s :: Γ') → s.done D Δ →
      HasTy D P Δ n Γ (.lett e b) τ ε Γ'
  /-- A block gives something with no ordinary memory in it, or ends in a copy. -/
  | arena : HasTy D P Δ (n + 1) Γ b τ ε Γ' → has D .flat Δ τ ∨ endsCopy b → HasTy D P Δ n Γ (.arena b) τ ε Γ'
  | lend : Γ[i]? = some (.own σ) → HasTy D P Δ n (Γ.set i (.view σ)) b τ ε (Γ'.set i (.view σ)) →
      Γ'[i]? = some (.own σ) → HasTy D P Δ n Γ (.lend i b) τ ε Γ'
  | drop : Γ[i]? = some (.own σ) → has D .drop Δ σ → HasTy D P Δ n Γ (.drop i) .int ε (Γ.set i .gone)
  | copy : See Γ i τ → has D .copy Δ τ → HasTy D P Δ n Γ (.copy i) τ ε Γ
  /-- Nothing comes after an error, so whatever is left will do. -/
  | error : HasTy D P Δ n Γ .error τ ε Γ'

/-- Each top level is checked once, whatever types it's used at. -/
def Prog.Ok (D : Data) (P : Prog) : Prop := ∀ g G, P g = some G → G.ps.isList ∧
  ∃ S, HasTy D P G.caps 0 (params G.ps) G.body G.r G.ε S ∧ ∀ s ∈ S, s.done D G.caps

end Core

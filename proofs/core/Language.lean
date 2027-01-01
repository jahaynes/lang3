/-
  A small core language with Hindley-Milner types, effects on arrows, arenas, linear
  types, views, Drop/Dup/Copy, and classes, of types and of type constructors. This file has its types, terms and evaluator, and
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

/-- A data type is `con`, applied to its arguments, so a variable can stand for one that
    has some still to come: the f of `f a`. `nil` and `arg` make lists of types: a
    function's parameters, or a constructor's fields. In one type, they keep this free of
    nesting. -/
inductive Ty
  | int
  | var (a : Nat)
  | con (d : Nat)
  | app (f t : Ty)
  /-- An argument that's an effect. -/
  | eapp (f : Ty) (ε : Eff)
  /-- A `loc`al function may have views in it, so it can itself only be viewed. -/
  | arr (loc : Bool) (ps : Ty) (ε : Eff) (r : Ty)
  | nil
  | arg (view : Bool) (t rest : Ty)
  deriving DecidableEq, Repr, Inhabited

/-- The compiler's classes. `flat` has no syntax: a type with no ordinary memory in it. -/
inductive Cap | dup | drop | copy | flat
  /-- Not a class, but asked for in the same way: that it's the data type `k`, or its linear twin,
      and nothing says which. It's what `view List a` in a signature asks of its list. -/
  | kind (k : Nat)
  deriving DecidableEq, Repr

def Cap.isKind : Cap → Bool
  | .kind _ => true
  | _ => false
@[simp] theorem dup_isKind : Cap.dup.isKind = false := rfl
@[simp] theorem drop_isKind : Cap.drop.isKind = false := rfl
@[simp] theorem copy_isKind : Cap.copy.isKind = false := rfl
@[simp] theorem flat_isKind : Cap.flat.isKind = false := rfl
@[simp] theorem kind_isKind {k} : (Cap.kind k).isKind = true := rfl

/-- A signature's context: which classes its type variables have. -/
abbrev Caps := Nat → Cap → Bool

/-- The data types. Each has two constructors, and a field's type variables are the
    type's arguments, the last of them first. -/
structure Data where
  lin : Nat → Bool
  can : Nat → Cap → Bool
  fields : Nat → Bool → Ty
  /-- The linear one that an ordinary one has. -/
  twin : Nat → Nat := id

/-- Whether a type has a class. Dup extends Drop, so a variable with Dup has both. -/
def has (D : Data) (c : Cap) (Δ : Caps) : Ty → Bool
  | .int => !c.isKind
  | .var a => Δ a c || (c == .drop && Δ a .dup)
  | .con d => D.can d c
  | .app f t => !c.isKind && (has D c Δ f && has D c Δ t)
  | .eapp f _ => !c.isKind && has D c Δ f
  | .arr loc _ _ _ => (c == .dup || c == .drop) && !loc
  | .nil => !c.isKind
  | .arg _ t r => !c.isKind && (has D c Δ t && has D c Δ r)

def esub (η : Nat → Eff) (ε : Eff) : Eff :=
  ε.flatMap fun | .io => [.io] | .var e => η e

def Ty.sub (θ : Nat → Ty) (η : Nat → Eff) : Ty → Ty
  | .int => .int
  | .var a => θ a
  | .con d => .con d
  | .app f t => .app (f.sub θ η) (t.sub θ η)
  | .eapp f ε => .eapp (f.sub θ η) (esub η ε)
  | .arr loc ps ε r => .arr loc (ps.sub θ η) (esub η ε) (r.sub θ η)
  | .nil => .nil
  | .arg v t r => .arg v (t.sub θ η) (r.sub θ η)

/-- A data type's arguments, and effects, counted from the last. -/
def Ty.nth : Ty → Nat → Ty
  | .app _ t, 0 => t
  | .app f _, i + 1 => f.nth i
  | .eapp f _, i => f.nth i
  | _, _ => .int
def Ty.enth : Ty → Nat → Eff
  | .eapp _ ε, 0 => ε
  | .eapp f _, i + 1 => f.enth i
  | .app f _, i => f.enth i
  | _, _ => []

/-- That it's this data type, of something. -/
def Ty.isData (d : Nat) : Ty → Bool
  | .con d' => d == d'
  | .app f _ => f.isData d
  | .eapp f _ => f.isData d
  | _ => false

/-- The fields at a type. A field's type variables are the type's arguments. -/
def Data.fieldsAt (D : Data) (d : Nat) (tag : Bool) (τ : Ty) : Ty :=
  (D.fields d tag).sub τ.nth τ.enth

/-- What a type is of, without its arguments. -/
def Ty.hd : Ty → Ty
  | .app f _ => f.hd
  | .eapp f _ => f.hd
  | t => t

/-- As `sub`, with `h` for the data type `k`. -/
def Ty.put (k : Nat) (t h : Ty) (θ : Nat → Ty) (η : Nat → Eff) : Ty :=
  match t with
  | .int => .int
  | .var a => θ a
  | .con d => if d = k then h else .con d
  | .app f t => .app (f.put k h θ η) (t.put k h θ η)
  | .eapp f ε => .eapp (f.put k h θ η) (esub η ε)
  | .arr loc ps ε r => .arr loc (ps.put k h θ η) (esub η ε) (r.put k h θ η)
  | .nil => .nil
  | .arg v t r => .arg v (t.put k h θ η) (r.put k h θ η)

/-- The fields of `d`, for something that's of `d`'s kind, where nothing says whether it's `d`. Where `d` has
    itself inside it, this has what that is. -/
def Data.fieldsAs (D : Data) (d : Nat) (tag : Bool) (τ : Ty) : Ty :=
  (D.fields d tag).put d τ.hd τ.nth τ.enth

/-- No field is a view. -/
def Ty.owned : Ty → Bool
  | .nil => true
  | .arg v _ r => !v && r.owned
  | _ => false

/-- A list of types. -/
def Ty.isList : Ty → Bool
  | .nil => true
  | .arg _ _ r => r.isList
  | _ => false

/-- What has to be true of the declarations: what a type is said to have, its fields
    have, if its arguments do. -/
structure Data.Ok (D : Data) : Prop where
  owned : ∀ d t, (D.fields d t).owned
  fields : ∀ d t c, c.isKind = false → D.can d c → has D c (fun _ _ => true) (D.fields d t)
  /-- Something linear can't be shared, -/
  dup : ∀ d, D.can d .dup → D.lin d = false
  /-- what can be shared can be dropped, -/
  drop : ∀ d, D.can d .dup → D.can d .drop
  /-- and something ordinary is in an arena. -/
  flat : ∀ d, D.can d .flat → D.lin d = true
  /-- What's of a kind is one of the two. -/
  kind : ∀ d k, D.can d (.kind k) → d = k ∨ d = D.twin k

/-! ## Classes -/

/-- That a type, or a type constructor, has an instance of a class. -/
abbrev Pred := Nat × Ty
def psub (θ : Nat → Ty) (η : Nat → Eff) (p : Pred) : Pred := (p.1, p.2.sub θ η)

/-- Which instance a class's method comes from: one that the function was given, or a
    declared one, with those that it needs in turn. It's all known when a program is
    compiled, so specialising each function to its dictionaries leaves none of this.
    `nil` and `cons` make lists of them. -/
inductive Dict
  | param (i : Nat) | inst (k : Nat) (ds : Dict) | nil | cons (d rest : Dict)
  deriving DecidableEq, Repr, Inhabited

def Dict.get : Dict → Nat → Dict
  | .cons d _, 0 => d
  | .cons _ r, i + 1 => r.get i
  | _, _ => .nil
/-- With what the function was given. -/
def Dict.sub : Dict → Dict → Dict
  | .param i, δ => δ.get i
  | .inst k ds, δ => .inst k (ds.sub δ)
  | .nil, _ => .nil
  | .cons d r, δ => .cons (d.sub δ) (r.sub δ)
def Dict.append : Dict → Dict → Dict
  | .cons d r, e => .cons d (r.append e)
  | _, e => e

/-- A signature. -/
structure Scheme where
  caps : Caps
  preds : List Pred
  ps : Ty
  ε : Eff
  r : Ty

/-! ## Terms -/

/-- Variables are numbered from the innermost. Terms have no types in them. -/
inductive Tm
  | var (i : Nat)
  | lit (z : Int)
  | arith (minus : Bool) (i j : Nat)
  /-- The one primitive with an effect. -/
  | say (i : Nat)
  | glob (g : Nat) (ds : Dict)
  /-- A top-level value, which is made the first time that it's used, and kept. -/
  | top (g : Nat) (ds : Dict)
  /-- A class's method, from this instance. `ds` is for what the method's own type asks for. -/
  | meth (d : Dict) (m : Nat) (ds : Dict)
  /-- `k` is how many of the arenas in scope it can name, the outermost first, and `mask` is
      which variables it captures. In its body are its parameters, then itself, then what
      was in scope. -/
  | lam (k : Nat) (mask : List Bool) (body : Tm)
  /-- `let f = \... in b`, where f may capture views. -/
  | locl (k : Nat) (mask : List Bool) (body b : Tm)
  /-- A group of `m` functions that can all use each other, and then the rest of the block. They share
      what they capture. In the body of each are its parameters, then all of the group, then what was in
      scope. With `loc` they may capture views. -/
  | group (loc : Bool) (k : Nat) (mask : List Bool) (m : Nat) (fs : Nat → Tm) (b : Tm)
  /-- f x y, or f @k x y. -/
  | app (k : Option Nat) (f : Nat) (xs : List Nat)
  /-- The same, of a top level by its name. `ms` has which of its parameters it may keep: that
      may be in what it gives. That's any that `ms` doesn't get to. -/
  | call (k : Option Nat) (g : Nat) (ds : Dict) (ms : List Bool) (xs : List Nat)
  | con (lin tag : Bool) (xs : List Nat)
  /-- `open x of`, if it's `own`: it uses x up, and frees its cell if it's linear. Otherwise
      `view x of`, which only looks. `n` and `m` have one for each field, each way: that it's
      `flat`, as for a let. -/
  | case (own : Bool) (i : Nat) (n m : List Bool) (t f : Tm)
  | ifz (i : Nat) (t f : Tm)
  /-- With `flat`, what's bound has no ordinary memory in it, like an Int. -/
  | lett (flat : Bool) (e b : Tm)
  /-- @tmp, and the rest of its block. -/
  | arena (b : Tm)
  /-- In b, i is only viewed. It does nothing when it's run. -/
  | lend (i : Nat) (b : Tm)
  | drop (i : Nat)
  | copy (i : Nat)
  | error

instance : Repr Tm := ⟨fun _ _ => "code"⟩
instance : Repr (Nat → Tm) := ⟨fun _ _ => "code"⟩

/-! ## Running -/

inductive Place | rgn (α : Nat) | lin (l : Nat)
  deriving DecidableEq, Repr

/-- A top level, or an instance's method. -/
inductive Code | glob (g : Nat) | meth (k m : Nat)
  deriving DecidableEq, Repr

/-- Ordinary memory is never changed, and has no cycles, so a value can be seen as a
    tree, with each object saying where it is. What's shared is there more than once.
    A function doesn't have itself in it, or the others that it was made with, though in memory they'd refer
    to each other: it has the code of all of them, and is number `i`. A call gives it them all. They're made
    together, in one arena, so if one of them is there then they all are.
    `nil` and `cons` make lists of values. -/
inductive Val
  | int (z : Int)
  | con (p : Place) (tag : Bool) (fs : Val)
  | clo (α : Nat) (as : List Nat) (δ : Dict) (env : Val) (m : Nat) (fs : Nat → Tm) (i : Nat)
  | fn (c : Code) (δ : Dict)
  | nil
  | cons (v rest : Val)
  deriving Repr

/-- A top-level value, for the dictionaries that it's used with: one that nothing has used yet,
    one that's being made, or what it is. -/
inductive Memo | unmade | busy | done (v : Val)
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
  /-- The top-level values. -/
  tops : Nat → Dict → Memo

inductive Res
  | timeout | fault | abort (log : List Int) | ok (s : St) (v : Val)

/-- An instance of the class `cls` for `head`, for all of its type variables that have
    what it asks for. -/
structure Instance where
  cls : Nat
  caps : Caps
  preds : List Pred
  head : Ty
  body : Nat → Option Tm

structure Prog where
  glob : Nat → Option (Scheme × Tm)
  /-- The top levels that are values, and not functions. -/
  top : Nat → Option (Scheme × Tm)
  /-- A class's methods. In their types, type variable 0 is the class's own. -/
  cls : Nat → Nat → Option Scheme
  /-- The classes that a class extends, and which of Drop, Dup and Copy. -/
  supers : Nat → List Nat
  scaps : Nat → List Cap
  inst : Nat → Option Instance

def Prog.code (P : Prog) : Code → Option Tm
  | .glob g => (P.glob g).map (·.2)
  | .meth k m => (P.inst k).bind (·.body m)

/-! An instance's variables and a method's are kept apart by making them even and odd. -/

def evens : Nat → Ty := fun a => .var (2 * a)
def eevens : Nat → Eff := fun e => [.var (2 * e)]
def Instance.self (I : Instance) : Nat → Ty := fun a => if a = 0 then I.head.sub evens eevens else .var (2 * a + 1)
def eodds : Nat → Eff := fun e => [.var (2 * e + 1)]

/-- What an instance's method has to be: the class's type for it, at the instance's. -/
def Instance.method (I : Instance) (σ : Scheme) : Scheme where
  caps a c := if a % 2 = 0 then I.caps (a / 2) c else σ.caps (a / 2) c
  preds := I.preds.map (psub evens eevens) ++ σ.preds.map (psub I.self eodds)
  ps := σ.ps.sub I.self eodds
  ε := esub eodds σ.ε
  r := σ.r.sub I.self eodds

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

/-- `m` of a group's functions, from the one that's number `i`. -/
def selves (α : Nat) (as : List Nat) (δ : Dict) (env : Val) (n : Nat) (fs : Nat → Tm) : Nat → Nat → Val
  | _, 0 => .nil
  | i, m + 1 => .cons (.clo α as δ env n fs i) (selves α as δ env n fs (i + 1) m)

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
def St.mark (s : St) (g : Nat) (δ : Dict) (m : Memo) : St := { s with tops := fun g' δ' => if g' = g ∧ δ' = δ then m else s.tops g' δ' }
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

/-- Which cells of what a function is given are made again when it's called, in the call's own
    arena: for its body, and the way to each one. The optimiser does that when it gives a loop
    the fields of what it took: see Moved.lean. -/
abbrev Moves := Tm → List Nat → Bool

/-- With each ordinary cell that `m` says made again in `cur`. -/
def Val.again (cur : Nat) : (List Nat → Bool) → Val → Val
  | m, .con (.rgn α) tag fs => .con (.rgn (if m [] then cur else α)) tag (fs.again cur fun w => m (0 :: w))
  | m, .con (.lin l) tag fs => .con (.lin l) tag (fs.again cur fun w => m (0 :: w))
  | m, .cons v r => .cons (v.again cur fun w => m (0 :: w)) (r.again cur fun w => m (1 :: w))
  | _, v => v

/-- `cur` is the function's own allocator, `as` the ones that it can name, and `δ` the
    dictionaries it was given. Using
    freed memory is a fault, and so is anything that makes no sense. -/
def evalWith (R : Moves) (P : Prog) : Nat → St → Nat → List Nat → Dict → Val → Tm → Res
  | 0, _, _, _, _, _, _ => .timeout
  | j + 1, s, cur, as, δ, env, e => match e with
    | .var i => match env.get i with
      | some v => .ok s v
      | none => .fault
    | .lit z => .ok s (.int z)
    | .arith minus i k => match env.get i, env.get k with
      | some (.int x), some (.int y) => .ok s (.int (if minus then x - y else x + y))
      | _, _ => .fault
    | .say i => match env.get i with
      | some (.int x) => .ok { s with log := x :: s.log } (.int 0)
      | _ => .fault
    | .glob g ds => .ok s (.fn (.glob g) (ds.sub δ))
    /- It's made in arena 0, which is never freed, whatever arena its first use is in. If making it
       takes its own value, that's an error. -/
    | .top g ds => match s.tops g (ds.sub δ) with
      | .done v => .ok s v
      | .busy => .abort s.log
      | .unmade => match P.top g with
        | some (_, b) => match evalWith R P j (s.mark g (ds.sub δ) .busy) 0 [] (ds.sub δ) .nil b with
          | .ok s' v => .ok (s'.mark g (ds.sub δ) (.done v)) v
          | r => r
        | none => .fault
    | .meth d m ds => match d.sub δ with
      | .inst k ds' => .ok s (.fn (.meth k m) (ds'.append (ds.sub δ)))
      | _ => .fault
    | .lam k m body => if cur ∈ s.live then .ok s (.clo cur (as.take k) δ (env.mask m) 1 (fun _ => body) 0) else .fault
    | .locl k m body b =>
      if cur ∈ s.live then evalWith R P j s cur as δ (.cons (.clo cur (as.take k) δ (env.mask m) 1 (fun _ => body) 0) env) b else .fault
    | .group _ k mask m fs b =>
      if cur ∈ s.live then evalWith R P j s cur as δ ((selves cur (as.take k) δ (env.mask mask) m fs 0 m).app env) b else .fault
    | .app k f xs =>
      match env.get f, pick env xs, callIn cur as k with
      | some vf, some vs, some cur' => match vf with
        | .clo α as' δ' env' m fs i =>
          if α ∈ s.live then evalWith R P j s cur' as' δ' ((vs.again cur' (R (fs i))).app ((selves α as' δ' env' m fs 0 m).app env')) (fs i) else .fault
        | .fn c δ' => match P.code c with
          | some b => evalWith R P j s cur' [] δ' (vs.again cur' (R b)) b
          | none => .fault
        | _ => .fault
      | _, _, _ => .fault
    | .call k g ds _ xs => match pick env xs, callIn cur as k, P.code (.glob g) with
      | some vs, some cur', some b => evalWith R P j s cur' [] (ds.sub δ) (vs.again cur' (R b)) b
      | _, _, _ => .fault
    | .con lin tag xs => match pick env xs with
      | some vs =>
        if lin then .ok s.new (.con (.lin s.fresh) tag vs)
        else if cur ∈ s.live then .ok s (.con (.rgn cur) tag vs) else .fault
      | none => .fault
    | .case own i _ _ t f => match env.get i with
      | some (.con (.rgn α) tag fs) =>
        if α ∈ s.live then evalWith R P j s cur as δ (fs.app env) (if tag then t else f) else .fault
      | some (.con (.lin l) tag fs) =>
        if s.heap l = 0 then .fault
        else evalWith R P j (if own then s.free l else s) cur as δ (fs.app env) (if tag then t else f)
      | _ => .fault
    | .ifz i t f => match env.get i with
      | some (.int x) => evalWith R P j s cur as δ env (if x = 0 then t else f)
      | _ => .fault
    | .lett _ e b => match evalWith R P j s cur as δ env e with
      | .ok s v => evalWith R P j s cur as δ (.cons v env) b
      | r => r
    | .arena b =>
      match evalWith R P j { s with live := s.next :: s.live, next := s.next + 1 } cur (as ++ [s.next]) δ env b with
      | .ok s' v => .ok { s' with live := s'.live.erase s.next } v
      | r => r
    | .lend _ b => evalWith R P j s cur as δ env b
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

/-- As a program's written: nothing is made again. -/
abbrev eval := evalWith fun _ _ => false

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

/-- A group of functions, as they are to each other, and to the rest of the block. Number `i` is a
    `ps i ->ε i r i`, and there are `m` of them from there. -/
def group (loc : Bool) (ps : Nat → Ty) (ε : Nat → Eff) (r : Nat → Ty) : Nat → Nat → List Slot
  | _, 0 => []
  | i, m + 1 => (if loc then .view (.arr true (ps i) (ε i) (r i)) else .own (.arr false (ps i) (ε i) (r i))) :: group loc ps ε r (i + 1) m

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

/-- With more variables, that are `bs`. -/
def push (bs : List Bool) (K : Nat → Bool) : Nat → Bool := fun i => (bs[i]?).getD (K (i - bs.length))

/-- That the fields said to be flat are. -/
def flats (D : Data) (Δ : Caps) : List Bool → Ty → Bool
  | [], .nil => true
  | b :: bs, .arg _ t r => (!b || has D .flat Δ t) && flats D Δ bs r
  | _, _ => false

/-- Whether all that's captured is `K`. -/
def held : (Nat → Bool) → List Bool → Bool
  | _, [] => true
  | K, b :: m => (!b || K 0) && held (fun i => K (i + 1)) m

/-- Which of a function's variables are `K`, if those of its parameters that it keeps are. -/
def kept (ms : List Bool) : Nat → Bool := push ms fun _ => true

/-- Whether all that's given to parameters that are kept is `K`. -/
def gives (K : Nat → Bool) : List Bool → List Nat → Bool
  | _, [] => true
  | [], x :: xs => K x && gives K [] xs
  | m :: ms, x :: xs => (!m || K x) && gives K ms xs

/-- Whether what something gives can't need any arena but arena 0, the function's own, the first `N`
    that it can name, and what the variables `K` need. A copy is new. A call gives only
    what's new, and what it was given, so if all that it's given is from outside a block,
    then so is what it gives. Of a top level, only what it keeps matters. A function needs what it captures, and the arenas it names. A
    field needs what it was in did, unless it's flat. -/
def clean (N : Nat) (K : Nat → Bool) : Tm → Bool
  | .var i => K i
  | .lit _ | .arith _ _ _ | .say _ | .drop _ | .copy _ | .error | .glob _ _ | .top _ _ | .meth _ _ _ => true
  | .con _ _ xs => xs.all K
  | .app k f xs => k.all (· < N) && (K f && xs.all K)
  | .call k _ _ ms xs => k.all (· < N) && gives K ms xs
  | .lam k m _ => k ≤ N && held K m
  | .locl k m _ b => clean N (push [k ≤ N && held K m] K) b
  | .group _ k mask m _ b => clean N (push (List.replicate m (k ≤ N && held K mask)) K) b
  | .case _ i n m t f => clean N (push (n.map (· || K i)) K) t && clean N (push (m.map (· || K i)) K) f
  | .ifz _ t f => clean N K t && clean N K f
  | .lett flat e b => clean N (push [flat || clean N K e] K) b
  | .arena b | .lend _ b => clean N K b

inductive Goal | one (c : Nat) (τ : Ty) | many (ps : List Pred)
  deriving DecidableEq, Repr

/-- That a dictionary is for this class at this type, given those that are in scope. -/
inductive DT (D : Data) (P : Prog) (Δ : Caps) (Ψ : List Pred) : Dict → Goal → Prop
  | param : Ψ[i]? = some (c, τ) → DT D P Δ Ψ (.param i) (.one c τ)
  | inst (θ : Nat → Ty) (η : Nat → Eff) : P.inst k = some I → (∀ a c, I.caps a c → has D c Δ (θ a)) →
      DT D P Δ Ψ ds (.many (I.preds.map (psub θ η))) → DT D P Δ Ψ (.inst k ds) (.one I.cls (I.head.sub θ η))
  | nil : DT D P Δ Ψ .nil (.many [])
  | cons : DT D P Δ Ψ d (.one c τ) → DT D P Δ Ψ ds (.many ps) → DT D P Δ Ψ (.cons d ds) (.many ((c, τ) :: ps))

/-- `HasTy D P Δ Ψ n Γ e τ ε Γ'`: with n arenas that can be named, e is a τ, does no more
    than ε, and leaves Γ' of Γ. -/
inductive HasTy (D : Data) (P : Prog) (Δ : Caps) (Ψ : List Pred) : Nat → List Slot → Tm → Ty → Eff → List Slot → Prop
  | var : Use D Δ Γ i τ Γ' → HasTy D P Δ Ψ n Γ (.var i) τ ε Γ'
  | lit : HasTy D P Δ Ψ n Γ (.lit z) .int ε Γ
  | arith : See Γ i .int → See Γ j .int → HasTy D P Δ Ψ n Γ (.arith o i j) .int ε Γ
  | say : See Γ i .int → .io ∈ ε → HasTy D P Δ Ψ n Γ (.say i) .int ε Γ
  /-- Every use of a top level can be at other types. They have to have the classes
      that its signature asks for. -/
  | glob (θ : Nat → Ty) (η : Nat → Eff) : P.glob g = some (σ, b) → (∀ a c, σ.caps a c → has D c Δ (θ a)) →
      DT D P Δ Ψ ds (.many (σ.preds.map (psub θ η))) →
      HasTy D P Δ Ψ n Γ (.glob g ds) (.arr false (σ.ps.sub θ η) (esub η σ.ε) (σ.r.sub θ η)) ε Γ
  /-- So can every use of a top-level value. What's kept is right for all of them. -/
  | top (θ : Nat → Ty) (η : Nat → Eff) : P.top g = some (σ, b) → (∀ a c, σ.caps a c → has D c Δ (θ a)) →
      DT D P Δ Ψ ds (.many (σ.preds.map (psub θ η))) → HasTy D P Δ Ψ n Γ (.top g ds) (σ.r.sub θ η) ε Γ
  /-- A method is only known by its class's type, whatever the instance. -/
  | meth (θ : Nat → Ty) (η : Nat → Eff) : DT D P Δ Ψ d (.one c (θ 0)) → P.cls c m = some σ →
      (∀ a c, σ.caps a c → has D c Δ (θ a)) → DT D P Δ Ψ ds (.many (σ.preds.map (psub θ η))) →
      HasTy D P Δ Ψ n Γ (.meth d m ds) (.arr false (σ.ps.sub θ η) (esub η σ.ε) (σ.r.sub θ η)) ε Γ
  | lam : k ≤ n → ps.isList → Captures D Δ false Γ m ct →
      HasTy D P Δ Ψ k (params ps ++ .own (.arr false ps ε' r) :: params ct) body r ε' S → (∀ s ∈ S, s.done D Δ) →
      HasTy D P Δ Ψ n Γ (.lam k m body) (.arr false ps ε' r) ε Γ
  | locl : k ≤ n → ps.isList → Captures D Δ true Γ m ct →
      HasTy D P Δ Ψ k (params ps ++ .view (.arr true ps ε' r) :: params ct) body r ε' S → (∀ s ∈ S, s.done D Δ) →
      HasTy D P Δ Ψ n (.view (.arr true ps ε' r) :: Γ) b τ ε (s :: Γ') → s.done D Δ →
      HasTy D P Δ Ψ n Γ (.locl k m body b) τ ε Γ'
  | group {ps : Nat → Ty} {ε' : Nat → Eff} {r : Nat → Ty} {S : Nat → List Slot} : k ≤ n → (∀ i, i < m → (ps i).isList) → Captures D Δ loc Γ mask ct →
      (∀ i, i < m → HasTy D P Δ Ψ k (params (ps i) ++ (group loc ps ε' r 0 m ++ params ct)) (fs i) (r i) (ε' i) (S i)) →
      (∀ i, i < m → ∀ s ∈ S i, s.done D Δ) →
      HasTy D P Δ Ψ n (group loc ps ε' r 0 m ++ Γ) b τ ε (S₀ ++ Γ') → S₀.length = m → (∀ s ∈ S₀, s.done D Δ) →
      HasTy D P Δ Ψ n Γ (.group loc k mask m fs b) τ ε Γ'
  | app : See Γ' f (.arr loc ps ε' r) → (∀ a ∈ ε', a ∈ ε) → (∀ i, k = some i → i < n) → Args D Δ Γ' Γ xs ps →
      HasTy D P Δ Ψ n Γ (.app k f xs) r ε Γ'
  /-- What it keeps is seen from its body, by the same rule as for a block: with only what it
      keeps from outside, so is what it gives. That holds whatever types it's used at. With no
      marks it may keep them all, and there's nothing to see. -/
  | call (θ : Nat → Ty) (η : Nat → Eff) : P.glob g = some (σ, b) → (∀ a c, σ.caps a c → has D c Δ (θ a)) →
      DT D P Δ Ψ ds (.many (σ.preds.map (psub θ η))) → (∀ a ∈ esub η σ.ε, a ∈ ε) → (∀ i, k = some i → i < n) →
      Args D Δ Γ' Γ xs (σ.ps.sub θ η) → ms = [] ∨ clean 0 (kept ms) b → HasTy D P Δ Ψ n Γ (.call k g ds ms xs) (σ.r.sub θ η) ε Γ'
  /-- An ordinary value can only hold what's ordinary. That's asked of what's put in it, and not
      of its type, so there can be a `List File`, but only an empty one. -/
  | con : ρ.isData d → Args D Δ Γ' Γ xs (D.fieldsAt d tag ρ) → D.lin d = true ∨ has D .dup Δ (D.fieldsAt d tag ρ) →
      HasTy D P Δ Ψ n Γ (.con (D.lin d) tag xs) ρ ε Γ'
  /-- Only for what's linear, and it uses it up. -/
  | open : ρ.isData d → D.lin d = true → flats D Δ p (D.fieldsAt d true ρ) → flats D Δ q (D.fieldsAt d false ρ) → Use D Δ Γ i ρ Γ₁ →
      HasTy D P Δ Ψ n (params (D.fieldsAt d true ρ) ++ Γ₁) t τ ε (S₁ ++ Γ') →
      S₁.length = (params (D.fieldsAt d true ρ)).length → (∀ s ∈ S₁, s.done D Δ) →
      HasTy D P Δ Ψ n (params (D.fieldsAt d false ρ) ++ Γ₁) f τ ε (S₂ ++ Γ') →
      S₂.length = (params (D.fieldsAt d false ρ)).length → (∀ s ∈ S₂, s.done D Δ) →
      HasTy D P Δ Ψ n Γ (.case true i p q t f) τ ε Γ'
  /-- What's matched in a view is viewed. -/
  | look : ρ.isData d → flats D Δ p (D.fieldsAt d true ρ) → flats D Δ q (D.fieldsAt d false ρ) → Γ[i]? = some (.view ρ) →
      HasTy D P Δ Ψ n (views (D.fieldsAt d true ρ) ++ Γ) t τ ε (S₁ ++ Γ') →
      S₁.length = (views (D.fieldsAt d true ρ)).length → (∀ s ∈ S₁, s.done D Δ) →
      HasTy D P Δ Ψ n (views (D.fieldsAt d false ρ) ++ Γ) f τ ε (S₂ ++ Γ') →
      S₂.length = (views (D.fieldsAt d false ρ)).length → (∀ s ∈ S₂, s.done D Δ) →
      HasTy D P Δ Ψ n Γ (.case false i p q t f) τ ε Γ'
  /-- The same, where nothing says which of a data type and its linear twin it is. So it has to be right for
      each of them. They only differ in what a type has itself inside: a tree's list of children is linear
      if the tree is. -/
  | lookAny {S₁ S₂ : Nat → List Slot} : ρ.hd = .var g → Δ g (.kind k) → Γ[i]? = some (.view ρ) →
      (∀ d, D.can d (.kind k) → flats D Δ p (D.fieldsAs d true ρ)) → (∀ d, D.can d (.kind k) → flats D Δ q (D.fieldsAs d false ρ)) →
      (∀ d, D.can d (.kind k) → HasTy D P Δ Ψ n (views (D.fieldsAs d true ρ) ++ Γ) t τ ε (S₁ d ++ Γ')) →
      (∀ d, D.can d (.kind k) → (S₁ d).length = (views (D.fieldsAs d true ρ)).length) → (∀ d, D.can d (.kind k) → ∀ s ∈ S₁ d, s.done D Δ) →
      (∀ d, D.can d (.kind k) → HasTy D P Δ Ψ n (views (D.fieldsAs d false ρ) ++ Γ) f τ ε (S₂ d ++ Γ')) →
      (∀ d, D.can d (.kind k) → (S₂ d).length = (views (D.fieldsAs d false ρ)).length) → (∀ d, D.can d (.kind k) → ∀ s ∈ S₂ d, s.done D Δ) →
      HasTy D P Δ Ψ n Γ (.case false i p q t f) τ ε Γ'
  | ifz : See Γ i .int → HasTy D P Δ Ψ n Γ t τ ε Γ' → HasTy D P Δ Ψ n Γ f τ ε Γ' → HasTy D P Δ Ψ n Γ (.ifz i t f) τ ε Γ'
  | lett : HasTy D P Δ Ψ n Γ e σ ε Γ₁ → HasTy D P Δ Ψ n (.own σ :: Γ₁) b τ ε (s :: Γ') → s.done D Δ →
      (flat = true → has D .flat Δ σ) → HasTy D P Δ Ψ n Γ (.lett flat e b) τ ε Γ'
  /-- What a block gives can't need its arena: by its type, or as its last line uses
      nothing that might. At the start, every variable is from outside it, and so are the
      n arenas. -/
  | arena : HasTy D P Δ Ψ (n + 1) Γ b τ ε Γ' → has D .flat Δ τ ∨ clean n (fun _ => true) b → HasTy D P Δ Ψ n Γ (.arena b) τ ε Γ'
  | lend : Γ[i]? = some (.own σ) → HasTy D P Δ Ψ n (Γ.set i (.view σ)) b τ ε (Γ'.set i (.view σ)) →
      Γ'[i]? = some (.own σ) → HasTy D P Δ Ψ n Γ (.lend i b) τ ε Γ'
  | drop : Γ[i]? = some (.own σ) → has D .drop Δ σ → HasTy D P Δ Ψ n Γ (.drop i) .int ε (Γ.set i .gone)
  | copy : See Γ i τ → has D .copy Δ τ → HasTy D P Δ Ψ n Γ (.copy i) τ ε Γ
  /-- Nothing comes after an error, so whatever is left will do. -/
  | error : HasTy D P Δ Ψ n Γ .error τ ε Γ'

/-- That a body does what a signature says. -/
def Scheme.Ok (D : Data) (P : Prog) (σ : Scheme) (b : Tm) : Prop :=
  σ.ps.isList ∧ ∃ S, HasTy D P σ.caps σ.preds 0 (params σ.ps) b σ.r σ.ε S ∧ ∀ s ∈ S, s.done D σ.caps

/-- Each top level is checked once, whatever types it's used at, and so is each method of
    each instance. An instance's type has to have what its class extends, by what the
    instance asks for and other instances. Safety doesn't need
    that: it's so that whoever asks for a class can count on what it extends. -/
structure Prog.Ok (D : Data) (P : Prog) : Prop where
  glob : ∀ g σ b, P.glob g = some (σ, b) → σ.Ok D P b
  /-- A top-level value is pure, as nothing says when it's made, and ordinary, as it can be used
      any number of times. -/
  top : ∀ g σ b, P.top g = some (σ, b) → σ.ps = .nil ∧ σ.ε = [] ∧ has D .dup σ.caps σ.r ∧ σ.Ok D P b
  inst : ∀ k I, P.inst k = some I → ∀ m σ, P.cls I.cls m = some σ → ∃ b, I.body m = some b ∧ (I.method σ).Ok D P b
  super : ∀ k I, P.inst k = some I → ∀ c ∈ P.supers I.cls, ∃ d, DT D P I.caps I.preds d (.one c I.head)
  scaps : ∀ k I, P.inst k = some I → ∀ c ∈ P.scaps I.cls, has D c I.caps I.head

end Core

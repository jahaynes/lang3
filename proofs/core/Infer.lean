/-
  Hindley-Milner inference, from terms with names and no types to what the checker takes.
  Nothing is proved of this, and nothing has to be: if it's wrong, the checker
  refuses what it gives.

  What has to be written: a type for each top level, value or function, and each class's method. A lambda says
  which parameters it views, and that it may capture views, only where that isn't known
  from the type of what it's given to.
-/
import Check
namespace Core

/-- How something is matched. `open` uses it up, and what was in it is owned: it's an error for
    what isn't linear. `view` leaves it, and what's in it is viewed. -/
inductive How
  | «open» | view
  /-- As `view`, for what's known to be ordinary. It's an error for anything else, or what might not be. -/
  | «case»
  deriving BEq, Inhabited

inductive Src
  | v (x : String) | n (z : Int) | arith (minus : Bool) (a b : Src) | say (e : Src)
  | call (k : Option String) (f : Src) (xs : List Src)
  /-- What isn't said is `none`. `loc` is that it may capture views. -/
  | lam (loc : Option Bool) (ps : List (Option Bool × String)) (b : Src)
  | con (c : String) (xs : List Src)
  | case (how : How) (e : Src) (c : String) (xs : List String) (t : Src) (c' : String) (ys : List String) (f : Src)
  /-- Functions that can all use each other, and then the rest of the block. `loc` is as for `lam`. -/
  | recs (loc : Bool) (fs : List (String × List (Option Bool × String) × Src)) (b : Src)
  | ifz (e t f : Src) | lett (x : String) (e b : Src)
  | arena (a : String) (b : Src) | lend (x : String) (b : Src)
  | drop (x : String) | copy (e : Src) | error
  deriving Inhabited

/-- The arenas that it names, and doesn't make. -/
partial def Src.names : Src → List String
  | .arith _ a b | .lett _ a b => a.names ++ b.names
  | .say e | .copy e | .lam _ _ e | .lend _ e => e.names
  | .call k f xs => k.toList ++ f.names ++ xs.flatMap names
  | .con _ xs => xs.flatMap names
  | .case _ e _ _ t _ _ f | .ifz e t f => e.names ++ t.names ++ f.names
  | .recs _ fs b => fs.flatMap (·.2.2.names) ++ b.names
  | .arena a b => b.names.filter (· != a)
  | .v _ | .n _ | .drop _ | .error => []

/-- `effs` has one for each argument, and says which are effects. In the fields, type variable
    0 is the first of the types, and effect variable 0 the first of the effects. `finish` is a linear type that can't be dropped. -/
structure SData where
  effs : List Bool := []
  lin : Bool := false
  finish : Bool := false
  c : String
  t : Ty
  c' : String
  f : Ty

/-- `any` is the type variables that can be linear, `Any a =>`. The others have Dup. `preds` is the
    classes that it asks for, other than Drop, Dup and Copy. -/
structure SFun where
  name : String
  any : List Nat := []
  caps : List (Nat × Cap) := []
  preds : List Pred := []
  ps : Ty
  ε : Eff := []
  r : Ty
  args : List String
  body : Src
  deriving Inhabited

/-- `own` is those that say `Any a`, and that what the class is of is a container of: the a and b of
    `class Any f => Functor f`, with `map : (Any a, Any b) => (a -> b, f a) -> f b`. They can be linear
    where f is, and not where it's ordinary, or could be: see `Source.expand`. A `view f a` doesn't
    make a one of these, so Foldable's are in `any`. -/
structure SMethod where
  name : String
  any : List Nat := []
  own : List Nat := []
  caps : List (Nat × Cap) := []
  preds : List Pred := []
  ps : Ty
  ε : Eff := []
  r : Ty

/-- Type variable 0 is what the class is of, in each of its methods. `supers` is the classes
    that it extends, and `scaps` is which of Drop, Dup and Copy. -/
structure SClass where
  name : String
  /-- `class Any a =>`: something linear can have it too. -/
  any : Bool := false
  supers : List Nat := []
  scaps : List Cap := []
  methods : List SMethod

/-- `for` is only what it's called here. Its methods are in the class's order, and have
    no types or marks of their own. -/
structure SInst where
  cls : Nat
  «for» : String
  any : List Nat := []
  caps : List (Nat × Cap) := []
  preds : List Pred := []
  head : Ty
  methods : List (List String × Src)

structure Source where
  datas : List SData
  classes : List SClass := []
  insts : List SInst := []
  funs : List SFun
  /-- Top-level values, which have no parameters. -/
  tops : List SFun := []

def Ty.mentions (d : Nat) : Ty → Bool
  | .con d' => d' == d
  | .app f t => f.mentions d || t.mentions d
  | .eapp f _ => f.mentions d
  | .arr _ p _ r => p.mentions d || r.mentions d
  | .arg _ t r => t.mentions d || r.mentions d
  | _ => false

/-- In a data type's fields, `g` of the data type itself, `d`, and of whatever it's inside there.
    `inner` is that this is what something is of, and `d` is in that. -/
def Ty.raise (d : Nat) (g : Nat → Ty) (inner : Bool := false) : Ty → Ty
  | .con e => if inner || e == d then g e else .con e
  | .app f t => if inner || f.mentions d || t.mentions d then .app (f.raise d g true) (t.raise d g) else .app f t
  | .eapp f e => if inner || f.mentions d then .eapp (f.raise d g true) e else .eapp f e
  | .arr l p e r => .arr l (p.raise d g) e (r.raise d g)
  | .arg v t r => .arg v (t.raise d g) (r.raise d g)
  | t => t

/-- `linear T`, for any data type T: with n data types, it's number d + n. It's as T is, but
    declared linear, and where T has itself inside it, this has itself, in what's linear too, as
    what's plain can't hold it. So all of a `linear List`'s cells are linear, and what the list
    is of is left alone. What's already declared linear has no other kind. -/
def twins (ds : List SData) : List SData :=
  let twin (e : Nat) : Ty := .con (if (ds[e]?.map (·.lin)).getD true then e else e + ds.length)
  ds ++ ds.zipIdx.map fun (d, i) => { d with lin := true, t := d.t.raise i twin, f := d.f.raise i twin }

def Ty.reroot (h : Ty) : Ty → Ty
  | .app f t => .app (Ty.reroot h f) t
  | .eapp f e => .eapp (Ty.reroot h f) e
  | _ => h
def Ty.vars : Ty → List Nat
  | .var a => [a]
  | .app f t => f.vars ++ t.vars
  | .eapp f _ => f.vars
  | .arr _ p _ r => p.vars ++ r.vars
  | .arg _ t r => t.vars ++ r.vars
  | _ => []

def Ty.count : Ty → Nat | .arg _ _ r => r.count + 1 | _ => 0
theorem Ty.count_raise {d g b} : ∀ {t : Ty}, t.isList → (t.raise d g b).count = t.count
  | .nil, _ => rfl
  | .arg _ _ r, h => by simp only [Ty.raise, Ty.count]; rw [Ty.count_raise (t := r) h]

/-- Any data type can be linear, with the same constructors, and as many fields in each. -/
theorem twins_same {ds : List SData} {i : Nat} {d : SData} (h : ds[i]? = some d) (ht : d.t.isList) (hf : d.f.isList) :
    ∃ d', (twins ds)[ds.length + i]? = some d' ∧ d'.lin = true ∧ d'.c = d.c ∧ d'.c' = d.c' ∧ d'.t.count = d.t.count ∧ d'.f.count = d.f.count := by
  let twin (e : Nat) : Ty := .con (if (ds[e]?.map (·.lin)).getD true then e else e + ds.length)
  exact ⟨{ d with lin := true, t := d.t.raise i twin, f := d.f.raise i twin }, by simp [twins, twin, List.getElem?_append_right, h],
    rfl, rfl, rfl, Ty.count_raise ht, Ty.count_raise hf⟩

theorem Ty.raise_none {d g} : ∀ {t : Ty}, t.mentions d = false → t.raise d g = t
  | .int, _ | .var _, _ | .nil, _ => rfl
  | .con e, h => by simp only [Ty.mentions] at h; simp [Ty.raise, h]
  | .app f t, h => by simp only [Ty.mentions, Bool.or_eq_false_iff] at h; simp [Ty.raise, h]
  | .eapp f _, h => by simp only [Ty.mentions] at h; simp [Ty.raise, h]
  | .arr _ p _ r, h => by simp only [Ty.mentions, Bool.or_eq_false_iff] at h; simp [Ty.raise, Ty.raise_none h.1, Ty.raise_none h.2]
  | .arg _ t r, h => by simp only [Ty.mentions, Bool.or_eq_false_iff] at h; simp [Ty.raise, Ty.raise_none h.1, Ty.raise_none h.2]
/-- What doesn't have itself inside it, as Bytes don't, has the same fields as its twin. -/
theorem twins_kind {ds : List SData} {i : Nat} {d : SData} (h : ds[i]? = some d) (ht : d.t.mentions i = false) (hf : d.f.mentions i = false) :
    ∃ d', (twins ds)[ds.length + i]? = some d' ∧ d'.lin = true ∧ d'.t = d.t ∧ d'.f = d.f := by
  let twin (e : Nat) : Ty := .con (if (ds[e]?.map (·.lin)).getD true then e else e + ds.length)
  exact ⟨{ d with lin := true, t := d.t.raise i twin, f := d.f.raise i twin }, by simp [twins, twin, List.getElem?_append_right, h],
    rfl, Ty.raise_none ht, Ty.raise_none hf⟩

/-- In a signature, `view List a` is a view of a `List a` or a `linear List a`: the list is a type
    variable of its own, of that kind, and is all that's asked of it. `vs` is variables not yet used. -/
def eithers (ds : List SData) (vs : List Nat) : Ty → List Nat → List (Nat × Cap) → Ty × List Nat × List (Nat × Cap)
  | .arg true t r, any, caps => match t.hd, vs with
    | .con k, v :: vs =>
      let n := ds.length / 2
      if k ≥ n || ((ds[k]?.map (·.lin)).getD true) then
        let (r, any, caps) := eithers ds (v :: vs) r any caps; (.arg true t r, any, caps)
      else
        let (r, any, caps) := eithers ds vs r (v :: any) ((v, .kind k) :: caps)
        (.arg true (Ty.reroot (.var v) t) r, any, caps)
    | _, vs => let (r, any, caps) := eithers ds vs r any caps; (.arg true t r, any, caps)
  | .arg v t r, any, caps => let (r, any, caps) := eithers ds vs r any caps; (.arg v t r, any, caps)
  | t, any, caps => (t, any, caps)

/-- Whether it's of a data type that's linear. -/
def Source.linear (ds : List SData) (t : Ty) : Bool := match t.head with
  | some d => (ds[d]?.map (·.lin)).getD false
  | none => false

/-- Whether any of its methods has an `own`. -/
def SClass.owns (C : SClass) : Bool := C.methods.any fun m => !m.own.isEmpty

/-- Adds what each class extends to what a signature asks for: `Ord a =>` is `(Ord a, Eq a) =>`.
    Drop, Dup and Copy can only be asked of type variables, so `Num (f a) =>` doesn't add one.

    The core has nothing like `own`. Each class is two there: with n classes, number c is where they're
    ordinary, and number n + c is where they can be anything. An instance for something linear is in
    both, with the same methods. No signature asks for the second, as only a type that's known to be linear has it:
    `finish` picks which of them each use of a method is of. -/
partial def Source.expand (S : Source) : Source :=
  let rec preds (seen : List Pred) : List Pred → List Pred
    | [] => seen
    | p :: ps => if seen.contains p then preds seen ps else
      preds (seen ++ [p]) (ps ++ ((S.classes[p.1]?.map (·.supers)).getD []).map (·, p.2))
  let caps (cs : List (Nat × Cap)) (ps : List Pred) := cs ++ ps.flatMap fun
    | (c, .var a) => ((S.classes[c]?.map fun C => if C.any then C.scaps else .dup :: C.scaps).getD []).map (a, ·)
    | _ => []
  { S with
    datas := twins S.datas
    funs := S.funs.map fun F =>
      let ps := preds [] F.preds
      let used := F.ps.vars ++ F.r.vars ++ F.preds.flatMap (·.2.vars)
      let (qs, any, ks) := eithers (twins S.datas) ((List.range 8).filter (!used.contains ·)) F.ps F.any []
      { F with preds := ps, caps := ks ++ caps F.caps ps, ps := qs, any }
    tops := S.tops.map fun F => let ps := preds [] F.preds; { F with preds := ps, caps := caps F.caps ps }
    insts :=
      let insts := S.insts.map fun I => let ps := preds [] I.preds; { I with preds := ps, caps := caps I.caps ps }
      insts ++ (insts.filter fun I => Source.linear (twins S.datas) I.head && ((S.classes[I.cls]?.map (·.owns)).getD false)).map
        fun I => { I with cls := S.classes.length + I.cls }
    -- The class says whether its own type variable can be linear, for each of its methods.
    classes :=
      let classes := S.classes.map fun C => { C with methods := C.methods.map fun M =>
        let ps := preds [] M.preds
        let used := 0 :: M.ps.vars ++ M.r.vars ++ M.preds.flatMap (·.2.vars)
        -- A method's `view List a` is of either kind too, which is a type variable of the method's own.
        let (qs, any, ks) := eithers (twins S.datas) ((List.range 8).filter (!used.contains ·)) M.ps (M.any.filter (· != 0)) []
        { M with preds := ps, caps := ks ++ caps M.caps ps, ps := qs, any := (if C.any then [0] else []) ++ any } }
      classes ++ classes.map fun C => { C with supers := [], methods := C.methods.map fun M => { M with any := M.any ++ M.own } } }

/-- The core counts a data type's arguments from the last. -/
def SData.flip (d : SData) (t : Ty) : Ty :=
  let n := (d.effs.filter (!·)).length
  let m := (d.effs.filter id).length
  t.sub (fun a => .var (n - 1 - a)) (fun e => [.var (m - 1 - e)])

/-- The compiler works out each data type's own classes: as many as its fields allow. -/
def declare (ds : List SData) : List Decl :=
  let first := ds.map fun d => Decl.mk d.lin
    (if d.lin then (if d.finish then [.flat] else [.drop, .copy, .flat]) else [.dup, .drop, .copy]) (d.flip d.t) (d.flip d.f)
  let again (xs : List Decl) := xs.map fun d =>
    let can := d.can.filter fun c => has (dataOf xs) c (fun _ _ => true) d.t && has (dataOf xs) c (fun _ _ => true) d.f
    { d with can }
  let all := (List.range (4 * ds.length + 1)).foldl (fun xs _ => again xs) first
  -- An ordinary data type and its twin are of one kind.
  let n := ds.length / 2
  all.zipIdx.map fun (d, i) =>
    let k := i % n
    match all[k]? with
    | some o => if !o.lin then { d with can := .kind k :: d.can } else d
    | none => d

/-! ## Names -/

inductive ITm
  | var (i : Nat) | lit (z : Int) | arith (minus : Bool) (i j : Nat) | say (i : Nat) | glob (g : Nat) | top (g : Nat) | meth (c m : Nat)
  | lam (k : Nat) (ms : List Bool) (mask : List Bool) (b : ITm)
  | locl (k : Nat) (ms : List Bool) (mask : List Bool) (b c : ITm)
  | group (loc : Bool) (k : Nat) (fs : List (List Bool × ITm)) (mask : List Bool) (c : ITm)
  | app (k : Option Nat) (f : Nat) (xs : List Nat)
  | call (k : Option Nat) (g : Nat) (xs : List Nat)
  | con (d : Nat) (tag : Bool) (xs : List Nat)
  | case (how : How) (d : Nat) (i n m : Nat) (t f : ITm)
  | ifz (i : Nat) (t f : ITm) | lett (e b : ITm) | arena (b : ITm) | lend (i : Nat) (b : ITm)
  | drop (i : Nat) | copy (i : Nat) | error
  deriving Inhabited

partial def ITm.uses (x : Nat) : ITm → Bool
  | .var i | .say i | .drop i | .copy i => i == x
  | .arith _ i j => i == x || j == x
  | .lam _ ms _ b => b.uses (x + ms.length + 1)
  | .locl _ ms _ b c => b.uses (x + ms.length + 1) || c.uses (x + 1)
  | .group _ _ fs _ c => fs.any (fun (ms, b) => b.uses (x + ms.length + fs.length)) || c.uses (x + fs.length)
  | .app _ f xs => f == x || xs.contains x
  | .con _ _ xs | .call _ _ xs => xs.contains x
  | .case _ _ i n m t f => i == x || t.uses (x + n) || f.uses (x + m)
  | .ifz i t f => i == x || t.uses x || f.uses x
  | .lett e b => e.uses x || b.uses (x + 1)
  | .arena b => b.uses x
  | .lend i b => i == x || b.uses x
  | _ => false

/-- `ty` is what's known of its type before inference, which is only what's been written. -/
structure Var where
  name : String
  view : Bool
  ty : Option Ty := none

structure Scope where
  vars : List Var
  arenas : List String := []

abbrev M := StateT Nat (Except String)
def idx (sc : Scope) (x : String) : M Nat :=
  match sc.vars.findIdx? (·.name == x) with | some i => pure i | none => throw s!"no {x}"
def fresh : M Nat := do let n ← get; set (n + 1); pure n

def Ty.toList : Ty → List (Bool × Ty)
  | .arg v t r => (v, t) :: r.toList
  | _ => []

def spine : List (Bool × Ty) → Ty := List.foldr (fun (v, t) r => .arg v t r) .nil

section
variable (S : Source) (D : Data)

def conOf (c : String) : M (Nat × Bool) :=
  match S.datas.findIdx? (·.c == c), S.datas.findIdx? (·.c' == c) with
  | some d, _ => pure (d, true)
  | _, some d => pure (d, false)
  | _, _ => throw s!"no {c}"

def topOf (x : String) : Option Nat := S.tops.findIdx? (·.name == x)

def methOf (x : String) : Option (Nat × Nat) :=
  S.classes.zipIdx.findSome? fun (c, i) => (c.methods.findIdx? (·.name == x)).map (i, ·)

/-- What's been written of a function's type. -/
def written (sc : Scope) : Src → Option Ty
  | .v x => match sc.vars.find? (·.name == x), S.funs.find? (·.name == x), methOf S x with
    | some y, _, _ => y.ty
    | _, some F, _ => some (.arr false F.ps F.ε F.r)
    | _, _, some (c, m) => S.classes[c]?.bind (·.methods[m]?) |>.map fun m => .arr false m.ps m.ε m.r
    | _, _, _ => (topOf S x).bind fun g => S.tops[g]?.map (·.r)
  | _ => none

/-- A lambda's marks: what it says, or else what's wanted of it, or else none. -/
def marks (want : Option Ty) (loc : Option Bool) (ps : List (Option Bool × String)) : Bool × List Var × Option Ty :=
  let (l, ts, r) := match want with
    | some (.arr l ts _ r) => (l, ts.toList, some r)
    | _ => (false, [], none)
  (loc.getD l, ps.zipIdx.map fun ((v, x), i) => ⟨x, v.getD ((ts[i]?.map (·.1)).getD false), ts[i]?.map (·.2)⟩, r)

/-- `want` is the type that something should have, as far as it's been written. -/
abbrev Want := Option Ty

mutual
partial def bind (sc : Scope) (x : String) (want : Want) (e : Src) (k : Scope → M ITm) : M ITm := do
  match e with
  | .lam l ps b =>
    let (l, vs, r) := marks want l ps
    if l then do
      let (n, b) ← lamBody sc true vs r b
      let c ← k { sc with vars := ⟨x, true, want⟩ :: sc.vars }
      return .locl n (vs.map (·.view)) (captured sc vs b) b c
  | _ => pure ()
  let e ← expr sc want e
  let c ← k { sc with vars := ⟨x, false, want⟩ :: sc.vars }
  pure (.lett e c)

partial def captured (sc : Scope) (vs : List Var) (b : ITm) : List Bool :=
  (List.range sc.vars.length).map fun i => b.uses (i + vs.length + 1)

/-- With how many of the arenas it can name: up to the innermost that it does. -/
partial def lamBody (sc : Scope) (loc : Bool) (vs : List Var) (want : Want) (b : Src) : M (Nat × ITm) := do
  let used := b.names
  let arenas := (sc.arenas.reverse.dropWhile (!used.contains ·)).reverse
  pure (arenas.length, ← expr { vars := vs ++ ⟨"rec", loc, none⟩ :: sc.vars, arenas } want b)

partial def atom (sc : Scope) (want : Want) (e : Src) (k : Scope → String → M ITm) : M ITm := do
  let temp := do let x := s!"%{← fresh}"; bind sc x want e (k · x)
  match e with
  | .v x => if sc.vars.any (·.name == x) then k sc x else temp
  | _ => temp

partial def atoms (sc : Scope) (es : List (Src × Want)) (k : Scope → List String → M ITm) : M ITm :=
  match es with
  | [] => k sc []
  | (e, t) :: es => atom sc t e fun sc x => atoms sc es fun sc xs => k sc (x :: xs)

partial def expr (sc : Scope) (want : Want) : Src → M ITm
  | .v x => match sc.vars.findIdx? (·.name == x), S.funs.findIdx? (·.name == x), methOf S x with
    | some i, _, _ => pure (.var i)
    | _, some g, _ => pure (.glob g)
    | _, _, some (c, m) => pure (.meth c m)
    | _, _, _ => match topOf S x with | some g => pure (.top g) | none => throw s!"no {x}"
  | .n z => pure (.lit z)
  | .arith o a b => atoms sc [(a, none), (b, none)] fun sc xs => do
    match ← xs.mapM (idx sc) with | [i, j] => pure (.arith o i j) | _ => throw "arith"
  | .say e => atom sc none e fun sc x => do pure (.say (← idx sc x))
  | .call k f xs =>
    let ts := match written S sc f with | some (.arr _ ps _ _) => ps.toList | _ => []
    let xs := xs.zipIdx.map fun (x, i) => (x, ts[i]?.map (·.2))
    let arena (sc : Scope) : M (Option Nat) := match k with
      | none => pure none
      | some a => match sc.arenas.reverse.findIdx? (· == a) with | some i => pure (some (sc.arenas.length - 1 - i)) | none => throw s!"no @{a}"
    -- A top level that's called by its name.
    let top := match f with | .v x => if sc.vars.any (·.name == x) then none else S.funs.findIdx? (·.name == x) | _ => none
    match top with
    | some g => atoms sc xs fun sc ys => do pure (.call (← arena sc) g (← ys.mapM (idx sc)))
    | none => atoms sc ((f, none) :: xs) fun sc ys => do
      match ← ys.mapM (idx sc) with | f :: xs => pure (.app (← arena sc) f xs) | _ => throw "call"
  | .lam l ps b => do
    let (_, vs, r) := marks want l ps
    let (n, b) ← lamBody sc false vs r b
    pure (.lam n (vs.map (·.view)) (captured sc vs b) b)
  | .con c xs => do
    let (d, t) ← conOf S c
    let ts := (D.fields d t).toList
    atoms sc (xs.zipIdx.map fun (x, i) => (x, ts[i]?.map (·.2))) fun sc xs => do pure (.con d t (← xs.mapM (idx sc)))
  | .case how e c xs t _ ys f => atom sc none e fun sc x => do
    let i ← idx sc x
    let viewed := (sc.vars[i]?.map (·.view)).getD false
    let v := how != .open
    let (d, tag) ← conOf S c
    -- To view something that's owned, it's lent for as long as the match is.
    let lend := v && !viewed
    let sc := if lend then { sc with vars := sc.vars.modify i ({ · with view := true }) } else sc
    let t ← expr { sc with vars := xs.map (⟨·, v, none⟩) ++ sc.vars } want t
    let f ← expr { sc with vars := ys.map (⟨·, v, none⟩) ++ sc.vars } want f
    let m : ITm := if tag then .case how d i xs.length ys.length t f else .case how d i ys.length xs.length f t
    pure (if lend then .lend i m else m)
  | .recs l fs b => do
    let group := fs.map fun (f, _) => (⟨f, l, none⟩ : Var)
    -- They share what they capture, and so the arenas that they can name.
    let used := fs.flatMap (·.2.2.names)
    let arenas := (sc.arenas.reverse.dropWhile (!used.contains ·)).reverse
    let bs ← fs.mapM fun (_, ps, b) => do
      let vs := ps.map fun (v, x) => (⟨x, v.getD false, none⟩ : Var)
      pure (vs.map (·.view), ← expr { vars := vs ++ group ++ sc.vars, arenas } none b)
    let mask := (List.range sc.vars.length).map fun i => bs.any fun (ms, b) => b.uses (i + ms.length + fs.length)
    pure (.group l arenas.length bs mask (← expr { sc with vars := group ++ sc.vars } want b))
  | .ifz e t f => atom sc none e fun sc x => do pure (.ifz (← idx sc x) (← expr sc want t) (← expr sc want f))
  | .lett x e b => bind sc x none e fun sc => expr sc want b
  | .arena a b => do pure (.arena (← expr { sc with arenas := sc.arenas ++ [a] } want b))
  | .lend x b => do
    let i ← idx sc x
    pure (.lend i (← expr { sc with vars := sc.vars.modify i ({ · with view := true }) } want b))
  | .drop x => do pure (.drop (← idx sc x))
  | .copy e => atom sc none e fun sc x => do pure (.copy (← idx sc x))
  | .error => pure .error
end

/-! ## Types -/

/-- Variables from here on are to be found out, and others are a signature's own. -/
def meta0 : Nat := 1000

structure IS where
  next : Nat := meta0
  sub : List (Nat × Ty) := []
  /-- Each effect that has to be within another. -/
  within : List (Eff × Eff) := []
  /-- Which of a data type and its linear twin is meant, wherever one is made or matched. -/
  kinds : List (Nat × Nat) := []
  /-- Those that are linear if either is: a data type, and what it's inside in its own fields. -/
  links : List (Nat × Nat) := []
  /-- The signature's own type variables that are one of a data type and its twin. -/
  rigid : List (Nat × Nat) := []

abbrev I := StateT IS (Except String)
def newN : I Nat := do let s ← get; set { s with next := s.next + 1 }; pure s.next
def newT : I Ty := do pure (.var (← newN))
def newE : I Eff := do pure [.var (← newN)]
def leq (a b : Eff) : I Unit := modify fun s => { s with within := (a, b) :: s.within }

partial def zonk (s : List (Nat × Ty)) : Ty → Ty
  | .var a => match s.lookup a with | some t => zonk s t | none => .var a
  | .app f t => .app (zonk s f) (zonk s t)
  | .eapp f e => .eapp (zonk s f) e
  | .arr l p e r => .arr l (zonk s p) e (zonk s r)
  | .arg v t r => .arg v (zonk s t) (zonk s r)
  | t => t
def now (t : Ty) : I Ty := do pure (zonk (← get).sub t)

def occurs (a : Nat) : Ty → Bool
  | .var b => a == b
  | .app f t => occurs a f || occurs a t
  | .eapp f _ => occurs a f
  | .arr _ p _ r => occurs a p || occurs a r
  | .arg _ t r => occurs a t || occurs a r
  | _ => false

partial def unify (a b : Ty) : I Unit := do
  match ← now a, ← now b with
  | .int, .int | .nil, .nil => pure ()
  | .var a, .var b =>
    if a == b then pure ()
    else if a ≥ meta0 then modify fun s => { s with sub := (a, .var b) :: s.sub }
    else if b ≥ meta0 then modify fun s => { s with sub := (b, .var a) :: s.sub }
    else throw "two of the signature's type variables would be the same"
  | .var a, t | t, .var a =>
    if a < meta0 then throw s!"type variable {a} isn't a {repr t}"
    else if occurs a t then throw "infinite type"
    else modify fun s => { s with sub := (a, t) :: s.sub }
  | .con d, .con d' => if d == d' then pure () else throw "different data types"
  | .app f t, .app f' t' => unify f f'; unify t t'
  | .eapp f e, .eapp f' e' => unify f f'; leq e e'; leq e' e
  | .arr l p e r, .arr l' p' e' r' =>
    if l != l' then throw "local, and not" else unify p p'; leq e e'; leq e' e; unify r r'
  | .arg v t r, .arg v' t' r' => if v != v' then throw "view, and not" else unify t t'; unify r r'
  | a, b => throw s!"{repr a} isn't {repr b}"

/-- What's used can do less than what's wanted. -/
def fits (a b : Ty) : I Unit := do
  match ← now a, ← now b with
  | .arr _ p e r, .arr _ p' e' r' => unify p p'; leq e e'; unify r r'
  | a, b => unify a b

/-- A data type, of what's to be found out, and its fields. A constructor doesn't say whether
    it's of the ordinary one or the linear one, so that's to be found out too. -/
def newData (d : Nat) (how : How := .view) (side : Option Bool := none) : I (Ty × (Bool → Ty)) := do
  let kind (d : Nat) : I Ty := do
    if D.lin d then return .con d
    let k ← newN
    modify fun s => { s with kinds := (k, d) :: s.kinds }
    pure (.var k)
  let h ← kind d
  if how == .case then
    if D.lin d then throw "case, of something linear" else unify h (.con d)
  -- Only what's linear can be opened.
  if let (true, .var k) := (how == .open, h) then modify fun s => { s with sub := (k, .con (d + S.datas.length / 2)) :: s.sub }
  let around := (List.range (S.datas.length / 2)).filter fun e => e != d &&
    [true, false].any fun tag => ((D.fields d tag).raise d (fun e' => if e' == e then .con S.datas.length else .con e')).mentions S.datas.length
  let hs ← around.mapM fun e => do pure (e, ← match side with
    | some lin => pure (.con (if lin && !D.lin e then e + S.datas.length / 2 else e))
    | none => kind e)
  for (_, h') in hs do
    if let (.var k, .var k') := (h, h') then modify fun s => { s with links := (k, k') :: s.links }
  let g (e : Nat) : Ty := if e == d then h else (hs.lookup e).getD (.con e)
  let t ← ((S.datas[d]?.map (·.effs)).getD []).foldlM (fun t e => do if e then pure (.eapp t (← newE)) else pure (.app t (← newT))) h
  pure (t, fun tag => (D.fieldsAt d tag t).raise d g)

/-- Settles each of those. It's ordinary if nothing says. -/
def kinds (Δ : Caps) : I Unit := do
  let n := S.datas.length / 2
  for _ in List.range ((← get).links.length + 1) do
    for (k, k') in (← get).links do
      for (k, k') in [(k, k'), (k', k)] do
        if let (.con d, .var a) := (← now (.var k), ← now (.var k')) then
          if let (true, some e) := (d ≥ n && a ≥ meta0, (← get).kinds.lookup k') then
            modify fun s => { s with sub := (a, .con (e + n)) :: s.sub }
  for (k, d) in (← get).kinds do
    match ← now (.var k) with
    | .var a => if a ≥ meta0 then modify fun s => { s with sub := (a, .con d) :: s.sub } else if Δ a (.kind d) then pure () else throw s!"type variable {a} isn't a data type"
    | .con d' => if d' == d || d' == d + S.datas.length / 2 then pure () else throw "different data types"
    | _ => throw "different data types"

/-- A signature, at types that are to be found out. -/
def instantiate (ps : Ty) (ε : Eff) (r : Ty) : I (Ty × List Ty × List Eff) := do
  let ts ← (List.range 8).mapM fun _ => newT
  let es ← (List.range 8).mapM fun _ => newE
  let s := Ty.sub (tyAt ts) (effAt es)
  pure (.arr false (s ps) (esub (effAt es) ε) (s r), ts, es)

def give (Γ : List Ty) (xs : List Nat) (ps : Ty) : I Unit := do
  let ps := ps.toList
  if xs.length != ps.length then throw "wrong number of arguments"
  for (x, _, t) in xs.zip ps do fits (Γ.getD x .int) t

partial def infer (Γ : List Ty) (ε : Eff) : ITm → I (Ty × ATm)
  | .var i => do
    match ← now (Γ.getD i .int) with
    | .arr false p e r => do
      let e' ← newE; leq e e'
      pure (.arr false p e' r, .var i (.arr false p e' r))
    | t => pure (t, .var i t)
  | .lit z => pure (.int, .lit z)
  | .arith o i j => do unify (Γ.getD i .nil) .int; unify (Γ.getD j .nil) .int; pure (.int, .arith o i j)
  | .say i => do unify (Γ.getD i .nil) .int; leq [.io] ε; pure (.int, .say i)
  | .glob g => do
    let some F := S.funs[g]? | throw "glob"
    let (t, ts, es) ← instantiate F.ps F.ε F.r
    pure (t, .glob g ts es .nil)
  | .top g => do
    let some F := S.tops[g]? | throw "top"
    let (t, ts, es) ← instantiate F.ps F.ε F.r
    match t with | .arr _ _ _ r => pure (r, .top g ts es .nil) | _ => throw "top"
  | .meth c m => do
    let some M := S.classes[c]?.bind (·.methods[m]?) | throw "method"
    let (t, ts, es) ← instantiate M.ps M.ε M.r
    pure (t, .meth c .nil m ts es .nil)
  | .lam k ms m b => do
    let ps := spine (← ms.mapM fun v => do pure (v, ← newT))
    let e ← newE; let r ← newT
    let (r', b) ← infer (ps.toList.map (·.2) ++ .arr false ps e r :: Γ) e b
    unify r' r
    pure (.arr false ps e r, .lam k ps e r m b)
  | .locl k ms m b c => do
    let ps := spine (← ms.mapM fun v => do pure (v, ← newT))
    let e ← newE; let r ← newT
    let (r', b) ← infer (ps.toList.map (·.2) ++ .arr true ps e r :: Γ) e b
    unify r' r
    let (t, c) ← infer (.arr true ps e r :: Γ) ε c
    pure (t, .locl k ps e r m b c)
  | .group l k fs m c => do
    let sig ← fs.mapM fun (ms, _) => do
      let ps := spine (← ms.mapM fun v => do pure (v, ← newT))
      pure (ps, ← newE, ← newT)
    let Γ' := sig.map (fun (ps, e, r) => .arr l ps e r) ++ Γ
    let bs ← (fs.zip sig).mapM fun ((_, b), ps, e, r) => do
      let (r', b) ← infer (ps.toList.map (·.2) ++ Γ') e b
      unify r' r
      pure b
    let (t, c) ← infer Γ' ε c
    pure (t, .group l k sig m (fun i => bs[i]?.getD (.lit 0)) c)
  | .app k f xs => do
    match ← now (Γ.getD f .int) with
    | .arr _ ps e r => do give Γ xs ps; leq e ε; pure (r, .app k f xs)
    | t => do
      let ps := spine (xs.map fun x => (false, Γ.getD x .int))
      let e ← newE; let r ← newT
      unify t (.arr false ps e r); leq e ε
      pure (r, .app k f xs)
  | .call k g xs => do
    let some F := S.funs[g]? | throw "glob"
    match ← instantiate F.ps F.ε F.r with
    | (.arr _ ps e r, ts, es) => give Γ xs ps; leq e ε; pure (r, .call k g ts es .nil [] xs)
    | _ => throw "glob"
  | .con d tag xs => do
    let (t, fields) ← newData S D d
    give Γ xs (fields tag)
    pure (t, .con d (D.lin d) tag t xs)
  | .case o d i n m t f => do
    -- Where nothing says which of the two it is, and what it has itself inside is different in each, it's done for each.
    if let (.view, some (.var g)) := (o, (← now (Γ.getD i .int)).hd |> some) then
      if (← get).rigid.contains (g, d) && [true, false].any fun tag => D.fieldsAs (D.twin d) tag (.var g) != D.fieldsAs d tag (.var g) then
        let arms (lin : Bool) : I (Ty × ATm × ATm) := do
          let (s, fields) ← newData S D d o (some lin)
          unify (Γ.getD i .int) s
          let a := (fields true).toList.map (·.2)
          let b := (fields false).toList.map (·.2)
          if a.length != n || b.length != m then throw "wrong number of fields"
          let (r, t) ← infer (a ++ Γ) ε t
          let (r', f) ← infer (b ++ Γ) ε f
          unify r r'
          pure (r, t, f)
        let (r, t₁, f₁) ← arms false
        let (r', t₂, f₂) ← arms true
        unify r r'
        return (r, .each d (Γ.getD i .int) i [] [] t₁ f₁ t₂ f₂)
    let (s, fields) ← newData S D d o
    unify (Γ.getD i .int) s
    let a := (fields true).toList.map (·.2)
    let b := (fields false).toList.map (·.2)
    if a.length != n || b.length != m then throw "wrong number of fields"
    let (r, t) ← infer (a ++ Γ) ε t
    let (r', f) ← infer (b ++ Γ) ε f
    unify r r'
    pure (r, .case (o == .open) d s i [] [] t f)
  | .ifz i t f => do
    unify (Γ.getD i .nil) .int
    let (r, t) ← infer Γ ε t
    let (r', f) ← infer Γ ε f
    unify r r'
    pure (r, .ifz i t f)
  | .lett e b => do
    let (t, e) ← infer Γ ε e
    let (r, b) ← infer (t :: Γ) ε b
    pure (r, .lett false t e b)
  | .arena b => do let (t, b) ← infer Γ ε b; pure (t, .arena b)
  | .lend i b => do let (t, b) ← infer Γ ε b; pure (t, .lend i b)
  | .drop i => pure (.int, .drop i)
  | .copy i => pure (Γ.getD i .int, .copy i)
  | .error => do let t ← newT; pure (t, .error t)

/-- Each effect as a set, in one order. -/
def norm (e : Eff) : Eff :=
  (if e.contains .io then [.io] else []) ++
    ((e.filterMap fun | .var a => some a | _ => none).mergeSort (· ≤ ·)).eraseDups.map .var

/-- The fewest effects that will do, as lang3 finds them. -/
partial def solve (cs : List (Eff × Eff)) (s : List (Nat × Eff)) : List (Nat × Eff) :=
  let value (s : List (Nat × Eff)) (e : Eff) : Eff :=
    norm (e.flatMap fun | .var a => if a ≥ meta0 then (s.lookup a).getD [] else [.var a] | a => [a])
  let s' := cs.foldl (init := s) fun s (e, limit) =>
    let more := (value s e).filter (!(value s limit).contains ·)
    match more, limit.findSome? (fun | .var a => if a ≥ meta0 then some a else none | _ => none) with
    | [], _ | _, none => s
    | _, some a => (a, norm ((s.lookup a).getD [] ++ more)) :: s.filter (·.1 != a)
  if s'.all (fun (a, e) => s.lookup a == some e) then s else solve cs s'

/-! ## Instances -/

/-- What an instance's variables have to be for its head to be this. -/
partial def match' (s : List (Nat × Ty) × List (Nat × Eff)) : Ty → Ty → Option (List (Nat × Ty) × List (Nat × Eff))
  | .var a, t => match s.1.lookup a with
    | some t' => if t == t' then some s else none
    | none => some ((a, t) :: s.1, s.2)
  | .con d, .con d' => if d == d' then some s else none
  | .app f t, .app f' t' => do match' (← match' s f f') t t'
  | .eapp f [.var a], .eapp f' e => do
    let s ← match' s f f'
    match s.2.lookup a with
    | some e' => if e == e' then some s else none
    | none => some (s.1, (a, e) :: s.2)
  | .arr l p e r, .arr l' p' e' r' => if l == l' && e == e' then do match' (← match' s p p') r r' else none
  | .arg v t r, .arg v' t' r' => if v == v' then do match' (← match' s t t') r r' else none
  | a, b => if a == b then some s else none

partial def resolve (Ψ : List Pred) (p : Pred) : Except String ADict := do
  if let some i := Ψ.findIdx? (· == p) then return .param i
  for (I, k) in S.insts.zipIdx do
    if I.cls == p.1 then
      if let some (ts, es) := match' ([], []) I.head p.2 then
        let ts := (List.range 8).map fun a => (ts.lookup a).getD .int
        let es := (List.range 8).map fun a => (es.lookup a).getD []
        let ds ← (I.preds.map (psub (tyAt ts) (effAt es))).mapM (resolve Ψ)
        return .inst k ts es (ds.foldr .cons .nil)
  throw s!"no {(S.classes[p.1]?.map (·.name)).getD "class"} for {repr p.2}"

/-- The first, with only what both say is flat, for a body that's done twice. -/
def ATm.meet : ATm → ATm → ATm
  | .lett l σ e b, .lett l' _ e' b' => .lett (l && l') σ (e.meet e') (b.meet b')
  | .case o d r i p q a b, .case _ _ _ _ p' q' a' b' => .case o d r i (p.zipWith and p') (q.zipWith and q') (a.meet a') (b.meet b')
  | .each d r i p q a b c e, .each _ _ _ p' q' a' b' c' e' => .each d r i (p.zipWith and p') (q.zipWith and q') (a.meet a') (b.meet b') (c.meet c') (e.meet e')
  | .lam k p e r m b, .lam _ _ _ _ _ b' => .lam k p e r m (b.meet b')
  | .locl k p e r m b c, .locl _ _ _ _ _ b' c' => .locl k p e r m (b.meet b') (c.meet c')
  | .ifz i a b, .ifz _ a' b' => .ifz i (a.meet a') (b.meet b')
  | .arena b, .arena b' => .arena (b.meet b')
  | .lend i b, .lend _ b' => .lend i (b.meet b')
  | a, _ => a

/-- Puts in what was found out, and from that, each dictionary. -/
partial def finish (Ψ : List Pred) (Δ : Caps) (f : Ty → Ty) (g : Eff → Eff) : ATm → Except String ATm
  | .var i t => pure (.var i (f t))
  | .glob i ts es _ => do
    let (ts, es) := (ts.map f, es.map g)
    let ps := (S.funs[i]?.map (·.preds)).getD []
    pure (.glob i ts es (← dicts ts es ps))
  | .top i ts es _ => do
    let (ts, es) := (ts.map f, es.map g)
    let ps := (S.tops[i]?.map (·.preds)).getD []
    pure (.top i ts es (← dicts ts es ps))
  | .call k i ts es _ ms xs => do
    let (ts, es) := (ts.map f, es.map g)
    let ps := ((S.funs[i]?.map (·.preds)).getD [])
    pure (.call k i ts es (← dicts ts es ps) ms xs)
  | .meth c _ m ts es _ => do
    let (ts, es) := (ts.map f, es.map g)
    let ps := ((S.classes[c]?.bind (·.methods[m]?)).map (·.preds)).getD []
    let owns := (S.classes[c]?.map (·.owns)).getD false
    let c := if owns && Source.linear S.datas (tyAt ts 0) then S.classes.length / 2 + c else c
    pure (.meth c (← resolve S Ψ (c, tyAt ts 0)) m ts es (← dicts ts es ps))
  | .lam k p e r m b => do pure (.lam k (f p) (g e) (f r) m (← finish Ψ Δ f g b))
  | .locl k p e r m b c => do pure (.locl k (f p) (g e) (f r) m (← finish Ψ Δ f g b) (← finish Ψ Δ f g c))
  | .group l k sig m fs c => do
    let bs ← (List.range sig.length).mapM fun i => finish Ψ Δ f g (fs i)
    pure (.group l k (sig.map fun (p, e, r) => (f p, g e, f r)) m (fun i => bs[i]?.getD (.lit 0)) (← finish Ψ Δ f g c))
  | .con d _ t a xs => let d := (f a).head.getD d; pure (.con d (D.lin d) t (f a) xs)
  | .case o d s i _ _ a b => do
    let d := (f s).head.getD d
    let flat (tag : Bool) : List Bool := match matched D Δ d (f s) with | some fs => (fs tag).toList.map (fun (x : Bool × Ty) => has D .flat Δ x.2) | none => []
    pure (.case o d (f s) i (flat true) (flat false) (← finish Ψ Δ f g a) (← finish Ψ Δ f g b))
  | .each d r i _ _ a b a' b' => do
    let flat (tag : Bool) : List Bool := ((D.fieldsAs d tag (f r)).toList.zip (D.fieldsAs (D.twin d) tag (f r)).toList).map fun (x, y) =>
      has D .flat Δ x.2 && has D .flat Δ y.2
    let (a, b, a', b') := (← finish Ψ Δ f g a, ← finish Ψ Δ f g b, ← finish Ψ Δ f g a', ← finish Ψ Δ f g b')
    pure (.each d (f r) i (flat true) (flat false) (a.meet a') (b.meet b') (a'.meet a) (b'.meet b))
  | .ifz i a b => do pure (.ifz i (← finish Ψ Δ f g a) (← finish Ψ Δ f g b))
  | .lett _ t a b => do pure (.lett (has D .flat Δ (f t)) (f t) (← finish Ψ Δ f g a) (← finish Ψ Δ f g b))
  | .arena b => do pure (.arena (← finish Ψ Δ f g b))
  | .lend i b => do pure (.lend i (← finish Ψ Δ f g b))
  | .error t => pure (.error (f t))
  | e => pure e
where
  dicts ts es ps := do
    let ds ← (ps.map (psub (tyAt ts) (effAt es))).mapM (resolve S Ψ)
    pure (ds.foldr ADict.cons ADict.nil)

/-! ## All of it -/

def inferBody (σ : Scheme) (args : List String) (body : Src) : Except String ATm := do
  if args.length != σ.ps.toList.length then throw "wrong number of parameters"
  let vs := (args.zip σ.ps.toList).map fun (x, v, t) => Var.mk x v (some t)
  let (b, _) ← (expr S D { vars := vs } (some σ.r) body).run 0
  let (a, s) ← ((do
    let (t, a) ← infer S D (σ.ps.toList.map (·.2)) σ.ε b
    unify t σ.r
    kinds S σ.caps
    pure a) : I _).run { rigid := (List.range 32).flatMap fun a => (List.range (S.datas.length / 2)).filterMap fun d => if σ.caps a (.kind d) then some (a, d) else none }
  let sol := solve s.within []
  let eff (e : Eff) : Eff := norm (e.flatMap fun | .var x => if x ≥ meta0 then (sol.lookup x).getD [] else [.var x] | x => [x])
  let ty (t : Ty) : Ty := (zonk s.sub t).sub (fun x => if x ≥ meta0 then .int else .var x) (fun x => eff [.var x])
  finish S D σ.preds σ.caps ty eff a

/-- Puts in which parameters each top level may keep. -/
def ATm.mark (f : Nat → List Bool) : ATm → ATm
  | .call k g ts es ds _ xs => .call k g ts es ds (f g) xs
  | .lam k p e r m b => .lam k p e r m (b.mark f)
  | .locl k p e r m b c => .locl k p e r m (b.mark f) (c.mark f)
  | .group l k sig m fs c => .group l k sig m (fun i => (fs i).mark f) (c.mark f)
  | .case o d r i p q a b => .case o d r i p q (a.mark f) (b.mark f)
  | .each d r i p q a b a' b' => .each d r i p q (a.mark f) (b.mark f) (a'.mark f) (b'.mark f)
  | .ifz i a b => .ifz i (a.mark f) (b.mark f)
  | .lett l t a b => .lett l t (a.mark f) (b.mark f)
  | .arena b => .arena (b.mark f)
  | .lend i b => .lend i (b.mark f)
  | e => e

/-- Which those are: the fewest, starting from none, or no marks if that can't be seen. Functions that call each other need a few turns. -/
partial def keeps (globs : List (AScheme × ATm)) (ms : List (List Bool)) : List (List Bool) :=
  let ms' := globs.map fun (σ, b) =>
    let b := (b.mark fun g => ms.getD g []).erase
    if clean 0 (fun _ => true) b then (List.range σ.ps.toList.length).map fun i => !clean 0 (· != i) b else []
  if ms' == ms then ms else keeps globs ms'

inductive Verdict | accepted | untyped (why : String) | refused (who : List String)
  deriving Repr, BEq

def SMethod.scheme (m : SMethod) : AScheme := ⟨m.any, m.caps, m.preds, m.ps, m.ε, m.r⟩
def SInst.name (I : SInst) : String := s!"{(S.classes[I.cls]?.map (·.name)).getD "?"} {I.for}"

def compile : Except String AProg := do
  let S := S.expand
  let D := dataOf (declare S.datas)
  let named {α : Type} (x : String) : Except String α → Except String α | .error e => .error s!"{x}: {e}" | r => r
  let sigs (Fs : List SFun) : Except String (List (AScheme × ATm)) := Fs.mapM fun F => do
    let σ : AScheme := ⟨F.any, F.caps, F.preds, F.ps, F.ε, F.r⟩
    pure (σ, ← named F.name (inferBody S D σ.erase F.args F.body))
  let globs ← sigs S.funs
  let tops ← sigs S.tops
  let insts ← S.insts.mapM fun I => do
    let I' : AInst := ⟨I.cls, I.any, I.caps, I.preds, I.head, [], []⟩
    let ms := (S.classes[I.cls]?.map (·.methods)).getD []
    let supers ← named (I.name S) (((S.classes[I.cls]?.map (·.supers)).getD []).mapM fun c => resolve S I.preds (c, I.head))
    if ms.length != I.methods.length then throw s!"{I.name S}: not the class's methods"
    let body ← (ms.zip I.methods).mapM fun (m, args, b) => named (I.name S) (inferBody S D (I'.erase.method m.scheme.erase) args b)
    pure { I' with body, supers }
  let ms := keeps globs (globs.map fun (σ, _) => σ.ps.toList.map fun _ => false)
  let put := ATm.mark fun g => ms.getD g []
  let globs := globs.map fun (σ, b) => (σ, put b)
  let tops := tops.map fun (σ, b) => (σ, put b)
  let insts := insts.map fun I => { I with body := I.body.map put }
  pure ⟨globs, S.classes.map fun C => ⟨C.any, C.supers, C.scaps, C.methods.map SMethod.scheme⟩, insts, tops⟩

def verdict : Verdict :=
  match compile S with
  | .error e => .untyped e
  | .ok A =>
    let S := S.expand
    let ds := declare S.datas
    let D := dataOf ds
    if accepts ds A then .accepted else .refused (
      ((S.funs.zip A.globs).filter fun (_, σ, b) => !sigB D A σ.erase b).map (·.1.name) ++
      ((S.tops.zip A.tops).filter fun (_, σ, b) => !topB D A σ b).map (·.1.name) ++
      ((S.insts.zip A.insts).filter fun (_, I) => !instB D A I).map (·.1.name S)).eraseDups

/-- What running it does, whether it's accepted or not. -/
def runMain (main : String) : String :=
  match compile S with
  | .error e => e
  | .ok A => match (S.funs.zip A.globs).find? (·.1.name == main) with
    | none => "no main"
    | some (_, _, b) => match eval (progOf A) 2000 .start 0 [] .nil .nil b.erase with
      | .timeout => "timeout"
      | .fault => "fault"
      | .abort l => s!"error, said {l.reverse}"
      | .ok s v =>
        let held := (List.range s.fresh).filter (s.heap · != 0)
        let r := match v with | .int z => s!"{z}" | v => (repr v).pretty
        s!"{r}, said {s.log.reverse}, holds {held.length}"
end

end Core

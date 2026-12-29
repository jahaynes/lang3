/-
  Hindley-Milner inference, from terms with names and no types to what the checker takes.
  Nothing is proved of this, and nothing has to be: if it's wrong, the checker
  refuses what it gives.

  What has to be written: a type for each top level, `view` on a lambda's parameter, and
  `loc` on a lambda that captures a view.
-/
import Check
namespace Core

inductive Src
  | v (x : String) | n (z : Int) | add (a b : Src) | say (e : Src)
  | call (k : Option String) (f : Src) (xs : List Src)
  | lam (loc : Bool) (ps : List (Bool × String)) (b : Src)
  | con (c : String) (xs : List Src)
  | case (e : Src) (c : String) (xs : List String) (t : Src) (c' : String) (ys : List String) (f : Src)
  | ifz (e t f : Src) | lett (x : String) (e b : Src)
  | arena (a : String) (b : Src) | lend (x : String) (b : Src)
  | drop (x : String) | copy (e : Src) | error
  deriving Inhabited

/-- `effs` has one for each argument, and says which are effects. `finish` is a linear type that can't be dropped. -/
structure SData where
  effs : List Bool := []
  lin : Bool := false
  finish : Bool := false
  c : String
  t : Ty
  c' : String
  f : Ty

structure SFun where
  name : String
  caps : List (Nat × Cap) := []
  ps : Ty
  ε : Eff := []
  r : Ty
  args : List String
  body : Src
  deriving Inhabited

/-! ## Names -/

inductive ITm
  | var (i : Nat) | lit (z : Int) | add (i j : Nat) | say (i : Nat) | glob (g : Nat)
  | lam (ms : List Bool) (mask : List Bool) (b : ITm)
  | locl (ms : List Bool) (mask : List Bool) (b c : ITm)
  | app (k : Option Nat) (f : Nat) (xs : List Nat)
  | con (d : Nat) (tag : Bool) (xs : List Nat)
  | case (own : Bool) (d : Nat) (i n m : Nat) (t f : ITm)
  | ifz (i : Nat) (t f : ITm) | lett (e b : ITm) | arena (b : ITm) | lend (i : Nat) (b : ITm)
  | drop (i : Nat) | copy (i : Nat) | error
  deriving Inhabited

def ITm.uses (x : Nat) : ITm → Bool
  | .var i | .say i | .drop i | .copy i => i == x
  | .add i j => i == x || j == x
  | .lam ms _ b => b.uses (x + ms.length + 1)
  | .locl ms _ b c => b.uses (x + ms.length + 1) || c.uses (x + 1)
  | .app _ f xs => f == x || xs.contains x
  | .con _ _ xs => xs.contains x
  | .case _ _ i n m t f => i == x || t.uses (x + n) || f.uses (x + m)
  | .ifz i t f => i == x || t.uses x || f.uses x
  | .lett e b => e.uses x || b.uses (x + 1)
  | .arena b => b.uses x
  | .lend i b => i == x || b.uses x
  | _ => false

/-- Variables, and whether each is viewed; then arenas. -/
structure Scope where
  vars : List (String × Bool)
  arenas : List String := []

abbrev M := StateT Nat (Except String)
def idx (sc : Scope) (x : String) : M Nat :=
  match sc.vars.findIdx? (·.1 == x) with | some i => pure i | none => throw s!"no {x}"
def fresh : M Nat := do let n ← get; set (n + 1); pure n

section
variable (ds : List SData) (fs : List SFun)

def conOf (c : String) : M (Nat × Bool) :=
  match ds.findIdx? (·.c == c), ds.findIdx? (·.c' == c) with
  | some d, _ => pure (d, true)
  | _, some d => pure (d, false)
  | _, _ => throw s!"no {c}"

mutual
partial def bind (sc : Scope) (x : String) (e : Src) (k : Scope → M ITm) : M ITm := do
  match e with
  | .lam true ps b => do
    let b ← lamBody sc true ps b
    let c ← k { sc with vars := (x, true) :: sc.vars }
    pure (.locl (ps.map (·.1)) ((List.range sc.vars.length).map fun i => b.uses (i + ps.length + 1)) b c)
  | _ => do
    let e ← expr sc e
    let c ← k { sc with vars := (x, false) :: sc.vars }
    pure (.lett e c)

partial def lamBody (sc : Scope) (loc : Bool) (ps : List (Bool × String)) (b : Src) : M ITm :=
  expr { sc with vars := ps.map (fun (v, x) => (x, v)) ++ ("rec", loc) :: sc.vars } b

partial def atom (sc : Scope) (e : Src) (k : Scope → String → M ITm) : M ITm := do
  let temp := do let x := s!"%{← fresh}"; bind sc x e (k · x)
  match e with
  | .v x => if sc.vars.any (·.1 == x) then k sc x else temp
  | _ => temp

partial def atoms (sc : Scope) (es : List Src) (k : Scope → List String → M ITm) : M ITm :=
  match es with
  | [] => k sc []
  | e :: es => atom sc e fun sc x => atoms sc es fun sc xs => k sc (x :: xs)

partial def expr (sc : Scope) : Src → M ITm
  | .v x => match sc.vars.findIdx? (·.1 == x), fs.findIdx? (·.name == x) with
    | some i, _ => pure (.var i)
    | _, some g => pure (.glob g)
    | _, _ => throw s!"no {x}"
  | .n z => pure (.lit z)
  | .add a b => atoms sc [a, b] fun sc xs => do
    match ← xs.mapM (idx sc) with | [i, j] => pure (.add i j) | _ => throw "add"
  | .say e => atom sc e fun sc x => do pure (.say (← idx sc x))
  | .call k f xs => atoms sc (f :: xs) fun sc ys => do
    let k ← match k with
      | none => pure none
      | some a => match sc.arenas.findIdx? (· == a) with | some i => pure (some i) | none => throw s!"no @{a}"
    match ← ys.mapM (idx sc) with | f :: xs => pure (.app k f xs) | _ => throw "call"
  | .lam _ ps b => do
    let b ← lamBody sc false ps b
    pure (.lam (ps.map (·.1)) ((List.range sc.vars.length).map fun i => b.uses (i + ps.length + 1)) b)
  | .con c xs => atoms sc xs fun sc xs => do let (d, t) ← conOf ds c; pure (.con d t (← xs.mapM (idx sc)))
  | .case e c xs t _ ys f => atom sc e fun sc x => do
    let i ← idx sc x
    let v := (sc.vars[i]?.map (·.2)).getD false
    let (d, tag) ← conOf ds c
    let t ← expr { sc with vars := xs.map (·, v) ++ sc.vars } t
    let f ← expr { sc with vars := ys.map (·, v) ++ sc.vars } f
    pure (if tag then .case (!v) d i xs.length ys.length t f else .case (!v) d i ys.length xs.length f t)
  | .ifz e t f => atom sc e fun sc x => do pure (.ifz (← idx sc x) (← expr sc t) (← expr sc f))
  | .lett x e b => bind sc x e fun sc => expr sc b
  | .arena a b => do pure (.arena (← expr { sc with arenas := sc.arenas ++ [a] } b))
  | .lend x b => do pure (.lend (← idx sc x) (← expr { sc with vars := sc.vars.map fun (y, v) => (y, v || y == x) } b))
  | .drop x => do pure (.drop (← idx sc x))
  | .copy e => atom sc e fun sc x => do pure (.copy (← idx sc x))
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

abbrev I := StateT IS (Except String)
def newN : I Nat := do let s ← get; set { s with next := s.next + 1 }; pure s.next
def newT : I Ty := do pure (.var (← newN))
def newE : I Eff := do pure [.var (← newN)]
def leq (a b : Eff) : I Unit := modify fun s => { s with within := (a, b) :: s.within }

partial def zonk (s : List (Nat × Ty)) : Ty → Ty
  | .var a => match s.lookup a with | some t => zonk s t | none => .var a
  | .data d a => .data d (zonk s a)
  | .arr l p e r => .arr l (zonk s p) e (zonk s r)
  | .arg v t r => .arg v (zonk s t) (zonk s r)
  | .earg e r => .earg e (zonk s r)
  | t => t
def now (t : Ty) : I Ty := do pure (zonk (← get).sub t)

def occurs (a : Nat) : Ty → Bool
  | .var b => a == b
  | .data _ t | .earg _ t => occurs a t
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
  | .data d a, .data d' b => if d == d' then unify a b else throw "different data types"
  | .arr l p e r, .arr l' p' e' r' =>
    if l != l' then throw "local, and not" else unify p p'; leq e e'; leq e' e; unify r r'
  | .arg v t r, .arg v' t' r' => if v != v' then throw "view, and not" else unify t t'; unify r r'
  | .earg e r, .earg e' r' => leq e e'; leq e' e; unify r r'
  | a, b => throw s!"{repr a} isn't {repr b}"

/-- What's used can do less than what's wanted. -/
def fits (a b : Ty) : I Unit := do
  match ← now a, ← now b with
  | .arr _ p e r, .arr _ p' e' r' => unify p p'; leq e e'; unify r r'
  | a, b => unify a b

def Ty.toList : Ty → List (Bool × Ty)
  | .arg v t r => (v, t) :: r.toList
  | _ => []

def spine : List (Bool × Ty) → Ty := List.foldr (fun (v, t) r => .arg v t r) .nil

def newArgs (d : Nat) : I Ty :=
  ((ds[d]?.map (·.effs)).getD []).foldrM (fun e r => do if e then pure (.earg (← newE) r) else pure (.arg false (← newT) r)) .nil

def fieldsOf (d : Nat) (tag : Bool) (args : Ty) : Ty :=
  ((ds[d]?.map fun (x : SData) => if tag then x.t else x.f).getD Ty.nil).sub args.nth args.enth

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
  | .add i j => do unify (Γ.getD i .nil) .int; unify (Γ.getD j .nil) .int; pure (.int, .add i j)
  | .say i => do unify (Γ.getD i .nil) .int; leq [.io] ε; pure (.int, .say i)
  | .glob g => do
    let some G := fs[g]? | throw "glob"
    let ts ← (List.range 8).mapM fun _ => newT
    let es ← (List.range 8).mapM fun _ => newE
    let s := Ty.sub (ts.getD · .int) (es.getD · [])
    pure (.arr false (s G.ps) (esub (es.getD · []) G.ε) (s G.r), .glob g ts es)
  | .lam ms m b => do
    let ps := spine (← ms.mapM fun v => do pure (v, ← newT))
    let e ← newE; let r ← newT
    let (r', b) ← infer (ps.toList.map (·.2) ++ .arr false ps e r :: Γ) e b
    unify r' r
    pure (.arr false ps e r, .lam ps e r m b)
  | .locl ms m b c => do
    let ps := spine (← ms.mapM fun v => do pure (v, ← newT))
    let e ← newE; let r ← newT
    let (r', b) ← infer (ps.toList.map (·.2) ++ .arr true ps e r :: Γ) e b
    unify r' r
    let (t, c) ← infer (.arr true ps e r :: Γ) ε c
    pure (t, .locl ps e r m b c)
  | .app k f xs => do
    match ← now (Γ.getD f .int) with
    | .arr _ ps e r => do give Γ xs ps; leq e ε; pure (r, .app k f xs)
    | t => do
      let ps := spine (xs.map fun x => (false, Γ.getD x .int))
      let e ← newE; let r ← newT
      unify t (.arr false ps e r); leq e ε
      pure (r, .app k f xs)
  | .con d tag xs => do
    let args ← newArgs ds d
    give Γ xs (fieldsOf ds d tag args)
    pure (.data d args, .con d ((ds[d]?.map (·.lin)).getD false) tag args xs)
  | .case o d i n m t f => do
    let args ← newArgs ds d
    unify (Γ.getD i .int) (.data d args)
    let a := (fieldsOf ds d true args).toList.map (·.2)
    let b := (fieldsOf ds d false args).toList.map (·.2)
    if a.length != n || b.length != m then throw "wrong number of fields"
    let (r, t) ← infer (a ++ Γ) ε t
    let (r', f) ← infer (b ++ Γ) ε f
    unify r r'
    pure (r, .case o i t f)
  | .ifz i t f => do
    unify (Γ.getD i .nil) .int
    let (r, t) ← infer Γ ε t
    let (r', f) ← infer Γ ε f
    unify r r'
    pure (r, .ifz i t f)
  | .lett e b => do
    let (t, e) ← infer Γ ε e
    let (r, b) ← infer (t :: Γ) ε b
    pure (r, .lett e b)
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

partial def ATm.mapTy (f : Ty → Ty) (g : Eff → Eff) : ATm → ATm
  | .var i t => .var i (f t)
  | .glob i ts es => .glob i (ts.map f) (es.map g)
  | .lam p e r m b => .lam (f p) (g e) (f r) m (b.mapTy f g)
  | .locl p e r m b c => .locl (f p) (g e) (f r) m (b.mapTy f g) (c.mapTy f g)
  | .con d l t a xs => .con d l t (f a) xs
  | .case o i a b => .case o i (a.mapTy f g) (b.mapTy f g)
  | .ifz i a b => .ifz i (a.mapTy f g) (b.mapTy f g)
  | .lett a b => .lett (a.mapTy f g) (b.mapTy f g)
  | .arena b => .arena (b.mapTy f g)
  | .lend i b => .lend i (b.mapTy f g)
  | .error t => .error (f t)
  | e => e

def inferFun (F : SFun) : Except String AGlobal := do
  let vs := (F.args.zip F.ps.toList).map fun (x, v, _) => (x, v)
  let (b, _) ← (expr ds fs { vars := vs } F.body).run 0
  let ((_, a), s) ← ((do
    let (t, a) ← infer ds fs (F.ps.toList.map (·.2)) F.ε b
    unify t F.r
    pure (t, a)) : I _).run {}
  let sol := solve s.within []
  let eff (e : Eff) : Eff := norm (e.flatMap fun | .var x => if x ≥ meta0 then (sol.lookup x).getD [] else [.var x] | x => [x])
  let ty (t : Ty) : Ty := (zonk s.sub t).sub (fun x => if x ≥ meta0 then .int else .var x) (fun x => eff [.var x])
  pure ⟨F.name, F.caps, F.ps, F.ε, F.r, a.mapTy ty eff⟩

/-- The compiler works out each data type's classes: as many as its fields allow. -/
def declare : List Decl :=
  let first := ds.map fun d => Decl.mk d.lin
    (if d.lin then (if d.finish then [.flat] else [.drop, .copy, .flat]) else [.dup, .drop, .copy]) d.t d.f
  let again (xs : List Decl) := xs.map fun d =>
    let can := d.can.filter fun c => has (dataOf xs) c (fun _ _ => true) d.t && has (dataOf xs) c (fun _ _ => true) d.f
    { d with can }
  (List.range (4 * ds.length + 1)).foldl (fun xs _ => again xs) first

inductive Verdict | accepted | untyped (why : String) | refused (who : List String)
  deriving Repr, BEq

def compile : Except String (List AGlobal) := fs.mapM fun F =>
  match inferFun ds fs F with | .ok g => .ok g | .error e => .error s!"{F.name}: {e}"

def verdict : Verdict :=
  match compile ds fs with
  | .error e => .untyped e
  | .ok gs =>
    let D := dataOf (declare ds)
    if accepts (declare ds) gs then .accepted else .refused ((gs.filter fun g => !g.ok D gs).map (·.name))

/-- What running it does, whether it's accepted or not. -/
def runMain (main : String) : String :=
  match compile ds fs with
  | .error e => e
  | .ok gs => match gs.find? (·.name == main) with
    | none => "no main"
    | some G => match eval (progOf gs) 2000 .start 0 [] .nil G.body.erase with
      | .timeout => "timeout"
      | .fault => "fault"
      | .abort l => s!"error, said {l.reverse}"
      | .ok s v =>
        let held := (List.range s.fresh).filter (s.heap · != 0)
        let r := match v with | .int z => s!"{z}" | v => (repr v).pretty
        s!"{r}, said {s.log.reverse}, holds {held.length}"
end

end Core

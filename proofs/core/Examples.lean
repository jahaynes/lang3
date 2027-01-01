/-
  The feature matrix's examples, and others, through inference and the checker. Each
  `#guard` fails the build if its answer changes. Those that are refused are also run
  without the checker where that shows what it saved us from.
-/
import Infer
namespace Core.Examples

/-! ## Writing types and terms -/

abbrev a : Ty := .var 0
abbrev b : Ty := .var 1
abbrev c : Ty := .var 2
abbrev e : Eff := [.var 0]
abbrev IO : Eff := [.io]
/-- A list of types: `o` for owned, `w` for viewed. -/
def o (t : Ty) (r : Ty := .nil) : Ty := .arg false t r
def w (t : Ty) (r : Ty := .nil) : Ty := .arg true t r
def fn (ps : Ty) (r : Ty) (ε : Eff := []) : Ty := .arr false ps ε r
/-- One that may have views in it, so it's always a `w`. -/
def lfn (ps : Ty) (r : Ty) (ε : Eff := []) : Ty := .arr true ps ε r

/-- A type constructor's argument: `f # a`. -/
infixl:65 " # " => Ty.app
def ListC : Ty := .con 0
def MaybeC : Ty := .con 1
def PairC : Ty := .con 2
def LListC : Ty := .con 5
def List' (t : Ty) : Ty := ListC # t
def Maybe (t : Ty) : Ty := MaybeC # t
def Pair (s t : Ty) : Ty := PairC # s # t
def File : Ty := .con 3
def Buf : Ty := .con 4
def LList (t : Ty) : Ty := LListC # t
def Gen (ε : Eff) (t : Ty) : Ty := .eapp (.con 6) ε # t
def Cell : Ty := .con 7
def Bytes : Ty := .con 9

def datas : List SData := [
  { effs := [false], c := "Nil", t := .nil, c' := "Cons", f := o a (o (List' a)) },
  { effs := [false], c := "Nothing", t := .nil, c' := "Just", f := o a },
  { effs := [false, false], c := "Pair", t := o a (o b), c' := "NoPair", f := .nil },
  -- linear, and has to be closed
  { lin := true, finish := true, c := "File", t := o .int, c' := "NoFile", f := .nil },
  -- linear, with ordinary memory in it
  { lin := true, c := "Buf", t := o (List' .int), c' := "NoBuf", f := .nil },
  -- a linear list, whose cells are freed one by one
  { effs := [false], lin := true, c := "LNil", t := .nil, c' := "LCons", f := o a (o (LList a)) },
  -- a data type with an effect: Gen e a = Gen (Int ->e a)
  { effs := [true, false], c := "Gen", t := o (fn (o .int) a e), c' := "NoGen", f := .nil },
  -- linear, with nothing ordinary in it
  { lin := true, c := "Cell", t := o .int, c' := "NoCell", f := .nil },
  -- a tree, that has itself inside a list
  { effs := [false], c := "Node", t := o a (o (List' (.con 8 # a))), c' := "Leaf", f := .nil },
  -- `Bytes`, as far as memory goes: one object, with nothing in it that's anywhere else
  { c := "Bytes", t := o .int, c' := "NoBytes", f := .nil }]

/-- `linear T`. Of `linear List Int`, it's the list that's linear, and not what it's of. -/
def lin : Ty → Ty
  | .con d => .con (d + datas.length)
  | .app f t => .app (lin f) t
  | .eapp f e => .eapp (lin f) e
  | t => t

def v := Src.v
instance : Coe String Src := ⟨.v⟩
instance : OfNat Src n := ⟨.n n⟩
def call (f : String) (xs : List Src) : Src := .call none f xs
def callAt (k f : String) (xs : List Src) : Src := .call (some k) f xs
def nil : Src := .con "Nil" []
def cons (x y : Src) : Src := .con "Cons" [x, y]
def list (xs : List Int) : Src := xs.foldr (fun x r => cons (.n x) r) nil
/-- With its marks left out: they come from what it's given to. -/
def lam (xs : List String) (t : Src) : Src := .lam none (xs.map (none, ·)) t
def openList (s : Src) (n : Src) (x xt : String) (t : Src) : Src := .case .open s "Nil" [] n "Cons" [x, xt] t
def viewList (s : Src) (n : Src) (x xt : String) (t : Src) : Src := .case .view s "Nil" [] n "Cons" [x, xt] t
def seq (xs : List Src) (r : Src) : Src := xs.foldr (fun x r => .lett "_" x r) r

/-! ## A small library -/

def lib : List SFun := [
  { name := "foldl", ps := o (fn (o b (o a)) b e) (o b (o (List' a))), ε := e, r := b, args := ["f", "z", "xs"],
    body := viewList "xs" "z" "x" "xt" (call "foldl" ["f", call "f" ["z", "x"], "xt"]) },
  { name := "revOnto", ps := o (List' a) (o (List' a)), r := List' a, args := ["xs", "ys"],
    body := viewList "xs" "ys" "x" "xt" (call "revOnto" ["xt", cons "x" "ys"]) },
  { name := "reverse", ps := o (List' a), r := List' a, args := ["xs"], body := call "revOnto" ["xs", nil] },
  { name := "map", ps := o (fn (o a) b e) (o (List' a)), ε := e, r := List' b, args := ["f", "xs"],
    body := viewList "xs" nil "x" "xt" (cons (call "f" ["x"]) (call "map" ["f", "xt"])) },
  { name := "filter", ps := o (fn (w a) .int e) (o (List' a)), ε := e, r := List' a, args := ["f", "xs"],
    body := viewList "xs" nil "x" "xt"
      (.ifz (call "f" ["x"]) (call "filter" ["f", "xt"]) (cons "x" (call "filter" ["f", "xt"]))) },
  { name := "swap", any := [0, 1], ps := o a (o b), r := lin (Pair b a), args := ["x", "y"], body := .con "Pair" ["y", "x"] },
  { name := "length", ps := w (List' a), r := .int, args := ["xs"],
    body := viewList "xs" 0 "x" "xt" (.arith false 1 (call "length" ["xt"])) },
  { name := "first", ps := w (List' a), r := Maybe a, args := ["xs"],
    body := viewList "xs" (.con "Nothing" []) "x" "xt" (.con "Just" ["x"]) },
  -- files
  { name := "open", ps := o .int, ε := IO, r := File, args := ["path"], body := .lett "_" (.say "path") (.con "File" ["path"]) },
  { name := "size", ps := w File, ε := IO, r := .int, args := ["h"],
    body := .case .view "h" "File" ["n"] (.lett "_" (.say 100) "n") "NoFile" [] 0 },
  { name := "close", ps := o File, ε := IO, r := .int, args := ["h"],
    body := .case .open "h" "File" ["n"] (.say (.n (-1))) "NoFile" [] 0 },
  { name := "bracket", any := [0], ps := o (fn .nil a e) (o (fn (o a) .int e) (w (lfn (w a) b e))), ε := e, r := b, args := ["open", "close", "use"],
    body := .lett "h" (call "open" []) (.lett "x" (call "use" ["h"]) (.lett "_" (call "close" ["h"]) "x")) },
  -- linear lists
  { name := "fromList", ps := o (List' a), r := LList a, args := ["xs"],
    body := viewList "xs" (.con "LNil" []) "x" "xt" (.con "LCons" ["x", call "fromList" ["xt"]]) },
  { name := "lsum", ps := w (LList .int), r := .int, args := ["xs"],
    body := .case .view "xs" "LNil" [] 0 "LCons" ["x", "xt"] (.arith false "x" (call "lsum" ["xt"])) } ]

/-! Classes, and some instances. `Eq a` and `Functor f` in a signature are `eq a` and
    `functor f` here. -/

def eq (t : Ty) : Pred := (0, t)
def functor (f : Ty) : Pred := (1, f)
def monoid (t : Ty) : Pred := (2, t)
def ord (t : Ty) : Pred := (3, t)
def num (t : Ty) : Pred := (4, t)
def chain (f : Ty) : Pred := (5, f)

def classes : List SClass := [
  -- It views what it compares, so there can be one for something linear. 0 is that they're the same.
  { name := "Eq", any := true, methods := [{ name := "eq", ps := w a (w a), r := .int }] },
  -- fmap : (a ->e b) -> f a ->e f b
  { name := "Functor", methods := [{ name := "fmap", ps := o (fn (o b) c e) (o (a # b)), ε := e, r := a # c }] },
  { name := "Monoid", methods := [{ name := "empty", ps := .nil, r := a }, { name := "append", ps := o a (o a), r := a }] },
  -- class Eq a => Ord a. 0 is that the first is less.
  { name := "Ord", any := true, supers := [0], methods := [{ name := "lt", ps := w a (w a), r := .int }] },
  -- class Eq a => Num a. It doesn't say Any, so a number can be used twice.
  { name := "Num", supers := [0], methods := [{ name := "plus", ps := o a (o a), r := a }] },
  -- class Functor f => Chain f, with chain : f a -> (a ->e f b) ->e f b
  { name := "Chain", supers := [1], methods := [{ name := "chain", ps := o (a # b) (o (fn (o b) (a # c) e)), ε := e, r := a # c }] },
  -- class Any f => LFunctor f, with lmap : (Any a, Any b) => (a ->e b, f a) ->e f b
  { name := "LFunctor", any := true, methods := [{ name := "lmap", any := [1, 2], ps := o (fn (o b) c e) (o (a # b)), ε := e, r := a # c }] },
  -- class (Any f, LFunctor f) => LChain f
  { name := "LChain", any := true, supers := [6], methods := [{ name := "lchain", any := [1, 2], ps := o (a # b) (o (fn (o b) (a # c) e)), ε := e, r := a # c }] }]

/-- Both of these lists, or neither, and so on along them. -/
def eqLists (nil cons : String) : List String × Src := (["xs", "ys"],
  .case .view "xs" nil [] (.case .view "ys" nil [] 0 cons ["_y", "_yt"] 1)
    cons ["x", "xt"] (.case .view "ys" nil [] 1 cons ["y", "yt"] (.ifz (call "eq" ["x", "y"]) (call "eq" ["xt", "yt"]) 1)))

/-- As words are ordered. It asks for `Ord a`, and uses the `Eq a` that comes with it. -/
def ltLists (nil cons : String) : List String × Src := (["xs", "ys"],
  .case .view "xs" nil [] (.case .view "ys" nil [] 1 cons ["_y", "_yt"] 0)
    cons ["x", "xt"] (.case .view "ys" nil [] 1 cons ["y", "yt"]
      (.ifz (call "lt" ["x", "y"]) 0 (.ifz (call "eq" ["x", "y"]) (call "lt" ["xt", "yt"]) 1))))

/-- None of these have marks: they're the class's. -/
def insts : List SInst := [
  { cls := 0, «for» := "Int", head := .int, methods := [(["x", "y"], .arith true "x" "y")] },
  { cls := 0, «for» := "List", preds := [eq a], head := List' a, methods := [eqLists "Nil" "Cons"] },
  { cls := 0, «for» := "LList", preds := [eq a], head := LList a, methods := [eqLists "LNil" "LCons"] },
  { cls := 1, «for» := "List", head := ListC, methods := [(["f", "xs"], call "map" ["f", "xs"])] },
  { cls := 1, «for» := "Maybe", head := MaybeC, methods := [(["f", "m"],
      .case .view "m" "Nothing" [] (.con "Nothing" []) "Just" ["x"] (.con "Just" [call "f" ["x"]]))] },
  -- of one of its two arguments
  { cls := 1, «for» := "Pair", head := PairC # a, methods := [(["f", "p"],
      .case .view "p" "Pair" ["x", "y"] (.con "Pair" ["x", call "f" ["y"]]) "NoPair" [] (.con "NoPair" []))] },
  -- a linear list: each cell is freed as it's gone through
  { cls := 6, «for» := "LList", head := LListC, methods := [(["f", "xs"],
      .case .open "xs" "LNil" [] (.con "LNil" []) "LCons" ["x", "xt"] (.con "LCons" [call "f" ["x"], call "lmap" ["f", "xt"]]))] },
  { cls := 2, «for» := "Int", head := .int, methods := [([], 0), (["x", "y"], .arith false "x" "y")] },
  { cls := 2, «for» := "List", head := List' a, methods := [([], nil), (["xs", "ys"], call "revOnto" [call "reverse" ["xs"], "ys"])] },
  -- for numbers from 0 up
  { cls := 3, «for» := "Int", head := .int, methods := [(["x", "y"], .ifz "y" 1 (.ifz "x" 0 (call "lt" [.arith true "x" 1, .arith true "y" 1])))] },
  { cls := 3, «for» := "List", preds := [ord a], head := List' a, methods := [ltLists "Nil" "Cons"] },
  { cls := 3, «for» := "LList", preds := [ord a], head := LList a, methods := [ltLists "LNil" "LCons"] },
  { cls := 4, «for» := "Int", head := .int, methods := [(["x", "y"], .arith false "x" "y")] },
  { cls := 5, «for» := "Maybe", head := MaybeC, methods := [(["m", "f"],
      .case .view "m" "Nothing" [] (.con "Nothing" []) "Just" ["x"] (call "f" ["x"]))] }]

def main (t : Src) (r : Ty := .int) (ε : Eff := IO) : SFun := { name := "main", ps := .nil, ε, r, args := [], body := t }

def source (fs : List SFun) (is : List SInst) : Source := { datas, classes, insts := insts ++ is, funs := lib ++ fs }
def ok (fs : List SFun) (is : List SInst := []) : Bool := verdict (source fs is) == .accepted
/-- The checker refuses it, and it's this function, or this instance, that it refuses. -/
def refused (who : String) (fs : List SFun) (is : List SInst := []) : Bool := verdict (source fs is) == .refused [who]
/-- Inference does. -/
def untyped (fs : List SFun) (is : List SInst := []) : Bool := match verdict (source fs is) with | .untyped _ => true | _ => false
def runs (fs : List SFun) (is : List SInst := []) : String := runMain (source fs is) "main"

#guard ok []

/-! ## Arenas -/

def add : Src := lam ["x", "y"] (.arith false "x" "y")
def total : SFun := {
  name := "total", ps := o (List' .int), r := .int, args := ["xs"],
  body := .arena "tmp" (call "foldl" [add, 0, callAt "tmp" "reverse" ["xs"]]) }
def reversed : SFun := {
  name := "reversed", ps := o (List' .int), r := List' .int, args := ["xs"],
  body := .arena "tmp" (.copy (callAt "tmp" "reverse" ["xs"])) }
#guard ok [total, reversed, main (call "total" [call "reversed" [list [1, 2, 3]]])]
#guard runs [total, reversed, main (call "total" [call "reversed" [list [1, 2, 3]]])] == "6, said [], holds 0"

/-- A block in a generic function. It has to ask for Copy. That `a` has Dup goes without saying, as it's in a plain list. -/
def gen : SFun := {
  name := "gen", caps := [(0, .copy), (0, .dup)], ps := o (List' a), r := List' a, args := ["xs"],
  body := .arena "tmp" (.copy (callAt "tmp" "reverse" ["xs"])) }
#guard ok [gen]
#guard ok [{ gen with caps := [(0, .copy)] }]
#guard refused "gen" [{ gen with caps := [(0, .dup)] }]

/-- A closure can use an arena that it's in. -/
def inside : SFun := main (.arena "tmp" (call "foldl" [lam ["z", "x"] (.arith false "z" (call "length" [callAt "tmp" "reverse" [cons "x" nil]])), 0, list [5, 6]]))
#guard ok [inside]
#guard runs [inside] == "2, said [], holds 0"

def leak : SFun := { reversed with name := "leak", body := .arena "tmp" (callAt "tmp" "reverse" ["xs"]) }
#guard refused "leak" [leak]
#guard runs [leak, main (call "length" [call "leak" [list [1, 2]]])] == "fault"
/-- Hidden in something else, in a function, or in something linear. -/
def hidden : SFun := { leak with name := "hidden", r := Maybe (List' .int), body := .arena "tmp" (.con "Just" [callAt "tmp" "reverse" ["xs"]]) }
def hiddenFn : SFun := { leak with name := "hiddenFn", r := fn (o .int) .int, body := .arena "tmp" (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (lam ["k"] (.arith false "k" (call "length" ["ys"])))) }
def hiddenLin : SFun := { leak with name := "hiddenLin", r := Buf, body := .arena "tmp" (.con "Buf" [callAt "tmp" "reverse" ["xs"]]) }
#guard refused "hidden" [hidden]
#guard refused "hiddenFn" [hiddenFn]
#guard runs [hiddenFn, main (.lett "g" (call "hiddenFn" [list [1]]) (call "g" [1]))] == "fault"
#guard refused "hiddenLin" [hiddenLin]
/-- Something linear with nothing ordinary in it can leave. -/
def cellOut : SFun := main (.lett "c" (.arena "tmp" (.con "Cell" [call "length" [callAt "tmp" "reverse" [list [1, 2]]]])) (.case .open "c" "Cell" ["n"] "n" "NoCell" [] 0))
#guard ok [cellOut]
#guard runs [cellOut] == "2, said [], holds 0"
/-- What was there before the block can leave it, and so can what a call gives, if it was
    given nothing from the block. Neither needs a copy, so this does for any type. -/
def passes (e : Src) : SFun := {
  name := "passes", ps := o (List' a), r := List' a, args := ["xs"],
  body := .arena "tmp" (.lett "n" (call "length" [callAt "tmp" "reverse" [list [1, 2]]]) (.ifz "n" (.con "Nil" []) e)) }
#guard ok [passes "xs"]
def passes' (e : Src) : SFun := { passes e with name := "passes'", body := .arena "tmp" (.lett "n" (call "length" [callAt "tmp" "reverse" [list [1, 2]]]) e) }
#guard ok [passes' "xs"]
#guard ok [passes' (call "reverse" ["xs"])]
#guard refused "passes'" [passes' (callAt "tmp" "reverse" ["xs"])]
#guard refused "passes'" [passes' (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (call "reverse" ["ys"]))]
/-- A function can leave a block if what it captures can, and it doesn't name the block's arena. -/
def fnOut (body : Src) : SFun := {
  name := "fnOut", ps := o (List' .int), r := fn (o .int) .int, args := ["xs"], body := .arena "tmp" body }
def useFn : SFun := main (.lett "f" (call "fnOut" [list [1, 2]]) (call "f" [5]))
def addLen (ys : Src) : Src := lam ["k"] (.arith false "k" (call "length" [ys]))
#guard ok [fnOut (lam ["k"] "k"), useFn]
#guard ok [fnOut (addLen "xs"), useFn]
#guard runs [fnOut (addLen "xs"), useFn] == "7, said [], holds 0"
#guard ok [fnOut (.lett "ys" (call "reverse" ["xs"]) (addLen "ys")), useFn]
#guard ok [fnOut (.lett "f" (addLen "xs") (lam ["k"] (call "f" ["k"]))), useFn]
#guard refused "fnOut" [fnOut (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (addLen "ys")), useFn]
#guard runs [fnOut (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (addLen "ys")), useFn] == "fault"
-- What it was made with was a function, that captures something in the arena.
#guard refused "fnOut" [fnOut (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (.lett "f" (addLen "ys") (lam ["k"] (call "f" ["k"])))), useFn]
-- It captures nothing of the arena's, but it uses the arena when it's called.
#guard refused "fnOut" [fnOut (lam ["k"] (.arith false "k" (call "length" [callAt "tmp" "reverse" [list [3]]]))), useFn]
#guard runs [fnOut (lam ["k"] (.arith false "k" (call "length" [callAt "tmp" "reverse" [list [3]]]))), useFn] == "fault"
#guard refused "fnOut" [fnOut (lam ["k"] (.lett "g" (lam [] (call "length" [callAt "tmp" "reverse" [list [3]]])) (call "g" []))), useFn]
-- An arena of its own makes no difference, even one of the same name.
#guard ok [fnOut (lam ["k"] (.arena "tmp" (.arith false "k" (call "length" [callAt "tmp" "reverse" [list [3]]])))), useFn]
#guard runs [fnOut (lam ["k"] (.arena "tmp" (.arith false "k" (call "length" [callAt "tmp" "reverse" [list [3]]])))), useFn] == "6, said [], holds 0"
/-- It can leave the inner block and not the outer one. So can what's made by a call in the outer one. -/
def twoBlocks (r : Src) : SFun := main (.arena "a" (.lett "f" (.arena "b" r) (call "f" [5])))
#guard ok [twoBlocks (addLen (callAt "a" "reverse" [list [1, 2]]))]
#guard runs [twoBlocks (addLen (callAt "a" "reverse" [list [1, 2]]))] == "7, said [], holds 0"
#guard refused "main" [twoBlocks (addLen (callAt "b" "reverse" [list [1, 2]]))]
def innerOut (k : String) : SFun := main (.arena "a" (.lett "xs" (list [1, 2]) (call "length" [.arena "b" (callAt k "reverse" ["xs"])])))
#guard ok [innerOut "a"]
#guard runs [innerOut "a"] == "2, said [], holds 0"
#guard refused "main" [innerOut "b"]
#guard runs [innerOut "b"] == "fault"
/-- A local function's answer can leave too, if the function could. -/
def localOut (ys : Src) : SFun := { leak with
  name := "localOut", body := .arena "tmp" (.lett "ys" ys (.lett "f" (.lam true [(none, "z")] (cons "z" "ys")) (call "f" [1]))) }
#guard ok [localOut "xs"]
#guard refused "localOut" [localOut (callAt "tmp" "reverse" ["xs"])]
#guard runs [localOut (callAt "tmp" "reverse" ["xs"]), main (call "length" [call "localOut" [list [1, 2]]])] == "fault"
/-- A function made by a call is where the call was. -/
def add2 : SFun := { name := "add2", ps := o .int, r := fn (o .int) .int, args := ["n"], body := lam ["k"] (.arith false "k" "n") }
#guard ok [add2, fnOut (call "add2" [3]), useFn]
#guard runs [add2, fnOut (call "add2" [3]), useFn] == "8, said [], holds 0"
#guard refused "fnOut" [add2, fnOut (callAt "tmp" "add2" [3]), useFn]
#guard runs [add2, fnOut (callAt "tmp" "add2" [3]), useFn] == "fault"
/-- An Int that was in something in the arena isn't in the arena itself. -/
def headOut (t : Src) : SFun := fnOut (viewList (callAt "tmp" "reverse" ["xs"]) (lam ["k"] "k") "x" "_xt" t)
#guard ok [headOut (lam ["k"] (.arith false "k" "x")), useFn]
#guard runs [headOut (lam ["k"] (.arith false "k" "x")), useFn] == "7, said [], holds 0"
-- The rest of the list is.
#guard refused "fnOut" [headOut (addLen "_xt"), useFn]
#guard runs [headOut (addLen "_xt"), useFn] == "fault"
/-- It goes by each field, at the type that it's matched at. -/
def pairOut (how : How) (t : Src) : SFun := fnOut (.lett "p" (.con "Pair" [call "length" ["xs"], callAt "tmp" "reverse" ["xs"]])
  (.case how "p" "Pair" ["n", "ys"] t "NoPair" [] (lam ["k"] "k")))
#guard ok [pairOut .view (lam ["k"] (.arith false "k" "n")), useFn]
#guard runs [pairOut .view (lam ["k"] (.arith false "k" "n")), useFn] == "7, said [], holds 0"
#guard refused "fnOut" [pairOut .view (addLen "ys"), useFn]
#guard runs [pairOut .view (addLen "ys"), useFn] == "fault"
/-- A match inside a match, and something that isn't a function. -/
def nestedOut (e : Src) : SFun := { leak with
  name := "nestedOut", body := .arena "tmp" (viewList (callAt "tmp" "reverse" ["xs"]) nil "x" "xt" (viewList "xt" nil "y" "_yt" e)) }
#guard ok [nestedOut (cons "x" (cons "y" "xs"))]
#guard runs [nestedOut (cons "x" (cons "y" "xs")), main (call "length" [call "nestedOut" [list [1, 2]]])] == "4, said [], holds 0"
#guard refused "nestedOut" [nestedOut (cons "x" "_yt")]
/-- A type variable's type might be in the arena, whatever classes it has. A copy isn't. -/
def genOut (e : Src) : SFun := {
  name := "genOut", caps := [(0, .copy), (0, .dup)], ps := o (List' a), r := Maybe a, args := ["xs"],
  body := .arena "tmp" (viewList (.copy "xs") (.con "Nothing" []) "x" "_xt" e) }
def genTmp (e : Src) : SFun := { genOut e with body := .arena "tmp" (viewList (callAt "tmp" "copied" ["xs"]) (.con "Nothing" []) "x" "_xt" e) }
def copiedF : SFun := { name := "copied", caps := [(0, .copy), (0, .dup)], ps := o (List' a), r := List' a, args := ["xs"], body := .copy "xs" }
#guard ok [genOut (.con "Just" ["x"])]
#guard refused "genOut" [copiedF, genTmp (.con "Just" ["x"])]
#guard ok [copiedF, genTmp (.con "Just" [.copy "x"])]
#guard runs [copiedF, genTmp (.con "Just" ["x"]), main (.case .view (call "genOut" [cons (list [1, 2]) nil]) "Nothing" [] 0 "Just" ["l"] (call "length" ["l"]))] == "fault"
/-- The same with nothing around it needs no rule at all. -/
def adder (b : Src → Src) : SFun := {
  name := "adder", ps := o .int, r := fn (o .int) .int, args := ["n"], body := b (lam ["k"] (.arith false "k" "n")) }
def adds : SFun := main (.lett "f" (call "adder" [3]) (call "f" [4]))
#guard ok [adder id, adds]
#guard ok [adder (.arena "tmp"), adds]
#guard runs [adder (.arena "tmp"), adds] == "7, said [], holds 0"

/-- Holes that there were in Reach.hs: what a function gives has what it was given in it. -/
def twiceF : SFun := {
  name := "twiceF", ps := o (fn (o .int) (fn (o .int) a)), r := a, args := ["g"], body := .lett "h" (call "g" [1]) (call "h" [1]) }
def oldHole : SFun := {
  name := "oldHole", ps := o (fn (o (List' .int)) a), r := a, args := ["h"],
  body := .arena "tmp" (.lett "xs" (callAt "tmp" "reverse" [list [1]]) (call "twiceF" [lam ["_x"] (lam ["_y"] (call "h" ["xs"]))])) }
#guard refused "oldHole" [twiceF, oldHole]
#guard runs [twiceF, oldHole, main (call "length" [call "oldHole" [lam ["x"] "x"]])] == "fault"

/-! ## Linear types -/

def sizeOf : SFun := {
  name := "sizeOf", ps := o .int, ε := IO, r := .int, args := ["path"],
  body := .lett "file" (call "open" ["path"]) (.lett "n" (call "size" ["file"]) (.lett "_" (call "close" ["file"]) "n")) }
#guard ok [sizeOf, main (call "sizeOf" [7])]
#guard runs [sizeOf, main (call "sizeOf" [7])] == "7, said [7, 100, -1], holds 0"

def leaky : SFun := { sizeOf with name := "leaky", body := .lett "file" (call "open" ["path"]) (call "size" ["file"]) }
#guard refused "leaky" [leaky]
#guard runs [leaky, main (call "leaky" [7])] == "7, said [7, 100], holds 1"
def closedTwice : SFun := main (.lett "f" (call "open" [1]) (seq [call "close" ["f"]] (call "close" ["f"])))
def usedAfter : SFun := main (.lett "f" (call "open" [1]) (seq [call "close" ["f"]] (call "size" ["f"])))
#guard refused "main" [closedTwice]
#guard runs [closedTwice] == "fault"
#guard refused "main" [usedAfter]
#guard runs [usedAfter] == "fault"
/-- Viewed and used up by one call. -/
def both : SFun := {
  name := "both", ps := w File (o File), ε := IO, r := .int, args := ["x", "y"], body := .lett "_" (call "close" ["y"]) (call "size" ["x"]) }
#guard ok [both]
#guard refused "main" [both, main (.lett "f" (call "open" [1]) (call "both" ["f", "f"]))]
#guard runs [both, main (.lett "f" (call "open" [1]) (call "both" ["f", "f"]))] == "fault"
#guard ok [both, main (.lett "f" (call "open" [1]) (.lett "g" (call "open" [2]) (.lett "n" (call "both" ["f", "g"]) (seq [call "close" ["f"]] "n"))))]
/-- Closed on one way through, and not the other, unless that's an error. -/
def oneWay (other : Src) : SFun := main (.lett "f" (call "open" [1]) (.ifz 1 (call "close" ["f"]) other))
#guard refused "main" [oneWay 0]
#guard ok [oneWay .error]
#guard ok [main (.lett "f" (call "open" [1]) (.ifz 1 (seq [call "close" ["f"]] .error) (call "close" ["f"])))]
#guard refused "main" [main (.lett "f" (call "open" [1]) (.drop "f"))]
#guard refused "main" [main (.lett "f" (call "open" [1]) (.lett "g" (.copy "f") (seq [call "close" ["f"]] (call "close" ["g"]))))]
/-- A linear list can be dropped and copied, and each cell is freed once. -/
def lists : SFun := main (.lett "l" (call "fromList" [list [1, 2, 3]]) (.lett "m" (.copy "l") (seq [.drop "l"] (.lett "n" (call "lsum" ["m"]) (seq [.drop "m"] "n")))))
#guard ok [lists]
#guard runs [lists] == "6, said [], holds 0"
-- But not one of files.
#guard refused "main" [main (.lett "l" (.con "LCons" [call "open" [1], .con "LNil" []]) (.drop "l"))]

/-! ## Something linear with something ordinary in it -/

/-- What's in it is in an arena, and the cell that holds it is freed by hand. -/
def buf (t : Src) : SFun := main (.lett "b" (.con "Buf" [list [1, 2]]) t)
def sumBuf (how : How) (x : Src) (t : Src := call "foldl" [add, 0, "xs"]) : Src := .case how x "Buf" ["xs"] t "NoBuf" [] 0
#guard ok [buf (sumBuf .open "b")]
#guard runs [buf (sumBuf .open "b")] == "3, said [], holds 0"
#guard ok [buf (.lett "n" (sumBuf .view "b") (seq [.drop "b"] "n"))]
#guard runs [buf (.lett "n" (sumBuf .view "b") (seq [.drop "b"] "n"))] == "3, said [], holds 0"
#guard refused "main" [buf 0]
#guard runs [buf 0] == "0, said [], holds 1"
/-- The ordinary part is still there once the cell isn't, even if it was only viewed. -/
def outlives : SFun := buf (.lett "ys" (sumBuf .view "b" "xs" |> fun | .case h x c xs t c' ys _ => .case h x c xs t c' ys nil | t => t) (seq [.drop "b"] (call "length" ["ys"])))
#guard ok [outlives]
#guard runs [outlives] == "2, said [], holds 0"
/-- It can leave a block if what's in it can. A copy has both parts copied. -/
def bufOut (e : Src) : SFun := { leak with name := "bufOut", r := Buf, body := .arena "tmp" e }
def useBuf : SFun := main (.lett "b" (call "bufOut" [list [1, 2]]) (sumBuf .open "b"))
#guard ok [bufOut (.con "Buf" [call "reverse" ["xs"]]), useBuf]
#guard runs [bufOut (.con "Buf" [call "reverse" ["xs"]]), useBuf] == "3, said [], holds 0"
def copied : Src := .lett "b" (.con "Buf" [callAt "tmp" "reverse" ["xs"]]) (.lett "c" (.copy "b") (seq [.drop "b"] "c"))
#guard ok [bufOut copied, useBuf]
#guard runs [bufOut copied, useBuf] == "3, said [], holds 0"
#guard refused "bufOut" [bufOut (.con "Buf" [callAt "tmp" "reverse" ["xs"]]), useBuf]
#guard runs [bufOut (.con "Buf" [callAt "tmp" "reverse" ["xs"]]), useBuf] == "fault"
/-- The other way around: something ordinary with something linear in it isn't ordinary any more. -/
def holder (t : Src) : SFun := main (.lett "m" (.con "Just" [call "open" [1]]) t)
#guard refused "main" [holder 0]
#guard refused "main" [holder (.lett "p" (.con "Pair" ["m", "m"]) 0)]
#guard ok [holder (.case .open "m" "Nothing" [] 0 "Just" ["f"] (call "close" ["f"]))]

/-! ## open, view and case -/

/-- Something owned is viewed, and is still there afterwards. -/
def looks (how : How) (t : Src := "n") : SFun := main (.lett "f" (call "open" [7]) (.lett "n" (.case how "f" "File" ["n"] t "NoFile" [] 0) (seq [call "close" ["f"]] "n")))
#guard ok [looks .view]
#guard runs [looks .view] == "7, said [7, -1], holds 0"
-- open uses it up.
#guard refused "main" [looks .open]
#guard runs [looks .open] == "fault"
-- While it's being viewed it can't be used up.
#guard refused "main" [looks .view (call "close" ["f"])]
/-- What's viewed can't be opened. -/
def ends (how : How) (ps : Ty) : SFun := {
  name := "ends", ps, r := .int, args := ["xs"], body := .case how "xs" "LNil" [] 0 "LCons" ["_x", "xt"] (.arith false 1 (call "ends" ["xt"])) }
#guard ok [ends .view (w (LList .int))]
#guard refused "ends" [ends .open (w (LList .int))]
-- What's owned can be, and that frees the list.
#guard ok [ends .open (o (LList .int))]
#guard refused "ends" [ends .view (o (LList .int))]
#guard runs [ends .open (o (LList .int)), main (call "ends" [call "fromList" [list [1, 2]]])] == "2, said [], holds 0"
-- What was in it is owned once it's open, so that has to be used up too.
#guard refused "ends" [ends .open (o (LList File))]
/-- What's in a view is a view. -/
def takes (how : How) : SFun := {
  name := "takes", ps := o (LList File), ε := IO, r := .int, args := ["xs"],
  body := .case how "xs" "LNil" [] 0 "LCons" ["x", "xt"] (seq [call "close" ["x"]] (call "takes" ["xt"])) }
#guard ok [takes .open]
#guard refused "takes" [takes .view]
/-- Something ordinary can be viewed, and is still there. It can't be opened, as somebody else might have it. -/
def ordinary (how : How) : SFun := main (.lett "xs" (list [1]) (.arith false (.case how "xs" "Nil" [] 0 "Cons" ["x", "_xt"] "x") (call "length" ["xs"])))
#guard ok [ordinary .view]
#guard refused "main" [ordinary .open]
/-- In a plain list, an `a` is plain too, with nothing said of it. So it can be kept after a view. -/
def heads (how : How) (l : Ty → Ty) : SFun := {
  name := "heads", ps := o (l a) (o (l a)), r := l a, args := ["xs", "ys"],
  body := .case how "xs" "Nil" [] "ys" "Cons" ["x", "xt"] (call "heads" ["xt", cons "x" "ys"]) }
#guard ok [heads .view List']
#guard untyped [heads .open List']

/-! ## Type variables -/

/-- twice : a -> Pair a a. A plain `a` is ordinary, so x can be used twice. -/
def twice : SFun := { name := "twice", ps := o a, r := Pair a a, args := ["x"], body := .con "Pair" ["x", "x"] }
#guard ok [twice, { twice with name := "twiceL", r := lin (Pair a a) }]
/-- twice : Any a => a -> linear Pair a a. It can't be. -/
def twiceAny : SFun := { twice with any := [0], r := lin (Pair a a) }
#guard refused "twice" [twiceAny]
#guard runs [twiceAny, main (.lett "f" (call "open" [1]) (.case .open (call "twice" ["f"]) "Pair" ["x", "y"] (seq [call "close" ["x"]] (call "close" ["y"])) "NoPair" [] 0))] == "fault"

/-- swap : (Any a, Any b) => (a, b) -> linear Pair b a, which is in `lib`. -/
def swapped : SFun := main (.lett "f" (call "open" [7]) (.case .open (call "swap" ["f", 1]) "Pair" ["n", "g"] (seq [call "close" ["g"]] "n") "NoPair" [] 0))
#guard ok [swapped]
#guard runs [swapped] == "1, said [7, -1], holds 0"
-- An ordinary Pair can't hold an `Any a`. A plain one can't be a file.
def swapTo (any : List Nat) (r : Ty) : SFun := { name := "swap2", any, ps := o a (o b), r, args := ["x", "y"], body := .con "Pair" ["y", "x"] }
#guard refused "swap2" [swapTo [0, 1] (Pair b a)]
#guard ok [swapTo [] (Pair b a)]
#guard refused "main" [swapTo [] (lin (Pair b a)), main (.lett "f" (call "open" [7]) (.case .open (call "swap2" ["f", 1]) "Pair" ["n", "g"] (seq [call "close" ["g"]] "n") "NoPair" [] 0))]

/-- filter : (Any a, Drop a) => (view a ->e Bool, linear List a) ->e linear List a -/
def filterL : SFun := {
  name := "filterL", any := [0], caps := [(0, .drop)], ps := o (fn (w a) .int e) (o (lin (List' a))), ε := e, r := lin (List' a), args := ["f", "xs"],
  body := openList "xs" nil "x" "xt"
    (.ifz (call "f" ["x"]) (seq [.drop "x"] (call "filterL" ["f", "xt"])) (cons "x" (call "filterL" ["f", "xt"]))) }
def filtered : SFun := main (.case .open (call "filterL" [lam ["c"] (.case .view "c" "Cell" ["n"] "n" "NoCell" [] 0), cons (.con "Cell" [0]) (cons (.con "Cell" [5]) nil)])
  "Nil" [] 0 "Cons" ["c", "cs"] (seq [.drop "cs"] (.case .open "c" "Cell" ["n"] "n" "NoCell" [] 0)))
#guard ok [filterL, filtered]
#guard runs [filterL, filtered] == "5, said [], holds 0"
-- Each of the two has to be written, and x has to be dropped. Files can't be.
#guard refused "filterL" [{ filterL with caps := [] }]
def keepsNone : Src := openList "xs" nil "x" "xt" (.ifz (call "f" ["x"]) (call "filterL" ["f", "xt"]) (cons "x" (call "filterL" ["f", "xt"])))
#guard refused "filterL" [{ filterL with body := keepsNone }]
-- For an ordinary `a`, neither has to be, and x can be ignored. Then it's not for cells.
#guard ok [{ filterL with any := [], caps := [], body := keepsNone }]
#guard refused "main" [{ filterL with any := [], caps := [], body := keepsNone }, filtered]
#guard refused "main" [filterL, main (.lett "fs" (call "filterL" [lam ["_f"] 1, cons (call "open" [1]) nil]) (.case .open "fs" "Nil" [] 0 "Cons" ["f", "ft"] .error))]

/-- f : (List a, Int) -> Int, that ignores its list. -/
def ignores : SFun := { name := "ignores", ps := o (List' a) (o .int), r := .int, args := ["_xs", "n"], body := "n" }
#guard ok [ignores, main (call "ignores" [list [1, 2], 3])]
#guard runs [ignores, main (call "ignores" [list [1, 2], 3])] == "3, said [], holds 0"
#guard refused "ignores" [{ ignores with any := [0] }]
#guard ok [{ name := "ignore", ps := o a, r := .int, args := ["x"], body := 0 }]
#guard refused "ignore" [{ name := "ignore", any := [0], ps := o a, r := .int, args := ["x"], body := 0 }]
/-- Once on each path. -/
def paths (t f : Src) : SFun := { name := "paths", any := [0], ps := o .int (o a (o a)), r := lin (Pair a a), args := ["n", "x", "y"], body := .ifz "n" t f }
#guard ok [paths (.con "Pair" ["x", "y"]) (.con "Pair" ["y", "x"])]
#guard refused "paths" [paths (.con "Pair" ["x", "y"]) (.con "Pair" ["y", "y"])]

/-- map for Maybe, with a plain a and b. -/
def mapMaybe : SFun := {
  name := "mapMaybe", ps := o (fn (o a) b e) (o (Maybe a)), ε := e, r := Maybe b, args := ["f", "m"],
  body := .case .view "m" "Nothing" [] (.con "Nothing" []) "Just" ["x"] (.con "Just" [call "f" ["x"]]) }
def orZero (m : Src) : Src := .case .view m "Nothing" [] 0 "Just" ["x"] "x"
#guard ok [mapMaybe, main (orZero (call "mapMaybe" [lam ["x"] (.arith false "x" 1), .con "Just" [4]]))]
#guard runs [mapMaybe, main (orZero (call "mapMaybe" [lam ["x"] (.arith false "x" 1), .con "Just" [4]]))] == "5, said [], holds 0"
#guard refused "mapMaybe" [{ mapMaybe with any := [1] }]
#guard refused "mapMaybe" [{ mapMaybe with any := [0] }]

/-! A file can't be in an ordinary Maybe: not directly, -/

def justFile : SFun := { name := "justFile", ps := o .int, ε := IO, r := Maybe File, args := ["p"], body := .con "Just" [call "open" ["p"]] }
#guard refused "justFile" [justFile]
#guard ok [{ justFile with r := lin (Maybe File) }]
-- nor by a map,
#guard refused "justFile" [mapMaybe, { justFile with body := call "mapMaybe" ["open", .con "Just" ["p"]] }]
/-- nor where only the inside of something generic would have one.
    mapTwice : (a ->e b, b ->e c, Maybe a) ->e Maybe c, with a File for b. -/
def mapTwice : SFun := {
  name := "mapTwice", ps := o (fn (o a) b e) (o (fn (o b) c e) (o (Maybe a))), ε := e, r := Maybe c, args := ["f", "g", "m"],
  body := call "mapMaybe" ["g", call "mapMaybe" ["f", "m"]] }
def twiceWith (f g : Src) : SFun := main (orZero (call "mapTwice" [f, g, .con "Just" [4]]))
#guard ok [mapMaybe, mapTwice, twiceWith (lam ["x"] (.arith false "x" 1)) (lam ["x"] (.arith false "x" "x"))]
#guard runs [mapMaybe, mapTwice, twiceWith (lam ["x"] (.arith false "x" 1)) (lam ["x"] (.arith false "x" "x"))] == "10, said [], holds 0"
#guard refused "main" [mapMaybe, mapTwice, twiceWith "open" "close"]
#guard refused "mapTwice" [mapMaybe, { mapTwice with any := [1] }]

/-- `List File` is a type, but there's only an empty one. -/
def noFiles (e : Src) : SFun := { name := "noFiles", ps := .nil, ε := IO, r := List' File, args := [], body := e }
#guard ok [noFiles nil]
#guard refused "noFiles" [noFiles (cons (call "open" [1]) nil)]
-- It isn't Dup, by its type, though nothing's in it. So it can't be ignored, or given to a plain `a`.
#guard refused "main" [noFiles nil, main (.lett "xs" (call "noFiles" []) 0)]
#guard refused "main" [noFiles nil, ignores, main (call "ignores" [call "noFiles" [], 3])]

def dupd : SFun := {
  name := "dupd", caps := [(0, .dup)], ps := o a, r := Pair a a, args := ["x"], body := .con "Pair" ["x", "x"] }
#guard ok [dupd, main (call "dupd" [1]) (Pair .int .int) []]
#guard !ok [dupd, main (.lett "f" (call "open" [1]) (.case .open (call "dupd" ["f"]) "Pair" ["x", "y"] (seq [call "close" ["x"]] (call "close" ["y"])) "NoPair" [] 0))]
/-- Dup extends Drop: with it something can be dropped, or given to what asks for Drop. -/
def dropDup : SFun := {
  name := "dropDup", caps := [(0, .dup)], ps := o a (o (List' a)), r := List' a, args := ["x", "xs"],
  body := .lett "_" (.drop "x") (call "filter" [lam ["y"] 1, "xs"]) }
#guard ok [dropDup]
#guard ok [{ dropDup with caps := [] }]
/-- A plain list can't hold files, so a plain map can't make one of them. -/
def files : SFun := main (call "foldl" [add, 0, call "map" ["close", call "map" ["open", list [1, 2]]]])
#guard refused "main" [files]

/-! ## Effects -/

def pureMap : SFun := {
  name := "pureMap", ps := o (List' .int), r := List' .int, args := ["xs"], body := call "map" [lam ["x"] (.arith false "x" 1), "xs"] }
def noisyMap : SFun := { pureMap with name := "noisyMap", body := call "map" [lam ["x"] (.say "x"), "xs"] }
#guard ok [pureMap]
#guard refused "noisyMap" [noisyMap]
#guard ok [{ noisyMap with ε := IO }]
/-- An effect kept in a data type. -/
def runGen : SFun := {
  name := "runGen", ps := o (Gen e a), ε := e, r := a, args := ["g"], body := .case .view "g" "Gen" ["f"] (call "f" [3]) "NoGen" [] .error }
#guard ok [runGen, main (call "runGen" [.con "Gen" [lam ["x"] (.say "x")]])]
#guard refused "main" [runGen, main (call "runGen" [.con "Gen" [lam ["x"] (.say "x")]]) .int []]
#guard ok [runGen, main (call "runGen" [.con "Gen" [lam ["x"] "x"]]) .int []]

/-! ## Views and closures -/

def escape : SFun := {
  name := "escape", ps := w (LList a), r := LList a, args := ["x"], body := "x" }
#guard refused "escape" [escape]
#guard refused "store" [{ escape with name := "store", r := Maybe (LList a), body := .con "Just" ["x"] }]
-- `view List Int` might be a linear one, so it can't be kept. A plain `List Int` can.
#guard ok [{ escape with ps := o (List' .int), r := List' .int }]
#guard untyped [{ escape with ps := w (List' .int), r := List' .int }]
def later : SFun := {
  name := "later", ps := o File, r := fn .nil .int IO, args := ["file"], body := lam [] (call "close" ["file"]) }
#guard refused "later" [later]

def withFile : SFun := main (call "bracket" [lam [] (call "open" [7]), "close", "size"])
#guard ok [withFile]
#guard runs [withFile] == "7, said [7, 100, -1], holds 0"
/-- Two files at once: the inner function has a view of the outer file. -/
def nested (loc : Option Bool) : SFun := main (call "bracket" [lam [] (call "open" [1]), "close", .lam loc [(true, "src")]
  (call "bracket" [lam [] (call "open" [2]), "close", .lam loc [(true, "dst")] (.arith false (call "size" ["src"]) (call "size" ["dst"]))])])
#guard ok [nested none]
#guard ok [nested true]
#guard runs [nested true] == "3, said [1, 2, 100, 100, -1, -1], holds 0"
#guard refused "main" [nested false]
/-- A block's own file, lent to a function made there. -/
def lent : SFun := main (.lett "f" (call "open" [5]) (.lett "n" (.lend "f" (call "bracket" [lam [] (call "open" [6]), "close", lam ["g"] (call "size" ["f"])]))
  (seq [call "close" ["f"]] "n")))
#guard ok [lent]
#guard runs [lent] == "5, said [5, 6, 100, -1, -1], holds 0"

/-- What brackets give can't have the file in it, -/
def smuggle : SFun := main (.lett "g" (call "bracket" [lam [] (call "open" [1]), "close", lam ["src"] (lam [] (call "size" ["src"]))]) (call "g" []))
#guard refused "main" [smuggle]
#guard runs [smuggle] == "fault"
/-- nor can what's local be given back, whatever it's given to: this is why `Dup` isn't had by local functions. -/
def back : SFun := {
  name := "back", caps := [(0, .dup)], ps := w a, r := a, args := ["x"], body := "x" }
#guard ok [back]
def smuggle2 : SFun := main (.lett "f" (call "open" [1]) (.lett "g" (.lend "f" (.lett "h" (.lam true [] (call "size" ["f"])) (call "back" ["h"]))) (seq [call "close" ["f"]] (call "g" []))))
#guard refused "main" [back, smuggle2]
#guard runs [back, smuggle2] == "fault"
/-- A function that keeps what it's given can't be given a local one. -/
def keep : SFun := {
  name := "keep", ps := o (fn .nil .int IO), r := Maybe (fn .nil .int IO), args := ["f"], body := .con "Just" ["f"] }
#guard ok [keep]
#guard !ok [keep, main (.lett "f" (call "open" [1]) (.lett "g" (.lend "f" (.lett "h" (.lam true [] (call "size" ["f"])) (call "keep" ["h"]))) (seq [call "close" ["f"]] 0)))]

/-! ## Marks on lambdas -/

-- They can be said, and have to agree with what's wanted.
#guard ok [main (call "length" [call "filter" [.lam none [(some true, "x")] "x", list [0, 1]]])]
#guard untyped [main (call "length" [call "filter" [.lam none [(some false, "x")] "x", list [0, 1]]])]
/-- One that's not given to anything has to say so, if it views what it's given, -/
def said (v : Option Bool) : SFun := main (.lett "size2" (.lam none [(v, "h")] (.arith false (call "size" ["h"]) (call "size" ["h"])))
  (.lett "f" (call "open" [4]) (.lett "n" (call "size2" ["f"]) (seq [call "close" ["f"]] "n"))))
#guard ok [said true]
#guard runs [said true] == "8, said [4, 100, 100, -1], holds 0"
#guard refused "main" [said none]
/-- or if it captures a view. -/
def caught (loc : Option Bool) : SFun := main (.lett "f" (call "open" [4]) (.lett "n" (.lend "f" (.lett "g" (.lam loc [] (call "size" ["f"])) (call "g" []))) (seq [call "close" ["f"]] "n")))
#guard ok [caught true]
#guard refused "main" [caught none]
/-- One that's given back has its marks from its own function's type. -/
def sizer : SFun := { name := "sizer", ps := o .int, r := fn (w File) .int IO, args := ["k"], body := lam ["h"] (.arith false "k" (call "size" ["h"])) }
#guard ok [sizer]

/-! ## Classes -/

def same (x y : Src) (t : Src) : SFun := main (.lett "x" x (.lett "y" y t))
#guard runs [main (call "eq" [list [1, 2], list [1, 2]])] == "0, said [], holds 0"
#guard runs [main (call "eq" [list [1, 2], list [1, 3]])] == "1, said [], holds 0"
-- An instance that needs another, and that one another.
#guard ok [main (call "eq" [cons (list [1]) nil, cons (list [1]) nil])]
#guard runs [main (call "eq" [cons (list [1]) nil, cons (list [1]) nil])] == "0, said [], holds 0"
-- Two linear lists are compared, and are still there.
#guard ok [same (call "fromList" [list [1]]) (call "fromList" [list [1]]) (.lett "n" (call "eq" ["x", "y"]) (seq [.drop "x", .drop "y"] "n"))]
#guard refused "main" [same (call "fromList" [list [1]]) (call "fromList" [list [1]]) (call "eq" ["x", "y"])]
-- There isn't one for files, or for a list of them.
#guard untyped [same (cons (call "open" [1]) nil) nil (call "eq" ["x", "y"])]

/-- A function that asks for a class, and calls itself. -/
def elem : SFun := {
  name := "elem", preds := [eq a], ps := w a (w (List' a)), r := .int, args := ["x", "xs"],
  body := viewList "xs" 1 "y" "yt" (.ifz (call "eq" ["x", "y"]) 0 (call "elem" ["x", "yt"])) }
#guard ok [elem, main (call "elem" [list [2], cons (list [1]) (cons (list [2]) nil)])]
#guard runs [elem, main (call "elem" [list [2], cons (list [1]) (cons (list [2]) nil)])] == "0, said [], holds 0"
#guard untyped [{ elem with preds := [] }]

/-- For any functor. b, c and d are all ordinary, even c, that isn't in the type of anything given back. -/
def both2 : SFun := {
  name := "both2", preds := [functor a], ps := o (fn (o b) c e) (o (fn (o c) (.var 3) e) (o (a # b))), ε := e, r := a # .var 3,
  args := ["f", "g", "xs"], body := call "fmap" ["g", call "fmap" ["f", "xs"]] }
def filesIn (xs : Src) (t : Src) : SFun := main (.lett "r" (call "both2" ["open", "close", xs]) t)
#guard ok [both2]
#guard refused "both2" [{ both2 with any := [2] }]
#guard refused "main" [both2, filesIn (list [1, 2]) (call "length" ["r"])]
/-- A method's effect is its caller's. -/
def quiet : SFun := main (.lett "r" (call "fmap" ["open", list [1]]) (.lett "s" (call "fmap" ["close", "r"]) 0)) .int []
#guard refused "main" [quiet]

/-- A generic function with a block of its own asks for the classes of f, and of a. -/
def inBlock (caps : List (Nat × Cap)) : SFun := {
  name := "inBlock", caps, preds := [functor a], ps := o (fn (o b) b) (o (a # b)), r := a # b, args := ["f", "xs"],
  body := .arena "tmp" (.lett "ys" (callAt "tmp" "fmap" ["f", "xs"]) (.lett "zs" (.copy "ys") (seq [.drop "ys"] "zs"))) }
#guard ok [inBlock [(0, .copy), (1, .copy), (0, .drop), (1, .drop)]]
#guard refused "inBlock" [inBlock [(1, .copy), (0, .drop), (1, .drop)]]
#guard refused "inBlock" [inBlock []]

/-- A class with a value in it, and a fold over any of them. -/
def concat : SFun := {
  name := "concat", preds := [monoid a], ps := o (List' a), r := a, args := ["xs"], body := call "foldl" ["append", call "empty" [], "xs"] }
#guard ok [concat, main (call "concat" [list [1, 2, 3]])]
#guard runs [concat, main (call "concat" [list [1, 2, 3]])] == "6, said [], holds 0"
#guard runs [concat, main (call "length" [call "concat" [cons (list [1, 2]) (cons (list [3]) nil)]])] == "3, said [], holds 0"

/-! An instance has to do what the class says, for all that the class says it of. -/

-- It drops what it's given, and the class's type doesn't say that it can be, unless it's plain.
#guard ok [] [{ cls := 1, «for» := "Drops", head := ListC, methods := [(["f", "xs"], nil)] }]
#guard refused "Functor Drops" [] [{ cls := 1, «for» := "Drops", head := .con (0 + datas.length), methods := [(["f", "xs"], nil)] }]
-- It uses up what the class says that it only views.
#guard refused "Eq Closes" [] [{ cls := 0, «for» := "Closes", head := File, methods := [(["x", "y"], seq [call "close" ["x"]] (call "close" ["y"]))] }]
-- It does something that the class doesn't say.
#guard refused "Monoid Says" [] [{ cls := 2, «for» := "Says", head := File, methods := [([], call "open" [1]), (["x", "y"], seq [call "close" ["x"]] "y")] }]
-- Its functor would have to have the effects of both functions, and has only its own.
#guard refused "Functor Gen" [] [{ cls := 1, «for» := "Gen", head := .eapp (.con 6) e, methods := [(["f", "g"],
  .case .view "g" "Gen" ["h"] (.con "Gen" [lam ["x"] (call "f" [call "h" ["x"]])]) "NoGen" [] (.con "NoGen" []))] }]
-- It needs an Eq that it hasn't asked for.
#guard untyped [] [{ cls := 0, «for» := "Maybe", head := Maybe a, methods := [(["x", "y"],
  .case .view "x" "Nothing" [] 1 "Just" ["x"] (.case .view "y" "Nothing" [] 1 "Just" ["y"] (call "eq" ["x", "y"])))] }]

/-! ### Classes that extend others -/

/-- It asks for Ord, and uses the Eq that comes with it. -/
def atLeast : SFun := {
  name := "atLeast", preds := [ord a], ps := w a (w a), r := .int, args := ["x", "y"], body := .ifz (call "eq" ["x", "y"]) 0 (call "lt" ["y", "x"]) }
#guard ok [atLeast]
#guard [(1, 2), (2, 2), (2, 1)].all fun (x, y) =>
  runs [atLeast, main (call "atLeast" [.n x, .n y])] == s!"{if x < y then 1 else 0}, said [], holds 0"
#guard runs [atLeast, main (call "atLeast" [list [1, 3], list [1, 2, 5]])] == "0, said [], holds 0"
#guard untyped [{ atLeast with preds := [eq a] }]

/-- A sort. Nothing is asked for but Ord. -/
def sort : List SFun := [
  { name := "insert", preds := [ord a], ps := o a (o (List' a)), r := List' a, args := ["x", "ys"],
    body := viewList "ys" (cons "x" nil) "y" "yt" (.ifz (call "lt" ["x", "y"]) (cons "x" (cons "y" "yt")) (cons "y" (call "insert" ["x", "yt"]))) },
  { name := "sort", preds := [ord a], ps := o (List' a), r := List' a, args := ["xs"],
    body := viewList "xs" nil "x" "xt" (call "insert" ["x", call "sort" ["xt"]]) }]
def digits : Src := lam ["z", "x"] (.arith false (call "times10" ["z"]) "x")
def times10 : SFun := {
  name := "times10", ps := o .int, r := .int, args := ["x"],
  body := .lett "x2" (.arith false "x" "x") (.lett "x4" (.arith false "x2" "x2") (.arith false (.arith false "x4" "x4") "x2")) }
def sorted : SFun := main (call "foldl" [digits, 0, call "sort" [list [3, 1, 2]]])
#guard ok (times10 :: sort ++ [sorted])
#guard runs (times10 :: sort ++ [sorted]) == "123, said [], holds 0"
/-- A linear list, of linear lists. It only views what it compares, so no copies are made. -/
def linSort : List SFun := let L := fun t => Ty.app (.con (0 + datas.length)) t; [
  { name := "insertL", any := [0], preds := [ord a], ps := o a (o (L a)), r := L a, args := ["x", "ys"],
    body := openList "ys" (cons "x" nil) "y" "yt" (.ifz (call "lt" ["x", "y"]) (cons "x" (cons "y" "yt")) (cons "y" (call "insertL" ["x", "yt"]))) },
  { name := "sortL", any := [0], preds := [ord a], ps := o (L a), r := L a, args := ["xs"],
    body := openList "xs" nil "x" "xt" (call "insertL" ["x", call "sortL" ["xt"]]) },
  { name := "sums", ps := o .int (o (L (LList .int))), r := .int, args := ["z", "xs"],
    body := openList "xs" "z" "l" "xt" (.lett "n" (call "lsum" ["l"]) (seq [.drop "l"] (call "sums" [.arith false (call "times10" ["z"]) "n", "xt"]))) }]
def sortedLin (f : String) : SFun := main (call "sums" [0,
  call f [cons (call "fromList" [list [3]]) (cons (call "fromList" [list [1, 4]]) (cons (call "fromList" [list [1]]) nil))]])
#guard ok (times10 :: linSort ++ [sortedLin "sortL"])
#guard runs (times10 :: linSort ++ [sortedLin "sortL"]) == "153, said [], holds 0"
#guard !ok (times10 :: sort ++ linSort ++ [sortedLin "sort"])

/-- A number can be used twice, as Num doesn't say `Any`. So it's so even of an `Any a` that's a number. -/
def double : SFun := { name := "double", preds := [num a], ps := o a, r := a, args := ["x"], body := call "plus" ["x", "x"] }
#guard ok [double, main (call "double" [4])]
#guard runs [double, main (call "double" [4])] == "8, said [], holds 0"
#guard ok [{ double with any := [0] }]
#guard refused "double" [{ double with any := [0], preds := [ord a], body := .lett "_" "x" "x" }]
#guard untyped [double, main (.lett "f" (call "open" [1]) (call "close" [call "double" ["f"]]))]
/-- One of a class that asks for more, given to one that asks for less, twice over. -/
def viaNum : SFun := { name := "viaNum", preds := [num a], ps := w a (w (List' a)), r := .int, args := ["x", "xs"], body := call "elem" ["x", "xs"] }
#guard ok [elem, viaNum, main (call "viaNum" [2, list [1, 2]])]
#guard runs [elem, viaNum, main (call "viaNum" [2, list [1, 2]])] == "0, said [], holds 0"

/-- Of type constructors: Chain f comes with Functor f. -/
def thenAdd : SFun := {
  name := "thenAdd", preds := [chain a], ps := o (a # .int) (o (fn (o .int) (a # .int) e)), ε := e, r := a # .int, args := ["m", "f"],
  body := call "fmap" [lam ["x"] (.arith false "x" 1), call "chain" ["m", "f"]] }
def chained : SFun := main (.case .view (call "thenAdd" [.con "Just" [4], lam ["x"] (seq [.say "x"] (.con "Just" [.arith false "x" "x"]))]) "Nothing" [] 0 "Just" ["x"] "x")
#guard ok [thenAdd, chained]
#guard runs [thenAdd, chained] == "9, said [4], holds 0"

/-- A method's own type can ask for one too. -/
def withClass (c : List SClass) (fs : List SFun) (is : List SInst) : Verdict :=
  let S := source fs is
  verdict { S with classes := S.classes ++ c }
def countable : SClass := { name := "Count", methods := [{ name := "count", preds := [ord b], ps := w b (w (a # b)), r := .int }] }
#guard withClass [countable] [] [{ cls := 8, «for» := "List", head := ListC, methods := [(["x", "xs"],
  viewList "xs" 0 "y" "yt" (.ifz (call "eq" ["x", "y"]) (.arith false 1 (call "count" ["x", "yt"])) (call "count" ["x", "yt"])))] }] == .accepted

/-! What an instance's class extends, its type has to have. -/

def ordMaybe (preds : List Pred) : SInst := { cls := 3, «for» := "Maybe", preds, head := Maybe a, methods := [(["x", "y"], 1)] }
def eqMaybe (preds : List Pred) : SInst := { cls := 0, «for» := "Maybe", preds, head := Maybe a, methods := [(["x", "y"], 1)] }
-- There's no Eq (Maybe a),
#guard verdict (source [] [ordMaybe [ord a]]) matches .untyped _
-- or there is, but not for as many types,
#guard untyped [] [ordMaybe [], eqMaybe [eq a]]
#guard ok [] [ordMaybe [], eqMaybe []]
-- or for enough. Ord a comes with the Eq a that it needs.
#guard ok [] [ordMaybe [ord a], eqMaybe [eq a]]
#guard ok [] [ordMaybe [ord a], eqMaybe [ord a]]
-- A file can't be a number, as it can't be shared.
#guard refused "Num File" [] [{ cls := 0, «for» := "File", head := File, methods := [(["x", "y"], 1)] },
  { cls := 4, «for» := "File", head := File, methods := [(["x", "y"], seq [call "close" ["x"]] "y")] }]
-- A plain list can be, as what's in it is plain. A linear one can't.
def numList : SInst := { cls := 4, «for» := "List", preds := [eq a], head := List' a, methods := [(["x", "y"], call "revOnto" ["x", "y"])] }
#guard ok [] [numList]
#guard refused "Num LList" [] [{ numList with «for» := "LList", head := LList a, methods := [(["x", "y"], seq [.drop "x"] "y")] }]
/-- Classes that extend each other are no trouble. A type has both or neither. -/
def round : List SClass := [
  { name := "Ping", supers := [9], methods := [{ name := "ping", ps := w a, r := .int }] },
  { name := "Pong", supers := [8], methods := [{ name := "pong", ps := w a, r := .int }] }]
def pingInt : SInst := { cls := 8, «for» := "Int", head := .int, methods := [(["x"], 1)] }
def pongInt : SInst := { cls := 9, «for» := "Int", head := .int, methods := [(["x"], call "ping" ["x"])] }
def usesBoth : SFun := { name := "usesBoth", preds := [(9, a)], ps := w a, r := .int, args := ["x"], body := .arith false (call "ping" ["x"]) (call "pong" ["x"]) }
#guard withClass round [usesBoth, main (call "usesBoth" [1])] [pingInt, pongInt] == .accepted
#guard withClass round [] [pingInt] matches .untyped _

/-! ## `linear`, on any data type -/

/-- sum : linear List Int -> Int. The constructors are the same: the type says which list it is. -/
def sum : SFun := {
  name := "sum", ps := o (lin (List' .int)), r := .int, args := ["xs"], body := openList "xs" 0 "x" "xt" (.arith false "x" (call "sum" ["xt"])) }
def look : SFun := {
  name := "look", ps := w (lin (List' .int)), r := .int, args := ["xs"], body := viewList "xs" 0 "x" "xt" (.arith false "x" (call "look" ["xt"])) }
def withYs (t : Src) : List SFun := [sum, look, main (.lett "ys" (list [1, 2, 3]) t)]
#guard ok (withYs (call "sum" ["ys"]))
#guard runs (withYs (call "sum" ["ys"])) == "6, said [], holds 0"
-- It's moved, so it isn't there afterwards, whatever it's called.
#guard refused "main" (withYs (.lett "n" (call "sum" ["ys"]) (.arith false "n" (call "look" ["ys"]))))
#guard runs (withYs (.lett "n" (call "sum" ["ys"]) (.arith false "n" (call "look" ["ys"])))) == "fault"
#guard refused "main" (withYs (.lett "zs" "ys" (.lett "n" (call "sum" ["ys"]) (.arith false "n" (call "look" ["zs"])))))
#guard ok (withYs (.lett "n" (call "look" ["ys"]) (.arith false "n" (call "sum" ["ys"]))))
#guard runs (withYs (.lett "n" (call "look" ["ys"]) (.arith false "n" (call "sum" ["ys"])))) == "12, said [], holds 0"
#guard refused "main" (withYs (call "look" ["ys"]))
#guard refused "sum" [{ sum with body := openList "xs" 0 "x" "xt" "x" }]
#guard refused "sum" [{ sum with ps := w (lin (List' .int)) }]
#guard untyped [{ sum with ps := o (List' .int) }]
-- One kind of list isn't the other, and a list can't be part one and part the other.
#guard untyped [sum, { sum with name := "sum2", ps := o (List' .int), body := call "sum" ["xs"] }]
#guard untyped [{ sum with name := "part", ps := o (List' .int), r := lin (List' .int), body := cons 1 "xs" }]
-- With nothing to say which it is, it's ordinary.
#guard ok [main (.lett "xs" (list [1]) (.lett "n" (call "length" ["xs"]) "n"))]

/-- Each way between them is a function, that says so. -/
def convert : List SFun := [
  { name := "toLinear", ps := o (List' a), r := lin (List' a), args := ["xs"], body := viewList "xs" nil "x" "xt" (cons "x" (call "toLinear" ["xt"])) },
  { name := "toOrdinary", ps := o (lin (List' a)), r := List' a, args := ["xs"], body := openList "xs" nil "x" "xt" (cons "x" (call "toOrdinary" ["xt"])) }]
#guard ok (convert ++ [main (call "length" [call "toOrdinary" [call "toLinear" [list [1, 2]]]])])
#guard runs (convert ++ [main (call "length" [call "toOrdinary" [call "toLinear" [list [1, 2]]]])]) == "2, said [], holds 0"

/-- A linear list can leave a block without a copy, if what's in it can. -/
def linOut (t : Ty) (e : Src) : SFun := { name := "linOut", ps := o (List' .int), r := lin (List' t), args := ["xs"], body := .arena "tmp" e }
#guard ok (convert ++ [linOut .int (call "toLinear" [callAt "tmp" "reverse" ["xs"]])])
#guard ok (convert ++ [linOut .int (callAt "tmp" "toLinear" [callAt "tmp" "reverse" ["xs"]])])
#guard refused "linOut" (convert ++ [linOut (List' .int) (cons (callAt "tmp" "reverse" ["xs"]) nil)])

/-- What it's of goes by its own type: ordinary things are left where they are, linear ones are
    freed by a drop, and files have to be closed. -/
def of (x : Src) (t : Src) : List SFun := [sum, main (.lett "l" (cons x nil) t)]
def LL (t : Ty) : SFun := { name := "asLin", ps := o (lin (List' t)), r := lin (List' t), args := ["l"], body := "l" }
#guard ok (LL (List' .int) :: of (list [1, 2]) (.lett "m" (call "asLin" ["l"]) (.drop "m")))
#guard runs (LL (List' .int) :: of (list [1, 2]) (.lett "m" (call "asLin" ["l"]) (.drop "m"))) == "0, said [], holds 0"
#guard ok (LL (lin (List' .int)) :: of (list [1, 2]) (.lett "m" (call "asLin" ["l"]) (.drop "m")))
#guard runs (LL (lin (List' .int)) :: of (list [1, 2]) (.lett "m" (call "asLin" ["l"]) (.drop "m"))) == "0, said [], holds 0"
#guard runs (LL (lin (List' .int)) :: of (list [1, 2]) (.lett "m" (call "asLin" ["l"]) 0)) == "0, said [], holds 5"
#guard refused "main" (LL File :: of (call "open" [1]) (.lett "m" (call "asLin" ["l"]) (.drop "m")))

/-- A tree has its children in a list. A plain list can't hold a linear tree, so a `linear Tree` has them in linear lists:
    all of its cells are linear, and it can leave a block without a copy. -/
def treeOut (k : Option String) : SFun := {
  name := "treeOut", ps := o .int, r := lin (.con 8 # .int), args := ["n"], body := .arena "tmp" (.lett "ts" (.call k "one" ["n"]) (.con "Node" ["n", "ts"])) }
def one : SFun := { name := "one", ps := o .int, r := lin (List' (lin (.con 8 # .int))), args := ["n"], body := cons (.con "Node" ["n", nil]) nil }
#guard [none, some "tmp"].all fun k => ok [one, treeOut k, main (.lett "t" (call "treeOut" [1]) (.drop "t"))]
#guard runs [one, treeOut (some "tmp"), main (.lett "t" (call "treeOut" [1]) (.drop "t"))] == "0, said [], holds 0"
#guard runs [one, treeOut none, main (.lett "t" (call "treeOut" [1]) 0)] == "0, said [], holds 5"
#guard refused "one" [{ one with r := List' (lin (.con 8 # .int)) }]

/-! ### Files, in lists -/

/-- `linear List File`. The plain list of names is looked at, and the linear one of files is made as it goes. -/
def openAll : SFun := {
  name := "openAll", ps := o (List' .int), ε := IO, r := lin (List' File), args := ["ps"],
  body := viewList "ps" nil "p" "pt" (cons (call "open" ["p"]) (call "openAll" ["pt"])) }
def closeAll : SFun := {
  name := "closeAll", ps := o (lin (List' File)), ε := IO, r := .int, args := ["fs"],
  body := openList "fs" 0 "f" "ft" (seq [call "close" ["f"]] (call "closeAll" ["ft"])) }
def sizeAll : SFun := {
  name := "sizeAll", ps := w (lin (List' File)), ε := IO, r := .int, args := ["fs"],
  body := viewList "fs" 0 "f" "ft" (.arith false (call "size" ["f"]) (call "sizeAll" ["ft"])) }
def withFiles (t : Src) : List SFun := [openAll, closeAll, sizeAll, main (.lett "fs" (call "openAll" [list [1, 2]]) t)]
#guard ok (withFiles (.lett "n" (call "sizeAll" ["fs"]) (seq [call "closeAll" ["fs"]] "n")))
#guard runs (withFiles (.lett "n" (call "sizeAll" ["fs"]) (seq [call "closeAll" ["fs"]] "n"))) == "3, said [1, 2, 100, 100, -1, -1], holds 0"
#guard refused "main" (withFiles (call "sizeAll" ["fs"]))
#guard refused "main" (withFiles (seq [call "closeAll" ["fs"]] (call "closeAll" ["fs"])))
-- The same with a fold, that doesn't know that what it makes is linear.
def foldr : SFun := {
  name := "foldr", any := [1], ps := o (fn (o a (o b)) b e) (o b (o (List' a))), ε := e, r := b,
  args := ["f", "z", "xs"], body := viewList "xs" "z" "x" "xt" (call "f" ["x", call "foldr" ["f", "z", "xt"]]) }
def viaFold : List SFun := [foldr, closeAll, main (call "closeAll" [call "foldr" [lam ["p", "fs"] (cons (call "open" ["p"]) "fs"), nil, list [1, 2]]])]
#guard ok viaFold
#guard refused "main" ({ foldr with any := [] } :: viaFold.drop 1)
#guard runs viaFold == "0, said [2, 1, -1, -1], holds 0"

/-! ### Functors

    `class Functor f` doesn't say `Any`, so it's only for ordinary type constructors, of ordinary things.
    To map over files takes a class that does, for f and for what's in it. That one can't have an
    instance for something ordinary. -/

def lfunctor (f : Ty) : Pred := (6, f)
def lchain (f : Ty) : Pred := (7, f)
def functorLin : SInst := { cls := 6, «for» := "linear List", head := lin ListC, methods := [(["f", "xs"],
  openList "xs" nil "x" "xt" (cons (call "f" ["x"]) (call "lmap" ["f", "xt"])))] }
#guard ok [] [functorLin]
#guard refused "Functor linear List" [] [{ functorLin with cls := 1, methods := [(["f", "xs"], openList "xs" nil "x" "xt" (cons (call "f" ["x"]) (call "fmap" ["f", "xt"])))] }]
#guard refused "LFunctor List" [] [{ cls := 6, «for» := "List", head := ListC, methods := [(["f", "xs"],
  viewList "xs" nil "x" "xt" (cons (call "f" ["x"]) (call "lmap" ["f", "xt"])))] }]

/-- (Any f, Any a, Any b, Any c, LFunctor f) => (a ->e b, b ->e c, f a) ->e f c -/
def lboth : SFun := { both2 with name := "lboth", any := [0, 1, 2, 3], preds := [lfunctor a], body := call "lmap" ["g", call "lmap" ["f", "xs"]] }
def inc : Src := lam ["x"] (.arith false "x" 1)
#guard ok [lboth, sum, main (call "sum" [call "lboth" ["open", "close", list [1, 2]]])] [functorLin]
#guard runs [lboth, sum, main (call "sum" [call "lboth" ["open", "close", list [1, 2]]])] [functorLin] == "0, said [1, 2, -1, -1], holds 0"
#guard untyped [lboth, main (call "length" [call "lboth" [inc, inc, list [1, 2]]])] [functorLin]
-- Each `Any` has to be written.
#guard ok [{ lboth with any := [0] }]
#guard refused "main" [{ lboth with any := [0, 1, 3] }, main (call "sum" [call "lboth" ["open", "close", list [1, 2]]]), sum] [functorLin]
-- With files, straight from a method.
#guard ok [sum, openAll, main (call "sum" [call "lmap" ["close", call "openAll" [list [1, 2]]]])] [functorLin]
#guard runs [sum, openAll, main (call "sum" [call "lmap" ["close", call "openAll" [list [1, 2]]]])] [functorLin] == "0, said [1, 2, -1, -1], holds 0"
/-- An instance can't count on more than the class's type says. -/
def twiceIn : SInst := { functorLin with methods := [(["f", "xs"],
  openList "xs" nil "x" "xt" (cons (call "f" ["x"]) (cons (call "f" ["x"]) nil)))] }
#guard refused "LFunctor linear List" [] [twiceIn]
#guard refused "LFunctor linear List" [] [{ functorLin with methods := [(["f", "xs"], nil)] }]
/-- One for something ordinary can use a thing twice. -/
def twicePlain : SInst := { cls := 1, «for» := "List again", head := ListC, methods := [(["f", "xs"],
  viewList "xs" nil "x" "xt" (cons (call "f" ["x"]) (cons (call "f" ["x"]) nil)))] }
#guard ok [] [twicePlain]

/-- One that extends another: LChain f comes with LFunctor f. -/
def chainLin : SInst := { cls := 7, «for» := "linear Maybe", head := lin MaybeC, methods := [(["m", "f"],
  .case .open "m" "Nothing" [] (.con "Nothing" []) "Just" ["x"] (call "f" ["x"]))] }
def functorMaybeLin : SInst := { cls := 6, «for» := "linear Maybe", head := lin MaybeC, methods := [(["f", "m"],
  .case .open "m" "Nothing" [] (.con "Nothing" []) "Just" ["x"] (.con "Just" [call "f" ["x"]]))] }
def closing : SFun := {
  name := "closing", any := [0], preds := [lchain a], ps := o (a # .int) (o (fn (o .int) (a # File) IO)), ε := IO, r := a # .int, args := ["m", "f"],
  body := call "lmap" ["close", call "lchain" ["m", "f"]] }
def closes : SFun := main (.case .open (call "closing" [.con "Just" [4], lam ["x"] (.con "Just" [call "open" ["x"]])]) "Nothing" [] 1 "Just" ["n"] "n")
#guard ok [closing, closes] [functorMaybeLin, chainLin]
#guard runs [closing, closes] [functorMaybeLin, chainLin] == "0, said [4, -1], holds 0"
#guard untyped [] [chainLin]
#guard untyped [{ closing with preds := [lfunctor a] }] [functorMaybeLin, chainLin]

/-- A class of types, and not of type constructors, needs none of this: `Eq (linear List a)`, by looking. -/
def eqLin : SInst := { cls := 0, «for» := "linear List", preds := [eq a], head := lin (List' a), methods := [eqLists "Nil" "Cons"] }
def eqTwo : SFun := main (.lett "xs" (list [1, 2]) (.lett "ys" (list [1, 2]) (.lett "n" (call "eq" ["xs", "ys"])
  (.arith false "n" (.arith false (call "sum" ["xs"]) (call "sum" ["ys"]))))))
#guard ok [sum, eqTwo] [eqLin]
#guard runs [sum, eqTwo] [eqLin] == "6, said [], holds 0"

/-! ## `view List a`: an ordinary list, or a linear one -/

def caseList (s n : Src) (x xt : String) (t : Src) : Src := .case .case s "Nil" [] n "Cons" [x, xt] t

/-- length : Any a => view List a -> Int -/
def len : SFun := {
  name := "len", any := [0], ps := w (List' a), r := .int, args := ["xs"],
  body := viewList "xs" 0 "_x" "xt" (.arith false 1 (call "len" ["xt"])) }
/-- foldl : (Any a, Any b) => ((b, view a) ->e b, b, view List a) ->e b -/
def foldV : SFun := {
  name := "foldV", any := [0, 1], ps := o (fn (o b (w a)) b e) (o b (w (List' a))), ε := e, r := b, args := ["f", "z", "xs"],
  body := viewList "xs" "z" "x" "xt" (call "foldV" ["f", call "f" ["z", "x"], "xt"]) }
def len2 : SFun := { len with name := "len2", body := call "foldV" [lam ["n", "_x"] (.arith false "n" 1), 0, "xs"] }
def revV : SFun := { name := "revV", ps := w (List' a), r := List' a, args := ["xs"], body := call "foldV" [lam ["ys", "x"] (cons "x" "ys"), nil, "xs"] }
def onLin (e : Src → Src) : SFun := main (.lett "l" (call "toLinear" [list [1, 2, 3]]) (.lett "n" (e "l") (seq [.drop "l"] "n")))
#guard ok [len, foldV, len2, revV]
-- One function, on each kind, and on files.
#guard ["len", "len2"].all fun f =>
  let fs := convert ++ [len, foldV, len2, openAll, closeAll]
  let files := main (.lett "l" (call "openAll" [list [1, 2]]) (.lett "n" (call f ["l"]) (seq [call "closeAll" ["l"]] "n")))
  ok (fs ++ [main (call f [list [1, 2, 3]])]) && runs (fs ++ [main (call f [list [1, 2, 3]])]) == "3, said [], holds 0" &&
  ok (fs ++ [onLin (call f [·])]) && runs (fs ++ [onLin (call f [·])]) == "3, said [], holds 0" &&
  ok (fs ++ [files]) && runs (fs ++ [files]) == "2, said [1, 2, -1, -1], holds 0"
-- The library's own `length` has a plain `a`: linear lists, but not of files.
#guard ok (convert ++ [onLin (call "length" [·])])
#guard refused "main" [openAll, closeAll, main (.lett "l" (call "openAll" [list [1]]) (.lett "n" (call "length" ["l"]) (seq [call "closeAll" ["l"]] "n")))]
-- What's made from either is ordinary, if that's what the signature says.
#guard ok (convert ++ [foldV, revV, onLin (fun l => call "len" [call "revV" [l]]), len])
#guard runs (convert ++ [foldV, revV, onLin (fun l => call "len" [call "revV" [l]]), len]) == "3, said [], holds 0"
#guard refused "revV" [foldV, { revV with any := [0] }]
/-- Two of them needn't be of the same kind. -/
def longer : SFun := { name := "longer", ps := w (List' a) (w (List' b)), any := [0, 1], r := .int, args := ["xs", "ys"], body := .arith true (call "len" ["xs"]) (call "len" ["ys"]) }
#guard ok (convert ++ [len, longer, onLin (fun l => call "longer" [l, list [7]])])
#guard runs (convert ++ [len, longer, onLin (fun l => call "longer" [l, list [7]])]) == "2, said [], holds 0"
-- Lists of lists, and another data type.
#guard runs [len, main (call "len" [cons (list [1]) (cons nil nil)])] == "2, said [], holds 0"
def isJust : SFun := { name := "isJust", any := [0], ps := w (Maybe a), r := .int, args := ["m"], body := .case .view "m" "Nothing" [] 0 "Just" ["_x"] 1 }
#guard ok [isJust, main (.lett "m" (.con "Just" [call "open" [1]]) (.lett "n" (call "isJust" ["m"]) (.case .open "m" "Nothing" [] "n" "Just" ["f"] (seq [call "close" ["f"]] "n"))))]
#guard ok [isJust, main (call "isJust" [.con "Just" [3]])]
/-- It can't be used up, kept, dropped, copied, or put in anything. -/
def bad (body : Src) (r : Ty := .int) (caps : List (Nat × Cap) := []) : SFun := { name := "bad", caps, ps := w (List' a), r, args := ["xs"], body }
#guard !ok [bad (openList "xs" 0 "_x" "_xt" 1)]
#guard !ok [bad (viewList "xs" nil "_x" "xt" "xt") (List' a)]
#guard !ok [bad (viewList "xs" nil "_x" "xt" "xt") (lin (List' a))]
#guard !ok [bad (cons "xs" nil) (List' (List' a))]
#guard refused "bad" [bad (.drop "xs") .int [(0, .drop)]]
#guard !ok [bad (.copy "xs") (List' a) [(0, .copy)]]
#guard !ok [bad (.copy "xs") (lin (List' a)) [(0, .copy)]]
#guard refused "bad" [bad (.lett "ys" (.copy "xs") 0) .int [(0, .copy)]]
#guard !ok [bad (call "ignores" ["xs", 1]), ignores]
#guard refused "bad" [bad (.lett "f" (lam [] (call "length" ["xs"])) 0)]
-- A plain element of it can be kept, and an `Any` one can't.
#guard ok [bad (viewList "xs" (.con "Nothing" []) "x" "_xt" (.con "Just" ["x"])) (Maybe a)]
#guard refused "bad" [{ bad (viewList "xs" (.con "Nothing" []) "x" "_xt" (.con "Just" ["x"])) (lin (Maybe a)) with any := [0] }]
-- An element that was in an arena is still in it, whichever list it was in.
#guard refused "main" [{ bad (viewList "xs" (.con "Nothing" []) "x" "_xt" (.con "Just" ["x"])) (Maybe a) with name := "hd" },
  main (.case .view (.arena "tmp" (call "hd" [cons (callAt "tmp" "reverse" [list [1, 2]]) nil])) "Nothing" [] 0 "Just" ["l"] (call "length" ["l"]))]
/-! A tree has itself in a list, which is linear if the tree is. So a body is checked for each of the two. -/

def TreeOf (t : Ty) : Ty := .con 8 # t
def viewTree (t : Src) (x ts : String) (b : Src) (leaf : Src := 0) : Src := .case .view t "Node" [x, ts] b "Leaf" [] leaf
def treeTop : SFun := { name := "top", ps := w (TreeOf .int), r := .int, args := ["t"], body := viewTree "t" "n" "_ts" "n" }
def inTree (e : Src) : SFun := main (.lett "t" (call "treeOut" [1]) (.lett "n" e (seq [.drop "t"] "n")))
def leafOf (n : Src) : Src := .con "Node" [n, nil]
def bigTree : Src := .con "Node" [1, cons (.con "Node" [2, cons (leafOf 3) nil]) (cons (leafOf 4) nil)]
#guard ok [treeTop, main (call "top" [.con "Node" [4, nil]])]
#guard ok [one, treeOut none, treeTop, inTree (call "top" ["t"])]
#guard runs [one, treeOut none, treeTop, inTree (call "top" ["t"])] == "1, said [], holds 0"
/-- treeSize : Any a => view Tree a -> Int. It goes down through a fold of the children, which is for either kind of list. -/
def treeSize : SFun := {
  name := "treeSize", any := [0], ps := w (TreeOf a), r := .int, args := ["t"],
  body := viewTree "t" "_x" "ts" (.arith false 1 (call "foldV" [lam ["n", "c"] (.arith false "n" (call "treeSize" ["c"])), 0, "ts"])) }
#guard ok [foldV, treeSize, main (call "treeSize" [bigTree])]
#guard runs [foldV, treeSize, main (call "treeSize" [bigTree])] == "4, said [], holds 0"
#guard ok [one, treeOut none, foldV, treeSize, inTree (call "treeSize" ["t"])]
#guard runs [one, treeOut none, foldV, treeSize, inTree (call "treeSize" ["t"])] == "2, said [], holds 0"
/-- With a function of its own for the children, whose type can't say that the list is of the same kind as the trees in it. -/
def sumTree : SFun := {
  name := "sumTree", ps := w (TreeOf .int), r := .int, args := ["t"],
  body := viewTree "t" "x" "ts" (viewList "ts" "x" "c" "_cs" (.arith false "x" (call "sumTree" ["c"]))) }
#guard ok [one, treeOut none, sumTree, inTree (call "sumTree" ["t"]), { sumTree with name := "sum2" }]
#guard runs [one, treeOut none, sumTree, inTree (call "sumTree" ["t"])] == "2, said [], holds 0"
-- The children can't be kept, as they might be linear, nor taken for one kind of list.
def badTree (b : Src) (r : Ty) : SFun := { name := "bad", ps := w (TreeOf a), r, args := ["t"], body := viewTree "t" "_x" "ts" b nil }
#guard !ok [badTree "ts" (List' (TreeOf a))]
#guard !ok [badTree "ts" (lin (List' (lin (TreeOf a))))]
#guard !ok [{ badTree (call "ordLen" ["ts"]) .int with body := viewTree "t" "_x" "ts" (call "ordLen" ["ts"]) }, { name := "ordLen", ps := o (List' a), r := .int, args := ["xs"], body := 0 }]
#guard !ok [{ badTree 0 .int with body := .case .open "t" "Node" ["_x", "_ts"] 0 "Leaf" [] 0 }]
-- A plain element can be.
#guard ok [{ badTree 0 (Maybe a) with body := viewTree "t" "x" "_ts" (.con "Just" ["x"]) (.con "Nothing" []) }]

/-! In a class's method too. An instance has to be right for either, and a caller can give it either. -/

def among : SClass := { name := "Among", any := true, methods := [{ name := "among", any := [1], ps := w a (w (List' b)), r := .int }] }
def amongInt (body : Src) : SInst := { cls := 8, «for» := "Int", head := .int, methods := [(["x", "ys"], body)] }
def withAmong (body : Src) (fs : List SFun) : Source := { datas, classes := classes ++ [among], insts := insts ++ [amongInt body], funs := lib ++ fs }
def amongLen : Src := .arith false "x" (call "len" ["ys"])
def callAmong (l : Src) : Src := call "among" [10, l]
#guard verdict (withAmong amongLen [len]) == .accepted
#guard runMain (withAmong amongLen [len, main (callAmong (list [1, 2]))]) "main" == "12, said [], holds 0"
#guard verdict (withAmong amongLen (convert ++ [len, onLin callAmong])) == .accepted
#guard runMain (withAmong amongLen (convert ++ [len, onLin callAmong])) "main" == "13, said [], holds 0"
#guard verdict (withAmong (caseList "ys" 0 "_y" "_yt" 1) []) != .accepted
#guard verdict (withAmong (openList "ys" 0 "_y" "_yt" 1) []) != .accepted

/-! ## `view Bytes`: the same, with no arguments

The host's functions are written out here. They only look at what they view. -/

def mkBytes (n : Src) : Src := .con "Bytes" [n]
def viewBytes (s : Src) (n : String) (t : Src) : Src := .case .view s "Bytes" [n] t "NoBytes" [] 0
/-- byteLen : view Bytes -> Int -/
def byteLen : SFun := { name := "byteLen", ps := w Bytes, r := .int, args := ["s"], body := viewBytes "s" "n" "n" }
/-- A copy of either, that's linear, or ordinary. -/
def linBytes : SFun := { name := "linBytes", ps := w Bytes, r := lin Bytes, args := ["s"], body := .case .view "s" "Bytes" ["n"] (mkBytes "n") "NoBytes" [] (.con "NoBytes" []) }
def ordBytes : SFun := { linBytes with name := "ordBytes", r := Bytes }
/-- sameBytes : (view Bytes, view Bytes) -> Int, which is 0 if they are. They can be one of each. -/
def sameBytes : SFun := { name := "sameBytes", ps := w Bytes (w Bytes), r := .int, args := ["s", "t"], body := viewBytes "s" "n" (viewBytes "t" "m" (.arith true "n" "m")) }
def eqBytes (t : Ty) : SInst := { cls := 0, «for» := "Bytes", head := t, methods := [(["x", "y"], viewBytes "x" "n" (viewBytes "y" "m" (.arith true "n" "m")))] }
def bytesFuns : List SFun := [byteLen, linBytes, ordBytes, sameBytes]
def withBytes (e : Src) : SFun := main (.lett "l" (call "linBytes" [mkBytes 5]) (.lett "n" e (seq [.drop "l"] "n")))
-- Each of the two is of the kind, so `view_either` is for both.
#guard (dataOf (declare (twins datas))).can 9 (.kind 9) && (dataOf (declare (twins datas))).can (9 + datas.length) (.kind 9)
#guard (dataOf (declare (twins datas))).lin 9 == false && (dataOf (declare (twins datas))).lin (9 + datas.length)
#guard ok bytesFuns [eqBytes Bytes, eqBytes (lin Bytes)]
#guard ok (bytesFuns ++ [main (call "byteLen" [mkBytes 5])])
#guard runs (bytesFuns ++ [main (call "byteLen" [mkBytes 5])]) == "5, said [], holds 0"
#guard ok (bytesFuns ++ [withBytes (call "byteLen" ["l"])])
#guard runs (bytesFuns ++ [withBytes (call "byteLen" ["l"])]) == "5, said [], holds 0"
#guard ok (bytesFuns ++ [withBytes (call "sameBytes" ["l", mkBytes 5])])
#guard runs (bytesFuns ++ [withBytes (call "sameBytes" ["l", mkBytes 5])]) == "0, said [], holds 0"
-- What's made of a linear one can be ordinary, and a linear one leaves an arena.
#guard ok (bytesFuns ++ [withBytes (.lett "o" (call "ordBytes" ["l"]) (.arith false (call "byteLen" ["o"]) (call "byteLen" ["o"])))])
#guard ok (bytesFuns ++ [main (.lett "l" (.arena "tmp" (call "linBytes" [callAt "tmp" "ordBytes" [mkBytes 5]])) (.lett "n" (call "byteLen" ["l"]) (seq [.drop "l"] "n")))])
#guard refused "main" (bytesFuns ++ [main (.lett "l" (.arena "tmp" (callAt "tmp" "ordBytes" [mkBytes 5])) (call "byteLen" ["l"]))])
#guard refused "main" (bytesFuns ++ [main (.lett "l" (call "linBytes" [mkBytes 5]) (call "byteLen" ["l"]))])
#guard refused "main" (bytesFuns ++ [main (.lett "l" (call "linBytes" [mkBytes 5]) (seq [.drop "l"] (call "byteLen" ["l"])))])
/-- As for a list, it can't be kept, used up, dropped or copied, as either. -/
def badBytes (body : Src) (r : Ty := .int) : SFun := { name := "bad", ps := w Bytes, r, args := ["s"], body }
#guard !ok [badBytes "s" Bytes]
#guard !ok [badBytes "s" (lin Bytes)]
#guard !ok [badBytes (.copy "s") Bytes]
#guard !ok [badBytes (.copy "s") (lin Bytes)]
#guard !ok [badBytes (.drop "s")]
#guard !ok [badBytes (.case .open "s" "Bytes" ["n"] "n" "NoBytes" [] 0)]
#guard !ok [badBytes (.case .case "s" "Bytes" ["n"] "n" "NoBytes" [] 0)]
/-- Looking for something in a list of Bytes takes a `view a`, for the list's own a. So it has to be ordinary Bytes, and the
    signature should say so. They can be shared, so it needn't say view. -/
def vowels : Src := cons (mkBytes 1) (cons (mkBytes 5) nil)
def isVowel (p : Ty) (body : Src := call "elem" ["c", vowels]) : SFun := { name := "isVowel", ps := p, r := .int, args := ["c"], body }
#guard untyped [elem, isVowel (w Bytes)] [eqBytes Bytes]
#guard ok [elem, isVowel (o Bytes), main (.lett "c" (mkBytes 5) (.arith false (call "isVowel" ["c"]) (call "isVowel" ["c"])))] [eqBytes Bytes]
-- Or it can compare them itself, and take either.
def hasBytes : SFun := {
  name := "hasBytes", ps := w Bytes (w (List' Bytes)), r := .int, args := ["c", "xs"],
  body := viewList "xs" 0 "x" "xt" (.ifz (call "sameBytes" ["c", "x"]) 1 (call "hasBytes" ["c", "xt"])) }
def anyVowel : List SFun := bytesFuns ++ [hasBytes, isVowel (w Bytes) (call "hasBytes" ["c", vowels])]
#guard ok (anyVowel ++ [withBytes (.arith false (call "isVowel" ["l"]) (call "isVowel" [mkBytes 1]))])
#guard runs (anyVowel ++ [withBytes (.arith false (call "isVowel" ["l"]) (call "isVowel" [mkBytes 1]))]) == "2, said [], holds 0"
-- The first can't be let do so for linear ones: with a plain `a`, a `view a` can be given back, and then what was viewed is freed.
def giveBack : SFun := { name := "giveBack", ps := w a, r := a, args := ["x"], body := "x" }
def heldOn (e : Src) : SFun := main (.lett "l" e (.lett "k" (call "giveBack" ["l"]) (seq [.drop "l"] (call "byteLen" ["k"]))))
#guard ok (bytesFuns ++ [giveBack, main (call "byteLen" [call "giveBack" [mkBytes 5]])])
#guard refused "main" (bytesFuns ++ [giveBack, heldOn (call "linBytes" [mkBytes 5])])
#guard runs (bytesFuns ++ [giveBack, heldOn (call "linBytes" [mkBytes 5])]) == "fault"

/-! ## `case`: only for what's ordinary -/

def tl (how : How) (p r : Ty) : SFun := { name := "tl", ps := p, r, args := ["xs"], body := .case how "xs" "Nil" [] nil "Cons" ["_x", "xt"] "xt" }
#guard ok [tl .case (o (List' a)) (List' a)]
#guard ok [len, tl .case (o (List' a)) (List' a), main (.lett "xs" (list [1, 2, 3]) (.arith false (call "len" [call "tl" ["xs"]]) (call "len" ["xs"])))]
#guard runs [len, tl .case (o (List' a)) (List' a), main (.lett "xs" (list [1, 2, 3]) (.arith false (call "len" [call "tl" ["xs"]]) (call "len" ["xs"])))] == "5, said [], holds 0"
-- What a call gives.
#guard ok [main (.case .case (call "first" [list [4]]) "Nothing" [] 0 "Just" ["x"] "x")]
-- Not for what's linear, owned or viewed, nor for `view List a`, which might be.
#guard untyped [tl .case (o (lin (List' a))) (lin (List' a))]
def caseLen (p : Ty) : SFun := { name := "caseLen", ps := p, r := .int, args := ["xs"], body := caseList "xs" 0 "_x" "xt" (.arith false 1 (call "caseLen" ["xt"])) }
#guard ok [caseLen (o (List' a))]
#guard untyped [caseLen (w (lin (List' a)))]
#guard untyped [caseLen (w (List' a))]
#guard untyped [main (.lett "f" (call "open" [1]) (.lett "n" (.case .case "f" "File" ["n"] "n" "NoFile" [] 0) (seq [call "close" ["f"]] "n")))]

/-! ## What a call may keep

A call that's given something from a block's arena can still leave it, if the function doesn't keep that. -/

/-- It only looks for x, and gives back the list that it was given. -/
def touch : SFun := {
  name := "touch", any := [0], preds := [eq a], ps := w a (o (lin (List' a))), r := lin (List' a), args := ["x", "ys"],
  body := openList "ys" nil "y" "yt" (.ifz (call "eq" ["x", "y"]) (cons "y" "yt") (cons "y" (call "touch" ["x", "yt"]))) }
/-- With a key in the block's arena, and a list from outside it. -/
def withKey (e : Src) : SFun := {
  name := "withKey", ps := o (lin (List' (List' .int))), r := lin (List' (List' .int)), args := ["ys"],
  body := .arena "tmp" (.lett "k" (callAt "tmp" "reverse" [list [2, 1]]) e) }
/-- How long the first is of what comes back. If that was freed, it's a fault. -/
def useKey : SFun := main (openList (call "withKey" [cons (list [1, 2, 3]) nil]) 0 "x" "xt" (seq [.drop "xt"] (call "length" ["x"])))
#guard ok [touch, withKey (call "touch" ["k", "ys"]), useKey]
#guard runs [touch, withKey (call "touch" ["k", "ys"]), useKey] == "3, said [], holds 0"
-- The same function that takes an ordinary `a`, and doesn't view it, is as good: it goes by what's done.
#guard ok [{ touch with any := [], ps := o a (o (lin (List' a))) }, withKey (call "touch" ["k", "ys"]), useKey]
-- One that does keep it is refused, and would be a fault. So is one that keeps it on only one path,
def keepsKey (e : Src) : SFun := { touch with any := [], body := e }
def kept (fs : List SFun) (is : List SInst := []) : Bool := refused "withKey" (fs ++ [withKey (call "touch" ["k", "ys"]), useKey]) is
def faults (fs : List SFun) : Bool := runs (fs ++ [withKey (call "touch" ["k", "ys"]), useKey]) == "fault"
#guard kept [keepsKey (cons "x" "ys")] && faults [keepsKey (cons "x" "ys")]
#guard kept [keepsKey (openList "ys" nil "y" "yt" (.ifz (call "eq" ["x", "y"]) (cons "y" "yt") (cons "x" "yt")))]
-- or in a call of its own, to itself or to another, or by two that call each other,
#guard kept [keepsKey (openList "ys" (cons "x" nil) "_y" "yt" (call "touch" ["x", "yt"]))] && faults [keepsKey (openList "ys" (cons "x" nil) "_y" "yt" (call "touch" ["x", "yt"]))]
def other (e : Src) : SFun := { touch with name := "other", any := [], body := e }
#guard kept [keepsKey (call "other" ["x", "ys"]), other (cons "x" "ys")] && faults [keepsKey (call "other" ["x", "ys"]), other (cons "x" "ys")]
#guard kept [keepsKey (call "other" ["x", "ys"]), other (openList "ys" (cons "x" nil) "_y" "yt" (call "touch" ["x", "yt"]))]
#guard ok [keepsKey (call "other" ["x", "ys"]), other (openList "ys" nil "y" "yt" (cons "y" (call "touch" ["x", "yt"]))), withKey (call "touch" ["k", "ys"]), useKey]
-- or in a closure. A copy is new, but it would be in the function's own arena, which is the block's here only with `@tmp`.
#guard kept [keepsKey (.lett "f" (lam ["_z"] "x") (cons (call "f" [0]) "ys"))] && faults [keepsKey (.lett "f" (lam ["_z"] "x") (cons (call "f" [0]) "ys"))]
def copyKey : SFun := { keepsKey (cons (.copy "x") "ys") with caps := [(0, .copy)] }
#guard ok [copyKey, withKey (call "touch" ["k", "ys"]), useKey]
#guard refused "withKey" [copyKey, withKey (callAt "tmp" "touch" ["k", "ys"]), useKey]

/-! It doesn't go by types, as `(Any a, Shown a) => (view a, ...)` can keep what it views. A class's method is only known by its
    type, and with `shown : view a -> List Int` an instance for `List Int` can give back what it's given. So can a function. -/
def shown : SFun := { touch with preds := [(8, a)], ps := w a (o (lin (List' (List' .int)))), r := lin (List' (List' .int)), body := cons (call "shown" ["x"]) "ys" }
def shownSource : Source :=
  let S := source [shown, withKey (call "touch" ["k", "ys"]), useKey] [{ cls := 8, «for» := "List", head := List' .int, methods := [(["x"], "x")] }]
  { S with classes := S.classes ++ [{ name := "Shown", any := true, methods := [{ name := "shown", ps := w a, r := List' .int }] }] }
#guard verdict shownSource == .refused ["withKey"]
#guard runMain shownSource "main" == "fault"
def viaFn : SFun := { touch with preds := [], ps := o (fn (w a) (List' .int)) (w a (o (lin (List' (List' .int))))), r := lin (List' (List' .int)), args := ["f", "x", "ys"], body := cons (call "f" ["x"]) "ys" }
#guard refused "withKey" [viaFn, withKey (call "touch" [lam ["x"] "x", "k", "ys"]), useKey]
#guard runs [viaFn, withKey (call "touch" [lam ["x"] "x", "k", "ys"]), useKey] == "fault"

/-- Inference says what's kept, and isn't trusted: that nothing is, of one that does keep it, is refused. -/
def forged (fs : List SFun) : Bool :=
  let S := source fs []
  match compile S with
  | .ok A => accepts (declare S.expand.datas) { A with globs := A.globs.map fun (σ, b) => (σ, b.mark fun _ => [false, false, false]) }
  | .error _ => true
#guard !forged [keepsKey (cons "x" "ys"), withKey (call "touch" ["k", "ys"]), useKey]

/-- Counting in a loop, with each key made in an arena, and copied only when it's new. -/
def countKey : SFun := withKey (.ifz (call "isIn" ["k", "ys"]) (call "touch" ["k", "ys"]) (cons (.copy "k") "ys"))
def isIn : SFun := {
  name := "isIn", any := [0], preds := [eq a], ps := w a (w (List' a)), r := .int, args := ["x", "ys"],
  body := viewList "ys" 1 "y" "yt" (.ifz (call "eq" ["x", "y"]) 0 (call "isIn" ["x", "yt"])) }
def loopKey : SFun := main (openList (call "withKey" [call "withKey" [call "withKey" [nil]]]) 0 "x" "xt" (.lett "n" (call "length" ["xt"]) (seq [.drop "xt"] (.arith false "n" (call "length" ["x"])))))
#guard ok [touch, isIn, countKey, loopKey]
#guard runs [touch, isIn, countKey, loopKey] == "2, said [], holds 0"

/-! ## Pairs

`(a, b)` is a `Pair a b`, so it needs no rules of its own. It's ordinary, unless it's a `linear (a, b)`. -/

/-- split : Any a => linear List a -> linear (linear List a, linear List a) -/
def split : SFun := {
  name := "split", any := [0], ps := o (lin (List' a)), r := lin (Pair (lin (List' a)) (lin (List' a))), args := ["xs"],
  body := openList "xs" (.con "Pair" [nil, nil]) "x" "xt" (.case .open (call "split" ["xt"]) "Pair" ["p", "q"] (.con "Pair" [cons "x" "q", "p"]) "NoPair" [] .error) }
def useSplit (t : Src) : SFun := main (.case .open (call "split" [list [1, 2, 3]]) "Pair" ["p", "q"] t "NoPair" [] 0)
def bothLens : Src := .lett "n" (.arith false (call "length" ["p"]) (call "length" ["p"])) (.lett "m" (call "length" ["q"]) (seq [.drop "p", .drop "q"] (.arith false "n" "m")))
#guard ok [split, useSplit bothLens]
#guard runs [split, useSplit bothLens] == "5, said [], holds 0"
-- Each half has to be used, and so does the pair.
#guard refused "main" [split, useSplit (seq [.drop "p"] 0)]
#guard refused "main" [split, main (.lett "_ps" (call "split" [list [1, 2, 3]]) 0)]
-- An ordinary one can't hold them,
#guard refused "split" [{ split with r := Pair (lin (List' a)) (lin (List' a)) , body := .con "Pair" ["xs", nil] }]
-- and can be used twice, or ignored, but not opened.
def ordPair (t : Src) : SFun := main (.lett "p" (.con "Pair" [1, 2]) (.case .case "p" "Pair" ["x", "_y"] (.case .case "p" "Pair" ["_x", "y"] t "NoPair" [] 0) "NoPair" [] 0))
#guard ok [ordPair (.arith false "x" "y")]
#guard runs [ordPair (.arith false "x" "y")] == "3, said [], holds 0"
def openPair (r : Ty) : SFun := {
  name := "openPair", ps := o r, r := .int, args := ["p"], body := .case .open "p" "Pair" ["x", "y"] (.arith false "x" "y") "NoPair" [] 0 }
#guard ok [openPair (lin (Pair .int .int))]
#guard untyped [openPair (Pair .int .int)]
-- A linear one can leave a block if what's in it can.
def pairLeaves (x : Src) : SFun := {
  name := "pairLeaves", ps := o (List' .int), r := lin (Pair .int (List' .int)), args := ["xs"],
  body := .arena "tmp" (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (.con "Pair" [call "length" ["ys"], x])) }
#guard ok [pairLeaves "xs"] && ok [pairLeaves (.copy "ys")]
#guard refused "pairLeaves" [pairLeaves "ys"]

/-! ### Patterns inside patterns

They're matches inside matches, so they need no rules here. All of `open`'s are opened, so each has to be linear. Which
arm it is has to be known before anything is freed: `Cons x (Cons y r) -> ..` and then `Cons x xt -> ..` opens the outer
cell, looks at xt, and only opens that in the first. -/

/-- Drops every second one, with those two arms. -/
def everyOther : SFun := {
  name := "everyOther", any := [0], caps := [(0, .drop)], ps := o (lin (List' a)), r := lin (List' a), args := ["xs"],
  body := openList "xs" nil "x" "xt" (viewList "xt" (cons "x" "xt") "_y" "_r"
    (openList "xt" .error "y" "r" (seq [.drop "y"] (cons "x" (call "everyOther" ["r"]))))) }
def useOther : SFun := main (.lett "ys" (call "everyOther" [list [1, 2, 3, 4, 5]]) (.lett "n" (call "length" ["ys"]) (seq [.drop "ys"] "n")))
-- Inside a match that views xt, it can't be used up.
#guard !ok [everyOther, useOther]
/-- So the look has to be over first, and only says which it is. -/
def isNil : SFun := { name := "isNil", any := [0], ps := w (List' a), r := .int, args := ["xs"], body := viewList "xs" 0 "_x" "_xt" 1 }
def everyOther' : SFun := { everyOther with body := openList "xs" nil "x" "xt" (.ifz (call "isNil" ["xt"]) (cons "x" "xt")
    (openList "xt" .error "y" "r" (seq [.drop "y"] (cons "x" (call "everyOther" ["r"]))))) }
#guard ok [isNil, everyOther', useOther]
#guard runs [isNil, everyOther', useOther] == "3, said [], holds 0"
/-- Something ordinary in something linear can be named, and matched by itself, but not opened with it. -/
def inner (how : How) : SFun := {
  name := "inner", ps := o (lin (Pair .int (Pair .int .int))), r := .int, args := ["p"],
  body := .case .open "p" "Pair" ["n", "q"] (.case how "q" "Pair" ["x", "y"] (.arith false "n" (.arith false "x" "y")) "NoPair" [] 0) "NoPair" [] 0 }
#guard ok [inner .case]
#guard untyped [inner .open]
#guard ok [{ inner .open with ps := o (lin (Pair .int (lin (Pair .int .int)))) }]

/-! ## Functions that use each other -/

def evens (n : Src) (loc : Bool := false) (z : Src := 1) : Src := .recs loc
  [("even", [(none, "n")], .ifz "n" z (call "odd" [.arith true "n" 1])), ("odd", [(none, "n")], .ifz "n" 0 (call "even" [.arith true "n" 1]))] n
#guard ok [main (evens (.arith false (call "even" [6]) (call "odd" [6])))]
#guard runs [main (evens (.arith false (call "even" [6]) (call "odd" [6])))] == "1, said [], holds 0"
/-- Either can be given to something, and takes the other with it. -/
def givesOdd : SFun := { name := "givesOdd", ps := o (List' .int), r := fn (o .int) .int, args := ["xs"], body := .arena "tmp" (evens "odd" false (call "length" ["xs"])) }
def usesOdd : SFun := main (.lett "f" (call "givesOdd" [list [4, 5]]) (call "f" [3]))
#guard ok [givesOdd, usesOdd]
#guard runs [givesOdd, usesOdd] == "2, said [], holds 0"
/-- They share what they capture, so none can leave a block that one of them needs something in, though it's the other that does. -/
def heldOdd (z : Src) : SFun := { givesOdd with body := .arena "tmp" (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (evens "odd" false z)) }
#guard refused "givesOdd" [heldOdd (call "length" ["ys"]), usesOdd]
#guard runs [heldOdd (call "length" ["ys"]), usesOdd] == "fault"
#guard refused "givesOdd" [heldOdd (call "length" [callAt "tmp" "reverse" [list [1]]]), usesOdd]
#guard runs [heldOdd (call "length" [callAt "tmp" "reverse" [list [1]]]), usesOdd] == "fault"
#guard ok [heldOdd (call "length" ["xs"]), usesOdd]
/-- Nothing linear can be captured, as each could use it. -/
def takesFile (loc : Bool) (z : Src) : SFun := main (.lett "h" (call "open" [3]) (evens (call "even" [4]) loc z))
#guard refused "main" [takesFile false (seq [call "close" ["h"]] 1)]
#guard refused "main" [takesFile true (seq [call "close" ["h"]] 1)]
/-- A view of it can, by ones that stay where they are. -/
def viewsFile (loc : Bool) (out : Src := call "even" [4]) : SFun :=
  main (.lett "h" (call "open" [3]) (.lett "n" (.lend "h" (evens out loc (call "size" ["h"]))) (seq [call "close" ["h"]] "n")))
#guard ok [viewsFile true]
#guard runs [viewsFile true] == "3, said [3, 100, -1], holds 0"
#guard refused "main" [viewsFile false]
#guard refused "main" [main (.lett "h" (call "open" [3]) (.lett "f" (.lend "h" (evens "even" true (call "size" ["h"]))) (seq [call "close" ["h"]] (call "f" [4]))))]
/-- What one does, another that calls it does. -/
def saysOdd : Src := .recs false [("a", [(none, "n")], .ifz "n" (.say 1) (call "b" [.arith true "n" 1])), ("b", [(none, "n")], call "a" ["n"])] (call "b" [2])
#guard ok [main saysOdd]
#guard refused "main" [main saysOdd .int []]
def sumInts : SFun := { name := "sumInts", ps := o (List' .int), r := .int, args := ["xs"], body := call "foldl" [add, 0, "xs"] }
/-- Three of them, with different types. -/
def three : SFun := main (.recs false [
  ("f", [(none, "n")], .ifz "n" nil (call "g" ["n", cons "n" nil])),
  ("g", [(none, "n"), (none, "xs")], .lett "m" (call "h" ["xs"]) (cons "m" (call "f" [.arith true "n" 1]))),
  ("h", [(none, "xs")], viewList "xs" (call "sumInts" [call "f" [0]]) "x" "_xt" "x")] (call "sumInts" [call "f" [3]]))
#guard ok [sumInts, three]
#guard runs [sumInts, three] == "6, said [], holds 0"

/-! ## Top-level values

One is made the first time that it's used, in arena 0, and kept. So it can be used any number of times, from anywhere,
and has to be pure and ordinary. -/

def value (name : String) (r : Ty) (body : Src) : SFun := { name, ps := .nil, r, args := [], body }
def withTops (tops fs : List SFun) : Source := { source fs [] with tops }
def okTops (tops fs : List SFun) : Bool := verdict (withTops tops fs) == .accepted
def refusedTops (who : String) (tops fs : List SFun) : Bool := verdict (withTops tops fs) == .refused [who]
def runsTops (tops fs : List SFun) : String := runMain (withTops tops fs) "main"

def nums : SFun := value "nums" (List' .int) (call "reverse" [list [3, 2, 1]])
def usesNums : SFun := main (.arith false (call "length" ["nums"]) (call "length" ["nums"]))
#guard okTops [nums] [usesNums]
#guard runsTops [nums] [usesNums] == "6, said [], holds 0"
/-- It's there after the arena that it was first used in has gone, -/
def getNums : SFun := { name := "getNums", ps := .nil, r := List' .int, args := [], body := "nums" }
def firstInArena : SFun := main (.lett "n" (.arena "tmp" (call "length" [callAt "tmp" "getNums" []])) (.arith false "n" (call "length" ["nums"])))
#guard okTops [nums] [getNums, firstInArena]
#guard runsTops [nums] [getNums, firstInArena] == "6, said [], holds 0"
/-- and a block with an arena can give it back as it is. -/
def numsOut : SFun := main (call "length" [.arena "tmp" (.lett "n" (call "length" [callAt "tmp" "reverse" ["nums"]]) "nums")])
#guard okTops [nums] [numsOut]
#guard runsTops [nums] [numsOut] == "3, said [], holds 0"
/-- What's in an arena of its own can't be in it. -/
def numsTmp : SFun := value "nums" (List' .int) (.arena "tmp" (callAt "tmp" "reverse" [list [3, 2, 1]]))
#guard refusedTops "nums" [numsTmp] [usesNums]
#guard runsTops [numsTmp] [usesNums] == "fault"
/-- One can use another, and be a function that captures something. -/
def addNums : SFun := value "addNums" (fn (o .int) .int) (.lett "ys" (call "reverse" ["nums"]) (addLen "ys"))
#guard okTops [nums, addNums] [main (call "addNums" [call "addNums" [1]])]
#guard runsTops [nums, addNums] [main (call "addNums" [call "addNums" [1]])] == "7, said [], holds 0"

/-- Nothing linear, as it could be used twice. -/
def lnums : SFun := value "lnums" (lin (List' .int)) (list [1, 2])
def openTop : Src := openList "lnums" 0 "x" "xt" (seq [.drop "xt"] "x")
#guard refusedTops "lnums" [lnums] [main (.arith false openTop openTop)]
#guard runsTops [lnums] [main (.arith false openTop openTop)] == "fault"
/-- Nor anything with an effect, as what it did would only be done once. -/
def noisy : SFun := value "noisy" .int (.lett "_" (.say 7) 1)
#guard refusedTops "noisy" [noisy] [main (.arith false "noisy" "noisy")]
#guard refusedTops "noisy" [{ noisy with ε := IO }] [main (.arith false "noisy" "noisy")]
#guard runsTops [{ noisy with ε := IO }] [main (.arith false "noisy" "noisy")] == "2, said [7], holds 0"

/-- One that depends on itself is an error when it's used, and not a fault. -/
def selfTop : SFun := value "x" .int (.arith false "x" 1)
#guard okTops [selfTop] [main (.lett "_" (.say 5) "x")]
#guard runsTops [selfTop] [main (.lett "_" (.say 5) "x")] == "error, said [5]"
#guard runsTops [value "x" .int "y", value "y" .int "x"] [main "y"] == "error, said []"
#guard runsTops [selfTop] [main 1] == "1, said [], holds 0"
/-- A function in it can use it, once it's been made. -/
def recTop : SFun := value "f" (fn (o .int) .int) (lam ["n"] (.ifz "n" 0 (.arith false 2 (call "f" [.arith true "n" 1]))))
#guard okTops [recTop] [main (call "f" [3])]
#guard runsTops [recTop] [main (call "f" [3])] == "6, said [], holds 0"

/-- One with type variables can be used at any types, though it's only made once for each of the dictionaries that it's
    given. Here `nones` is made once, for both. -/
def nones : SFun := value "nones" (List' (Maybe a)) (cons (.con "Nothing" []) nil)
def firstNone (z : Src) : Src := viewList "nones" 0 "m" "_mt" (.case .view "m" "Nothing" [] 1 "Just" ["x"] z)
def usesNones : SFun := main (.arith false (firstNone (.arith false "x" 1)) (firstNone (call "sumInts" ["x"])))
#guard okTops [nones] [sumInts, usesNones]
#guard runsTops [nones] [sumInts, usesNones] == "2, said [], holds 0"
/-- `units : Monoid a => List a`, which is another list for each Monoid. -/
def units : SFun := { value "units" (List' a) (cons (call "append" [call "empty" [], call "empty" []]) nil) with preds := [monoid a] }
def lenUnits : SFun := { name := "lenUnits", ps := o (List' (List' .int)), r := .int, args := ["xs"], body := viewList "xs" 0 "x" "_xt" (.arith false 1 (call "length" ["x"])) }
def usesUnits : SFun := main (.arith false (call "sumInts" ["units"]) (call "lenUnits" ["units"]))
#guard okTops [units] [sumInts, lenUnits, usesUnits]
#guard runsTops [units] [sumInts, lenUnits, usesUnits] == "1, said [], holds 0"
-- With `Any a`, it might be linear, so it's refused, whatever's in it.
#guard refusedTops "anyTop" [{ value "anyTop" (Maybe a) (.con "Nothing" []) with any := [0] }] []

/-! ## All at once -/

/-- A file for each number, sizes gathered in an arena, a view captured, and an effect
    that comes from what's given. -/
def everything : SFun := main (.lett "log" (call "open" [9]) (.lett "n" (.lend "log" (.arena "tmp"
    (call "foldl" [add, 0, callAt "tmp" "map" [lam ["p"] (call "bracket" [lam [] (call "open" ["p"]), "close", lam ["h"] (call "size" ["h"])]),
      callAt "tmp" "reverse" [list [1, 2]]]]))) (seq [call "close" ["log"]] "n")))
#guard ok [everything]
#guard runs [everything] == "3, said [9, 2, 100, -1, 1, 100, -1, -1], holds 0"

end Core.Examples

-- No sorry, and no axioms but Lean's own.
#print axioms Core.safety
#print axioms Core.no_leaks
#print axioms Core.accepted_safe
#print axioms Core.top_once
#print axioms Core.accepted_pure
#print axioms Core.run_pure
#print axioms Core.VT.pure
#print axioms Core.VT.ordinary
#print axioms Core.VT.linear
#print axioms Core.HasTy.sub
#print axioms Core.Scheme.Ok.at
#print axioms Core.con_ordinary
#print axioms Core.open_linear
#print axioms Core.use_once
#print axioms Core.not_ignored
#print axioms Core.any_nothing
#print axioms Core.any_drop
#print axioms Core.any_not_held
#print axioms Core.plain_dup
#print axioms Core.plain_at
#print axioms Core.class_plain
#print axioms Core.class_plain_at
#print axioms Core.twins_same
#print axioms Core.either_nothing
#print axioms Core.fields_kind
#print axioms Core.view_either
#print axioms Core.twins_kind

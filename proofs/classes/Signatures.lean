/-
  The collection classes, through the core language's inference and checker: see ../core/Infer.lean.
  Each `#guard` fails the build if its answer changes.
-/
import Examples
namespace Core.Examples

/-! Type variable 0 is what the class is of. The core's own classes come first, up to 7. `own` is the
    elements, which can be linear where the container is. -/

def pfunctor (f : Ty) : Pred := (8, f)
def pmonad (f : Ty) : Pred := (9, f)
def trav (f : Ty) : Pred := (10, f)
def linMonad (f : Ty) : Pred := (12, f)

def proposed : List SClass := classes ++ [
  -- class Any f => Functor f, with map : (Any a, Any b) => (a -> b, f a) -> f b
  { name := "PFunctor", any := true, methods := [{ name := "pmap", own := [1, 2], ps := o (fn (o b) c) (o (a # b)), r := a # c }] },
  -- class Functor m => Monad m, with one : a -> m a, and bind : (m a, a -> m b) -> m b
  { name := "PMonad", supers := [8], methods := [
    { name := "one", ps := o b, r := a # b },
    { name := "bind", ps := o (a # b) (o (fn (o b) (a # c))), r := a # c }] },
  -- class (Any f, Functor f) => Traverse f, with traverse : (Any a, Any b) => (a ->e b, f a) ->e f b
  { name := "Traverse", any := true, supers := [8], methods := [
    { name := "traverse", own := [1, 2], ps := o (fn (o b) c e) (o (a # b)), ε := e, r := a # c }] },
  -- class Any f => Foldable f, with fold : (Any a, Any b) => ((b, view a) ->e b, b, view f a) ->e b
  { name := "Foldable", any := true, methods := [
    { name := "fold", any := [1, 2], ps := o (fn (o c (w b)) c e) (o c (w (a # b))), ε := e, r := c }] },
  -- What a Monad of linear things would be.
  { name := "LMonad", any := true, methods := [
    { name := "lone", any := [1], ps := o b, r := a # b },
    { name := "lbind", any := [1, 2], ps := o (a # b) (o (fn (o b) (a # c) e)), ε := e, r := a # c }] }]

def caseMaybe (m : How) (s n : Src) (x : String) (t : Src) : Src := .case m s "Nothing" [] n "Just" [x] t
def just (x : Src) : Src := .con "Just" [x]
def nothing : Src := .con "Nothing" []

/-! ## Instances: one body for each container, and map is always its traverse -/

def appended : SFun := {
  name := "appended", ps := o (List' a) (o (List' a)), r := List' a, args := ["xs", "ys"],
  body := viewList "xs" "ys" "x" "xt" (cons "x" (call "appended" ["xt", "ys"])) }
def viaTraverse (t : String) (name : String) (head : Ty) : SInst := { cls := 8, «for» := name, head, methods := [(["f", "xs"], call t ["f", "xs"])] }
def travList : SInst := { cls := 10, «for» := "List", head := ListC, methods := [(["f", "xs"],
  viewList "xs" nil "x" "xt" (.lett "y" (call "f" ["x"]) (cons "y" (call "traverse" ["f", "xt"]))))] }
/-- Its body differs from List's only in `open`. -/
def travLinList : SInst := { cls := 10, «for» := "linear List", head := lin ListC, methods := [(["f", "xs"],
  openList "xs" nil "x" "xt" (.lett "y" (call "f" ["x"]) (cons "y" (call "traverse" ["f", "xt"]))))] }
def travMaybe : SInst := { cls := 10, «for» := "Maybe", head := MaybeC, methods := [(["f", "m"], caseMaybe .view "m" nothing "x" (just (call "f" ["x"])))] }
def travLinMaybe : SInst := { cls := 10, «for» := "linear Maybe", head := lin MaybeC, methods := [(["f", "m"], caseMaybe .open "m" nothing "x" (just (call "f" ["x"])))] }
def monadMaybe : SInst := { cls := 9, «for» := "Maybe", head := MaybeC, methods := [
  (["x"], just "x"), (["m", "f"], caseMaybe .view "m" nothing "x" (call "f" ["x"]))] }
def monadList : SInst := { cls := 9, «for» := "List", head := ListC, methods := [
  (["x"], cons "x" nil),
  (["xs", "f"], viewList "xs" nil "x" "xt" (call "appended" [call "f" ["x"], call "bind" ["xt", "f"]]))] }
def foldList : SInst := { cls := 11, «for» := "List", head := ListC, methods := [(["f", "z", "xs"],
  viewList "xs" "z" "x" "xt" (call "fold" ["f", call "f" ["z", "x"], "xt"]))] }
def foldLinList : SInst := { foldList with «for» := "linear List", head := lin ListC }

/-! What waits: Gen e a stands in for a Stream or a Parser. -/

def waiting (t : Src) : Src := .case .view "g" "Gen" ["h"] (.con "Gen" [lam ["i"] t]) "NoGen" [] (.con "NoGen" [])
/-- S.traverse : (a ->e b, Stream e a) -> Stream e b. The last arrow has no e: nothing is run. -/
def genTraverse : SFun := {
  name := "genTraverse", ps := o (fn (o a) b e) (o (Gen e a)), r := Gen e b, args := ["f", "g"],
  body := waiting (call "f" [call "h" ["i"]]) }
/-- Its map is its traverse too. -/
def mapGen : SInst := viaTraverse "genTraverse" "Gen" (.eapp (.con 6) e)
def monadGen : SInst := { cls := 9, «for» := "Gen", head := .eapp (.con 6) e, methods := [
  (["x"], .con "Gen" [lam ["i"] "x"]),
  (["g", "f"], waiting (.lett "x" (call "h" ["i"]) (.lett "k" (call "f" ["x"]) (.case .view "k" "Gen" ["j"] (call "j" ["i"]) "NoGen" [] .error))))] }

def proposal (fs : List SFun) (is : List SInst) : Source :=
  { datas, classes := proposed, funs := lib ++ [appended, genTraverse] ++ fs,
    insts := insts ++ [viaTraverse "traverse" "List" ListC, viaTraverse "traverse" "Maybe" MaybeC, viaTraverse "traverse" "linear List" (lin ListC),
      viaTraverse "traverse" "linear Maybe" (lin MaybeC), mapGen, travList, travMaybe, travLinList, travLinMaybe,
      monadMaybe, monadList, monadGen, foldList, foldLinList] ++ is }
def ok' (fs : List SFun) (is : List SInst := []) : Bool := verdict (proposal fs is) == .accepted
def refused' (who : String) (fs : List SFun) (is : List SInst := []) : Bool := verdict (proposal fs is) == .refused [who]
def untyped' (fs : List SFun) (is : List SInst := []) : Bool := match verdict (proposal fs is) with | .untyped _ => true | _ => false
def runs' (fs : List SFun) (is : List SInst := []) : String := runMain (proposal fs is) "main"
/-- Why it was refused, for looking at with #eval. -/
def why (fs : List SFun) (is : List SInst := []) : String := match verdict (proposal fs is) with | .untyped e => s!"untyped {e}" | .refused r => s!"refused {r}" | .accepted => "ok"

#guard ok' []

/-! ## One generic function, for a List, a linear List and what waits -/

def overTwo : SFun := {
  name := "overTwo", any := [0], preds := [pfunctor a], ps := o (fn (o .int) .int) (o (a # .int)), r := a # .int, args := ["f", "xs"],
  body := call "pmap" ["f", call "pmap" ["f", "xs"]] }
def ones : SFun := { name := "ones", ps := .nil, r := lin ListC # .int, args := [], body := cons 1 (cons 2 nil) }
def runG : SFun := {
  name := "runG", ps := o (Gen e a), ε := e, r := a, args := ["g"], body := .case .view "g" "Gen" ["f"] (call "f" [3]) "NoGen" [] .error }
def overAll : SFun := main (.lett "l" (call "length" [call "overTwo" [inc, list [1, 2]]]) (.lett "m" (call "sum" [call "overTwo" [inc, call "ones" []]])
  (.lett "g" (call "runG" [call "overTwo" [inc, .con "Gen" [lam ["x"] (.say "x")]]]) (.arith false "l" (.arith false "m" "g")))))
#guard ok' [overTwo, ones, runG, sum, overAll]
#guard runs' [overTwo, ones, runG, sum, overAll] == "11, said [3], holds 0"
-- It uses each thing once whether that's linear or not, as f might be. This one doesn't.
#guard ok' [{ overTwo with body := .lett "ys" (call "pmap" ["f", "xs"]) (call "pmap" ["f", "xs"]) }] == false

/-! ## Effects: traverse now, and for what waits, later -/

-- A map doesn't have any.
#guard ok' [main (call "length" [call "pmap" [lam ["x"] (.say "x"), list [1, 2]]])] == false
#guard ok' [main (call "length" [call "traverse" [lam ["x"] (.say "x"), list [1, 2]]])]
#guard runs' [main (call "length" [call "traverse" [lam ["x"] (.say "x"), list [1, 2]]])] == "2, said [1, 2], holds 0"
-- Nothing is said if it's never run.
def unrun (r : Src) : SFun := main (.lett "g" (call "genTraverse" [lam ["x"] (.say "x"), .con "Gen" [lam ["x"] "x"]]) r)
#guard runs' [runG, unrun 7] == "7, said [], holds 0"
#guard runs' [runG, unrun (call "runG" ["g"])] == "0, said [3], holds 0"
-- What waits can't be in Traverse, whose effects are now.
#guard refused' "Traverse Gen" [] [{ cls := 10, «for» := "Gen", head := .eapp (.con 6) e, methods := [(["f", "g"], waiting (call "f" [call "h" ["i"]]))] }]

/-! ## An element can be linear only if its container is -/

def openEach : SFun := {
  name := "openEach", ps := o (lin ListC # .int), ε := IO, r := lin ListC # File, args := ["xs"], body := call "traverse" ["open", "xs"] }
def withEach (r : Src) : SFun := main (.lett "fs" (call "openEach" [call "ones" []]) r)
#guard ok' [ones, sum, openEach, withEach (call "sum" [call "traverse" ["close", "fs"]])]
#guard runs' [ones, sum, openEach, withEach (call "sum" [call "traverse" ["close", "fs"]])] == "0, said [1, 2, -1, -1], holds 0"
-- Not a plain List of files.
#guard ok' [main (.lett "fs" (call "traverse" ["open", list [1, 2]]) 0)] == false
-- And they can't be left.
#guard ok' [ones, openEach, withEach 0] == false
-- An instance for a List can use an element twice, and one for a linear List can't.
def twiceList (how : Src → Src → String → String → Src → Src) (head : Ty) : SInst := { cls := 10, «for» := "again", head, methods := [(["f", "xs"],
  how "xs" nil "x" "xt" (.lett "y" (call "f" ["x"]) (.lett "z" (call "f" ["x"]) (cons "y" (cons "z" (call "traverse" ["f", "xt"]))))))] }
#guard ok' [] [twiceList viewList ListC]
#guard refused' "Traverse again" [] [twiceList openList (lin ListC)]
-- Code for any f can be given a List, so what's in it is ordinary there, whatever the function says of its own a.
def bothEach (any : List Nat) : SFun := {
  name := "bothEach", any, preds := [trav a], ps := o (fn (o .int) b e) (o (fn (o b) .int e) (o (a # .int))), ε := e, r := a # .int, args := ["f", "g", "xs"],
  body := call "traverse" ["g", call "traverse" ["f", "xs"]] }
#guard ok' [bothEach [0]]
#guard refused' "bothEach" [bothEach [0, 1]]
#guard refused' "main" [ones, sum, bothEach [0], main (call "sum" [call "bothEach" ["open", "close", call "ones" []]])]

/-! ## Foldable, of either kind -/

def addSize : Src := lam ["n", "f"] (.lett "k" (call "size" ["f"]) (.arith false "n" "k"))
def sizes (close : Bool) : SFun := withEach (.lett "n" (call "fold" [addSize, 0, "fs"])
  (if close then .lett "ns" (call "traverse" ["close", "fs"]) (seq [.drop "ns"] "n") else "n"))
#guard ok' [ones, openEach, sizes true]
#guard runs' [ones, openEach, sizes true] == "3, said [1, 2, 100, 100, -1, -1], holds 0"
-- What it's given is only viewed, so files have still to be closed.
#guard refused' "main" [ones, openEach, sizes false]

/-! ## A Set's map needs an Ord, which Functor's doesn't give it -/

def insertOrd : SFun := {
  name := "insertOrd", preds := [ord a], ps := o a (o (List' a)), r := List' a, args := ["x", "ys"],
  body := viewList "ys" (cons "x" nil) "y" "yt" (.ifz (call "lt" ["x", "y"]) (cons "x" "ys") (cons "y" (call "insertOrd" ["x", "yt"]))) }
def setMap : SFun := {
  name := "setMap", preds := [ord b], ps := o (fn (o a) b e) (o (List' a)), ε := e, r := List' b, args := ["f", "s"],
  body := viewList "s" nil "x" "xt" (.lett "y" (call "f" ["x"]) (call "insertOrd" ["y", call "setMap" ["f", "xt"]])) }
#guard ok' [insertOrd, setMap]
#guard untyped' [insertOrd, { setMap with preds := [] }]

/-! ## No Monad of linear things

    The class and its instance are fine. But to use two of them takes a function that has the first
    one's file, and functions can't have anything linear. -/

def linMaybe : SInst := { cls := 12, «for» := "linear Maybe", head := lin MaybeC, methods := [
  (["x"], just "x"), (["m", "f"], caseMaybe .open "m" nothing "x" (call "f" ["x"]))] }
#guard ok' [] [linMaybe]
def pairUp (any : List Nat) : SFun := {
  name := "pairUp", any, preds := [linMonad a], ps := o (a # b) (o (fn (o b) (a # b) e) (o b)), ε := e, r := a # lin (Pair b b), args := ["m", "g", "z"],
  body := call "lbind" ["m", lam ["x"] (call "lone" [.con "Pair" ["x", "z"]])] }
#guard refused' "pairUp" [pairUp [0, 1]]
#guard ok' [pairUp [0]]

/-- Instead, `open`. All of them, or none: what's left when one fails has to be dropped. -/
def tryTraverse (caps : List (Nat × Cap)) : SFun := {
  name := "tryTraverse", any := [0, 1], caps, ps := o (fn (o a) (lin MaybeC # b) e) (o (lin ListC # a)), ε := e, r := lin MaybeC # (lin ListC # b), args := ["f", "xs"],
  body := openList "xs" (just nil) "x" "xt" (caseMaybe .open (call "f" ["x"]) (seq [.drop "xt"] nothing) "y"
    (caseMaybe .open (call "tryTraverse" ["f", "xt"]) (seq [.drop "y"] nothing) "ys" (just (cons "y" "ys")))) }
#guard ok' [tryTraverse [(0, .drop), (1, .drop)]]
#guard refused' "tryTraverse" [tryTraverse [(1, .drop)]]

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

def List' (t : Ty) : Ty := .data 0 (o t)
def Maybe (t : Ty) : Ty := .data 1 (o t)
def Pair (s t : Ty) : Ty := .data 2 (o s (o t))
def File : Ty := .data 3 .nil
def Buf : Ty := .data 4 .nil
def LList (t : Ty) : Ty := .data 5 (o t)
def Gen (ε : Eff) (t : Ty) : Ty := .data 6 (.earg ε (o t))
def Cell : Ty := .data 7 .nil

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
  { lin := true, c := "Cell", t := o .int, c' := "NoCell", f := .nil }]

def v := Src.v
instance : Coe String Src := ⟨.v⟩
instance : OfNat Src n := ⟨.n n⟩
def call (f : String) (xs : List Src) : Src := .call none f xs
def callAt (k f : String) (xs : List Src) : Src := .call (some k) f xs
def nil : Src := .con "Nil" []
def cons (x y : Src) : Src := .con "Cons" [x, y]
def list (xs : List Int) : Src := xs.foldr (fun x r => cons (.n x) r) nil
def lam (xs : List String) (t : Src) : Src := .lam false (xs.map (false, ·)) t
def caseList (s : Src) (n : Src) (x xt : String) (t : Src) : Src := .case s "Nil" [] n "Cons" [x, xt] t
def seq (xs : List Src) (r : Src) : Src := xs.foldr (fun x r => .lett "_" x r) r

/-! ## A small library -/

def lib : List SFun := [
  { name := "foldl", ps := o (fn (o b (o a)) b e) (o b (o (List' a))), ε := e, r := b, args := ["f", "z", "xs"],
    body := caseList "xs" "z" "x" "xt" (call "foldl" ["f", call "f" ["z", "x"], "xt"]) },
  { name := "revOnto", ps := o (List' a) (o (List' a)), r := List' a, args := ["xs", "ys"],
    body := caseList "xs" "ys" "x" "xt" (call "revOnto" ["xt", cons "x" "ys"]) },
  { name := "reverse", ps := o (List' a), r := List' a, args := ["xs"], body := call "revOnto" ["xs", nil] },
  -- uses each element once, so it does for linear ones too
  { name := "map", ps := o (fn (o a) b e) (o (List' a)), ε := e, r := List' b, args := ["f", "xs"],
    body := caseList "xs" nil "x" "xt" (cons (call "f" ["x"]) (call "map" ["f", "xt"])) },
  { name := "filter", caps := [(0, .drop)], ps := o (fn (w a) .int e) (o (List' a)), ε := e, r := List' a, args := ["f", "xs"],
    body := caseList "xs" nil "x" "xt"
      (.ifz (call "f" ["x"]) (.lett "_" (.drop "x") (call "filter" ["f", "xt"])) (cons "x" (call "filter" ["f", "xt"]))) },
  { name := "swap", ps := o a (o b), r := Pair b a, args := ["x", "y"], body := .con "Pair" ["y", "x"] },
  { name := "length", ps := w (List' a), r := .int, args := ["xs"],
    body := caseList "xs" 0 "x" "xt" (.add 1 (call "length" ["xt"])) },
  { name := "first", caps := [(0, .dup)], ps := w (List' a), r := Maybe a, args := ["xs"],
    body := caseList "xs" (.con "Nothing" []) "x" "xt" (.con "Just" ["x"]) },
  -- files
  { name := "open", ps := o .int, ε := IO, r := File, args := ["path"], body := .lett "_" (.say "path") (.con "File" ["path"]) },
  { name := "size", ps := w File, ε := IO, r := .int, args := ["h"],
    body := .case "h" "File" ["n"] (.lett "_" (.say 100) "n") "NoFile" [] 0 },
  { name := "close", ps := o File, ε := IO, r := .int, args := ["h"],
    body := .case "h" "File" ["n"] (.say (.n (-1))) "NoFile" [] 0 },
  { name := "bracket", ps := o (fn .nil a e) (o (fn (o a) .int e) (w (lfn (w a) b e))), ε := e, r := b, args := ["open", "close", "use"],
    body := .lett "h" (call "open" []) (.lett "x" (call "use" ["h"]) (.lett "_" (call "close" ["h"]) "x")) },
  -- linear lists
  { name := "fromList", ps := o (List' a), r := LList a, args := ["xs"],
    body := caseList "xs" (.con "LNil" []) "x" "xt" (.con "LCons" ["x", call "fromList" ["xt"]]) },
  { name := "lsum", ps := w (LList .int), r := .int, args := ["xs"],
    body := .case "xs" "LNil" [] 0 "LCons" ["x", "xt"] (.add "x" (call "lsum" ["xt"])) } ]

def main (t : Src) (r : Ty := .int) (ε : Eff := IO) : SFun := { name := "main", ps := .nil, ε, r, args := [], body := t }

def ok (fs : List SFun) : Bool := verdict datas (lib ++ fs) == .accepted
/-- The checker refuses it, and it's this function that it refuses. -/
def refused (who : String) (fs : List SFun) : Bool := verdict datas (lib ++ fs) == .refused [who]
/-- Inference does. -/
def untyped (fs : List SFun) : Bool := match verdict datas (lib ++ fs) with | .untyped _ => true | _ => false
def runs (fs : List SFun) : String := runMain datas (lib ++ fs) "main"

#guard ok []

/-! ## Arenas -/

def add : Src := lam ["x", "y"] (.add "x" "y")
def total : SFun := {
  name := "total", ps := o (List' .int), r := .int, args := ["xs"],
  body := .arena "tmp" (call "foldl" [add, 0, callAt "tmp" "reverse" ["xs"]]) }
def reversed : SFun := {
  name := "reversed", ps := o (List' .int), r := List' .int, args := ["xs"],
  body := .arena "tmp" (.copy (callAt "tmp" "reverse" ["xs"])) }
#guard ok [total, reversed, main (call "total" [call "reversed" [list [1, 2, 3]]])]
#guard runs [total, reversed, main (call "total" [call "reversed" [list [1, 2, 3]]])] == "6, said [], holds 0"

/-- A block in a generic function. Copy isn't enough: what was copied is still there, and
    an `a` might be linear, so it asks for Dup as well. -/
def gen : SFun := {
  name := "gen", caps := [(0, .copy), (0, .dup)], ps := o (List' a), r := List' a, args := ["xs"],
  body := .arena "tmp" (.copy (callAt "tmp" "reverse" ["xs"])) }
#guard ok [gen]
#guard refused "gen" [{ gen with caps := [(0, .copy)] }]
#guard refused "gen" [{ gen with caps := [(0, .dup)] }]

/-- A closure can use an arena that it's in. -/
def inside : SFun := main (.arena "tmp" (call "foldl" [lam ["z", "x"] (.add "z" (call "length" [callAt "tmp" "reverse" [cons "x" nil]])), 0, list [5, 6]]))
#guard ok [inside]
#guard runs [inside] == "2, said [], holds 0"

def leak : SFun := { reversed with name := "leak", body := .arena "tmp" (callAt "tmp" "reverse" ["xs"]) }
#guard refused "leak" [leak]
#guard runs [leak, main (call "length" [call "leak" [list [1, 2]]])] == "fault"
/-- Hidden in something else, in a function, or in something linear. -/
def hidden : SFun := { leak with name := "hidden", r := Maybe (List' .int), body := .arena "tmp" (.con "Just" [callAt "tmp" "reverse" ["xs"]]) }
def hiddenFn : SFun := { leak with name := "hiddenFn", r := fn (o .int) .int, body := .arena "tmp" (.lett "ys" (callAt "tmp" "reverse" ["xs"]) (lam ["k"] (.add "k" (call "length" ["ys"])))) }
def hiddenLin : SFun := { leak with name := "hiddenLin", r := Buf, body := .arena "tmp" (.con "Buf" [callAt "tmp" "reverse" ["xs"]]) }
#guard refused "hidden" [hidden]
#guard refused "hiddenFn" [hiddenFn]
#guard runs [hiddenFn, main (.lett "g" (call "hiddenFn" [list [1]]) (call "g" [1]))] == "fault"
#guard refused "hiddenLin" [hiddenLin]
/-- Something linear with nothing ordinary in it can leave. -/
def cellOut : SFun := main (.lett "c" (.arena "tmp" (.con "Cell" [call "length" [callAt "tmp" "reverse" [list [1, 2]]]])) (.case "c" "Cell" ["n"] "n" "NoCell" [] 0))
#guard ok [cellOut]
#guard runs [cellOut] == "2, said [], holds 0"
/-- Refused, though it's safe: the function isn't in the arena, but its type doesn't say so. -/
def adder : SFun := {
  name := "adder", ps := o .int, r := fn (o .int) .int, args := ["n"], body := .arena "tmp" (lam ["k"] (.add "k" "n")) }
#guard refused "adder" [adder]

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

/-! ## Type variables -/

#guard refused "twice" [{ name := "twice", ps := o a, r := Pair a a, args := ["x"], body := .con "Pair" ["x", "x"] }]
def dupd : SFun := {
  name := "dupd", caps := [(0, .dup)], ps := o a, r := Pair a a, args := ["x"], body := .con "Pair" ["x", "x"] }
#guard ok [dupd, main (call "dupd" [1]) (Pair .int .int) []]
#guard refused "main" [dupd, main (.lett "f" (call "open" [1]) (.case (call "dupd" ["f"]) "Pair" ["x", "y"] (seq [call "close" ["x"]] (call "close" ["y"])) "NoPair" [] 0))]
#guard refused "ignore" [{ name := "ignore", ps := o a, r := .int, args := ["x"], body := 0 }]
#guard refused "filter2" [{ (lib[4]!) with name := "filter2", caps := [] }]
#guard refused "peek" [{ (lib[7]!) with name := "peek", caps := [] }]
/-- map opens and closes a list of files, with nothing said of it in its type. -/
def files : SFun := main (call "foldl" [add, 0, call "map" ["close", call "map" ["open", list [1, 2]]]])
#guard ok [files]
#guard runs [files] == "0, said [1, 2, -1, -1], holds 0"
-- filter needs Drop, which files haven't.
#guard refused "main" [main (call "foldl" [add, 0, call "map" ["close", call "filter" [.lam false [(true, "f")] 1, call "map" ["open", list [1]]]]])]

/-! ## Effects -/

def pureMap : SFun := {
  name := "pureMap", ps := o (List' .int), r := List' .int, args := ["xs"], body := call "map" [lam ["x"] (.add "x" 1), "xs"] }
def noisyMap : SFun := { pureMap with name := "noisyMap", body := call "map" [lam ["x"] (.say "x"), "xs"] }
#guard ok [pureMap]
#guard refused "noisyMap" [noisyMap]
#guard ok [{ noisyMap with ε := IO }]
/-- An effect kept in a data type. -/
def runGen : SFun := {
  name := "runGen", ps := o (Gen e a), ε := e, r := a, args := ["g"], body := .case "g" "Gen" ["f"] (call "f" [3]) "NoGen" [] .error }
#guard ok [runGen, main (call "runGen" [.con "Gen" [lam ["x"] (.say "x")]])]
#guard refused "main" [runGen, main (call "runGen" [.con "Gen" [lam ["x"] (.say "x")]]) .int []]
#guard ok [runGen, main (call "runGen" [.con "Gen" [lam ["x"] "x"]]) .int []]

/-! ## Views and closures -/

def escape : SFun := {
  name := "escape", ps := w (LList a), r := LList a, args := ["x"], body := "x" }
#guard refused "escape" [escape]
#guard refused "store" [{ escape with name := "store", r := Maybe (LList a), body := .con "Just" ["x"] }]
-- A view of something ordinary makes no difference.
#guard ok [{ escape with ps := w (List' .int), r := List' .int }]
def later : SFun := {
  name := "later", ps := o File, r := fn .nil .int IO, args := ["file"], body := lam [] (call "close" ["file"]) }
#guard refused "later" [later]

def withFile : SFun := main (call "bracket" [lam [] (call "open" [7]), "close", "size"])
#guard ok [withFile]
#guard runs [withFile] == "7, said [7, 100, -1], holds 0"
/-- Two files at once: the inner function has a view of the outer file. -/
def nested (loc : Bool) : SFun := main (call "bracket" [lam [] (call "open" [1]), "close", .lam loc [(true, "src")]
  (call "bracket" [lam [] (call "open" [2]), "close", .lam loc [(true, "dst")] (.add (call "size" ["src"]) (call "size" ["dst"]))])])
#guard ok [nested true]
#guard runs [nested true] == "3, said [1, 2, 100, 100, -1, -1], holds 0"
#guard refused "main" [nested false]
/-- A block's own file, lent to a function made there. -/
def lent : SFun := main (.lett "f" (call "open" [5]) (.lett "n" (.lend "f" (call "bracket" [lam [] (call "open" [6]), "close", .lam true [(true, "g")] (call "size" ["f"])]))
  (seq [call "close" ["f"]] "n")))
#guard ok [lent]
#guard runs [lent] == "5, said [5, 6, 100, -1, -1], holds 0"

/-- What brackets give can't have the file in it, -/
def smuggle : SFun := main (.lett "g" (call "bracket" [lam [] (call "open" [1]), "close", .lam true [(true, "src")] (lam [] (call "size" ["src"]))]) (call "g" []))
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

/-! ## All at once -/

/-- A file for each number, sizes gathered in an arena, a view captured, and an effect
    that comes from what's given. -/
def everything : SFun := main (.lett "log" (call "open" [9]) (.lett "n" (.lend "log" (.arena "tmp"
    (call "foldl" [add, 0, callAt "tmp" "map" [lam ["p"] (call "bracket" [lam [] (call "open" ["p"]), "close", .lam true [(true, "h")] (call "size" ["h"])]),
      callAt "tmp" "reverse" [list [1, 2]]]]))) (seq [call "close" ["log"]] "n")))
#guard ok [everything]
#guard runs [everything] == "3, said [9, 2, 100, -1, 1, 100, -1, -1], holds 0"

end Core.Examples

-- No sorry, and no axioms but Lean's own.
#print axioms Core.safety
#print axioms Core.accepted_safe

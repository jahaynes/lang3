/-
  Sorting, searching, coding and so on, mostly with linear data. They're the samples in the
  "lang3 by example" doc, as near as this core has: with numbers for Bytes, and only + and - on them.
  Each is accepted, gives the right answer, and leaves nothing linear behind.
-/
import Examples
namespace Core.Algorithms
open Core.Examples

/-! ## Data

Constructors have their own names, so a tree's leaf is a Tip, as Examples has a Leaf. -/

/-- How many data types there are. The linear twin of each is this much further on. -/
abbrev N := 23
def ord' (d : Nat) : Ty := .con d
def twin (d : Nat) : Ty := .con (d + N)
def LL (t : Ty) : Ty := twin 0 # t
def LMaybe (t : Ty) : Ty := twin 1 # t
def LPair (s t : Ty) : Ty := twin 2 # s # t
def Tree (k v : Ty) : Ty := ord' 10 # k # v
def LTree (k v : Ty) : Ty := twin 10 # k # v
def LHeap (t : Ty) : Ty := twin 11 # t
def Popped (t : Ty) : Ty := ord' 12 # t
def At : Ty := ord' 13
def Edge : Ty := ord' 14
def Queue (t : Ty) : Ty := ord' 15 # t
def Took (t : Ty) : Ty := ord' 16 # t
def Cursor (t : Ty) : Ty := ord' 17 # t
def LHuffman : Ty := twin 18
def Weighed : Ty := ord' 19
def Expr : Ty := ord' 20
def LExpr : Ty := twin 20
def Road : Ty := ord' 21
def LTriple (s t u : Ty) : Ty := twin 22 # s # t # u
def Graph : Ty := Tree .int (List' Edge)

def more : List SData := [
  { effs := [false, false], c := "Branch", t := o a (o b (o (Tree a b) (o (Tree a b)))), c' := "Tip", f := .nil },
  { effs := [false], c := "Top", t := o a (o (ord' 11 # a) (o (ord' 11 # a))), c' := "Empty", f := .nil },
  { effs := [false], lin := true, c := "Popped", t := o a (o (LHeap a)), c' := "Done", f := .nil },
  -- a distance, and the place that's that far
  { lin := true, c := "At", t := o .int (o .int), c' := "NoAt", f := .nil },
  -- to a place, and how far it is
  { c := "Edge", t := o .int (o .int), c' := "NoEdge", f := .nil },
  { effs := [false], lin := true, c := "Queue", t := o (LL a) (o (LL a)), c' := "NoQueue", f := .nil },
  { effs := [false], lin := true, c := "Took", t := o At (o a), c' := "None", f := .nil },
  { effs := [false], lin := true, c := "Cursor", t := o (LL a) (o (LL a)), c' := "NoCursor", f := .nil },
  { c := "Symbol", t := o .int, c' := "Split", f := o (ord' 18) (o (ord' 18)) },
  { lin := true, c := "Weighed", t := o .int (o (twin 18)), c' := "NoWeighed", f := .nil },
  -- Op 0 is +, and 1 is *. An Op 2 stands for a variable.
  { c := "Num", t := o .int, c' := "Op", f := o .int (o (ord' 20) (o (ord' 20))) },
  { lin := true, c := "Road", t := o .int (o .int (o .int)), c' := "NoRoad", f := .nil },
  { effs := [false, false, false], c := "Triple", t := o a (o b (o c)), c' := "NoTriple", f := .nil }]

def con (c : String) (xs : List Src) : Src := .con c xs
def tip : Src := con "Tip" []
def empty : Src := con "Empty" []
def pair (x y : Src) : Src := con "Pair" [x, y]
/-- Each of these has only the one constructor, so its other one never comes up. -/
def one (how : How) (s : Src) (c : String) (xs : List String) (t : Src) : Src :=
  .case how s c xs t s!"No{c}" [] .error
def openPair (s : Src) (x y : String) (t : Src) : Src := one .open s "Pair" [x, y] t
def lt (x y t f : Src) : Src := .ifz (call "lt" [x, y]) t f
def same (x y t f : Src) : Src := .ifz (.arith true x y) t f
def plus (x y : Src) : Src := .arith false x y
def openCursor (t : Src) : Src := one .open "c" "Cursor" ["before", "after"] t
/-- If it's a number. The answer is linear, so it's freed as it's looked at. -/
def ifNumber (e : Src) (n : String) (t f : Src) : Src := .case .open (call "number" [e]) "Just" [n] t "Nothing" [] f
/-- `class Frontier f`. -/
def fr (f : Ty) : Pred := (8, f)

/-! ## Lists -/

def lists : List SFun := [
  { name := "onto", any := [0], ps := o (LL a) (o (LL a)), r := LL a, args := ["xs", "ys"],
    body := openList "xs" "ys" "x" "xt" (call "onto" ["xt", cons "x" "ys"]) },
  { name := "split", any := [0], ps := o (LL a), r := LPair (LL a) (LL a), args := ["xs"],
    body := openList "xs" (pair nil nil) "x" "xt" (openPair (call "split" ["xt"]) "p" "q" (pair (cons "x" "q") "p")) },
  { name := "merge", any := [0], preds := [ord a], ps := o (LL a) (o (LL a)), r := LL a, args := ["xs", "ys"],
    body := openList "xs" "ys" "x" "xt" (openList "ys" (cons "x" "xt") "y" "yt"
      (lt "y" "x" (cons "y" (call "merge" [cons "x" "xt", "yt"])) (cons "x" (call "merge" ["xt", cons "y" "yt"])))) },
  { name := "sort", any := [0], preds := [ord a], ps := o (LL a), r := LL a, args := ["xs"],
    body := openList "xs" nil "x" "xt" (openList "xt" (cons "x" nil) "y" "yt" (openPair (call "split" ["yt"]) "p" "q"
      (call "merge" [call "sort" [cons "x" "p"], call "sort" [cons "y" "q"]]))) },
  { name := "foldView", any := [0, 1], ps := o (fn (o b (w a)) b e) (o b (w (List' a))), ε := e, r := b, args := ["f", "z", "xs"],
    body := viewList "xs" "z" "x" "xt" (call "foldView" ["f", call "f" ["z", "x"], "xt"]) },
  { name := "foldOpen", any := [0, 1], ps := o (fn (o b (o a)) b e) (o b (o (LL a))), ε := e, r := b, args := ["f", "z", "xs"],
    body := openList "xs" "z" "x" "xt" (call "foldOpen" ["f", call "f" ["z", "x"], "xt"]) },
  { name := "mapOpen", any := [0, 1], ps := o (fn (o a) b e) (o (LL a)), ε := e, r := LL b, args := ["f", "xs"],
    body := openList "xs" nil "x" "xt" (cons (call "f" ["x"]) (call "mapOpen" ["f", "xt"])) },
  { name := "reverseL", any := [0], ps := o (LL a), r := LL a, args := ["xs"], body := call "foldOpen" [lam ["ys", "x"] (cons "x" "ys"), nil, "xs"] }]

/-! ## Trees

`contains` gives 0 if it's there. -/

def trees : List SFun := [
  { name := "insert", preds := [ord a], ps := o a (o b (o (LTree a b))), r := LTree a b, args := ["k", "v", "t"],
    body := .case .open "t" "Tip" [] (con "Branch" ["k", "v", tip, tip]) "Branch" ["j", "w", "l", "r"]
      (lt "k" "j" (con "Branch" ["j", "w", call "insert" ["k", "v", "l"], "r"]) (lt "j" "k" (con "Branch" ["j", "w", "l", call "insert" ["k", "v", "r"]]) (con "Branch" ["k", "v", "l", "r"]))) },
  { name := "contains", any := [1], preds := [ord a], ps := w a (w (Tree a b)), r := .int, args := ["k", "t"],
    body := .case .view "t" "Tip" [] 1 "Branch" ["j", "_v", "l", "r"] (lt "k" "j" (call "contains" ["k", "l"]) (lt "j" "k" (call "contains" ["k", "r"]) 0)) },
  { name := "lookupOr", preds := [ord a], ps := o b (w a (w (Tree a b))), r := b, args := ["d", "k", "t"],
    body := .case .view "t" "Tip" [] "d" "Branch" ["j", "v", "l", "r"] (lt "k" "j" (call "lookupOr" ["d", "k", "l"]) (lt "j" "k" (call "lookupOr" ["d", "k", "r"]) "v")) },
  { name := "count", preds := [ord a], ps := o a (o (LTree a .int)), r := LTree a .int, args := ["k", "t"],
    body := .case .open "t" "Tip" [] (con "Branch" ["k", 1, tip, tip]) "Branch" ["j", "n", "l", "r"]
      (lt "k" "j" (con "Branch" ["j", "n", call "count" ["k", "l"], "r"]) (lt "j" "k" (con "Branch" ["j", "n", "l", call "count" ["k", "r"]]) (con "Branch" ["j", .arith false "n" 1, "l", "r"]))) },
  { name := "tally", preds := [ord a], ps := w (List' a), r := LTree a .int, args := ["xs"], body := call "foldView" [lam ["t", "x"] (call "count" ["x", "t"]), tip, "xs"] },
  { name := "remove", any := [1], preds := [ord a], ps := w a (o (LTree a b)), r := LPair (LMaybe b) (LTree a b), args := ["k", "t"],
    body := .case .open "t" "Tip" [] (pair (con "Nothing" []) tip) "Branch" ["j", "v", "l", "r"]
      (lt "k" "j" (openPair (call "remove" ["k", "l"]) "found" "rest" (pair "found" (con "Branch" ["j", "v", "rest", "r"])))
        (lt "j" "k" (openPair (call "remove" ["k", "r"]) "found" "rest" (pair "found" (con "Branch" ["j", "v", "l", "rest"]))) (pair (con "Just" ["v"]) (call "glue" ["l", "r"])))) },
  { name := "glue", any := [1], ps := o (LTree a b) (o (LTree a b)), r := LTree a b, args := ["l", "r"],
    body := .case .open "r" "Tip" [] "l" "Branch" ["k", "v", "m", "s"] (one .open (call "least" ["k", "v", "m", "s"]) "Triple" ["j", "w", "rest"] (con "Branch" ["j", "w", "l", "rest"])) },
  { name := "least", any := [1], ps := o a (o b (o (LTree a b) (o (LTree a b)))), r := LTriple a b (LTree a b), args := ["k", "v", "l", "r"],
    body := .case .open "l" "Tip" [] (con "Triple" ["k", "v", "r"]) "Branch" ["j", "w", "m", "s"] (one .open (call "least" ["j", "w", "m", "s"]) "Triple" ["i", "u", "rest"] (con "Triple" ["i", "u", con "Branch" ["k", "v", "rest", "r"]])) },
  { name := "addTo", any := [1], preds := [ord a], ps := o a (o b (o (LTree a (LL b)))), r := LTree a (LL b), args := ["k", "v", "t"],
    body := .case .open "t" "Tip" [] (con "Branch" ["k", cons "v" nil, tip, tip]) "Branch" ["j", "vs", "l", "r"]
      (lt "k" "j" (con "Branch" ["j", "vs", call "addTo" ["k", "v", "l"], "r"]) (lt "j" "k" (con "Branch" ["j", "vs", "l", call "addTo" ["k", "v", "r"]]) (con "Branch" ["j", cons "v" "vs", "l", "r"]))) },
  { name := "groupBy", any := [1], preds := [ord a], ps := o (fn (w b) a e) (o (LL b)), ε := e, r := LTree a (LL b), args := ["f", "xs"],
    body := call "foldOpen" [lam ["t", "x"] (.lett "k" (call "f" ["x"]) (call "addTo" ["k", "x", "t"])), tip, "xs"] }]

/-! ## Heaps -/

def heaps : List SFun := [
  { name := "join", any := [0], preds := [ord a], ps := o (LHeap a) (o (LHeap a)), r := LHeap a, args := ["g", "h"],
    body := .case .open "g" "Empty" [] "h" "Top" ["x", "l", "r"] (.case .open "h" "Empty" [] (con "Top" ["x", "l", "r"]) "Top" ["y", "m", "s"]
      (lt "y" "x" (con "Top" ["y", call "join" ["s", con "Top" ["x", "l", "r"]], "m"]) (con "Top" ["x", call "join" ["r", con "Top" ["y", "m", "s"]], "l"]))) },
  { name := "push", any := [0], preds := [ord a], ps := o a (o (LHeap a)), r := LHeap a, args := ["x", "h"], body := call "join" [con "Top" ["x", empty, empty], "h"] },
  { name := "pop", any := [0], preds := [ord a], ps := o (LHeap a), r := Popped a, args := ["h"],
    body := .case .open "h" "Empty" [] (con "Done" []) "Top" ["x", "l", "r"] (con "Popped" ["x", call "join" ["l", "r"]]) },
  { name := "fill", any := [0], preds := [ord a], ps := o (LL a) (o (LHeap a)), r := LHeap a, args := ["xs", "h"], body := openList "xs" "h" "x" "xt" (call "fill" ["xt", call "push" ["x", "h"]]) },
  { name := "drain", any := [0], preds := [ord a], ps := o (LHeap a), r := LL a, args := ["h"],
    body := .case .open (call "pop" ["h"]) "Done" [] nil "Popped" ["x", "rest"] (cons "x" (call "drain" ["rest"])) }]

/-! ## Searching a graph, by whatever it keeps places in -/

def graphs : List SFun := [
  { name := "addAll", any := [0], preds := [fr a], ps := o .int (w (List' Edge) (o (a # At))), r := a # At, args := ["d", "es", "q"],
    body := viewList "es" "q" "e" "et" (one .case "e" "Edge" ["to", "far"] (call "addAll" ["d", "et", call "add" [con "At" [.arith false "d" "far", "to"], "q"]])) },
  { name := "leave", any := [0], preds := [fr a], ps := o .int (o .int (w Graph (o (a # At)))), r := a # At, args := ["n", "d", "g", "q"],
    body := .case .view "g" "Tip" [] "q" "Branch" ["m", "es", "l", "r"] (lt "n" "m" (call "leave" ["n", "d", "l", "q"]) (lt "m" "n" (call "leave" ["n", "d", "r", "q"]) (call "addAll" ["d", "es", "q"]))) },
  { name := "search", any := [0], preds := [fr a], ps := w Graph (o (a # At) (o (LTree .int .int))), r := LTree .int .int, args := ["g", "q", "done"],
    body := .case .open (call "take" ["q"]) "None" [] "done" "Took" ["at", "rest"] (one .open "at" "At" ["d", "n"]
      (.ifz (call "contains" ["n", "done"]) (call "search" ["g", "rest", "done"]) (call "search" ["g", call "leave" ["n", "d", "g", "rest"], call "insert" ["n", "d", "done"]]))) }]

/-! ## A cursor in a list -/

def cursors : List SFun := [
  { name := "right", any := [0], ps := o (Cursor a), r := Cursor a, args := ["c"], body := openCursor (openList "after" (con "Cursor" ["before", nil]) "x" "rest" (con "Cursor" [cons "x" "before", "rest"])) },
  { name := "left", any := [0], ps := o (Cursor a), r := Cursor a, args := ["c"], body := openCursor (openList "before" (con "Cursor" [nil, "after"]) "x" "rest" (con "Cursor" ["rest", cons "x" "after"])) },
  { name := "type", any := [0], ps := o a (o (Cursor a)), r := Cursor a, args := ["x", "c"], body := openCursor (con "Cursor" [cons "x" "before", "after"]) },
  { name := "backspace", any := [0], caps := [(0, .drop)], ps := o (Cursor a), r := Cursor a, args := ["c"], body := openCursor (openList "before" (con "Cursor" [nil, "after"]) "x" "rest" (seq [.drop "x"] (con "Cursor" ["rest", "after"]))) },
  { name := "finish", any := [0], ps := o (Cursor a), r := LL a, args := ["c"], body := openCursor (call "onto" ["before", "after"]) }]

/-! ## Huffman coding

A code is a number with a 1 in front. -/

def huffman : List SFun := [
  { name := "both", ps := o Weighed (o Weighed), r := Weighed, args := ["x", "y"], body := one .open "x" "Weighed" ["m", "s"] (one .open "y" "Weighed" ["n", "t"] (con "Weighed" [.arith false "m" "n", con "Split" ["s", "t"]])) },
  { name := "build", ps := o (LHeap Weighed), r := LHuffman, args := ["h"],
    body := .case .open (call "pop" ["h"]) "Done" [] .error "Popped" ["x", "rest"] (.case .open (call "pop" ["rest"]) "Done" [] (one .open "x" "Weighed" ["_n", "t"] "t") "Popped" ["y", "more"] (call "build" [call "push" [call "both" ["x", "y"], "more"]])) },
  { name := "codes", ps := o LHuffman (o .int (o (LTree .int .int))), r := LTree .int .int, args := ["t", "code", "found"],
    body := .case .open "t" "Symbol" ["s"] (call "insert" ["s", "code", "found"]) "Split" ["l", "r"] (call "codes" ["r", plus (call "times10" ["code"]) 1, call "codes" ["l", call "times10" ["code"], "found"]]) }]

/-! ## Simplifying an expression -/

def exprs : List SFun := [
  { name := "number", ps := w Expr, r := LMaybe .int, args := ["e"], body := .case .view "e" "Num" ["n"] (con "Just" ["n"]) "Op" ["_op", "_x", "_y"] (con "Nothing" []) },
  { name := "second", ps := o LExpr (o LExpr), r := LExpr, args := ["x", "y"], body := seq [.drop "x"] "y" },
  { name := "product", ps := o .int (o .int), r := .int, args := ["m", "n"], body := .ifz "m" 0 (.arith false "n" (call "product" [.arith true "m" 1, "n"])) },
  { name := "addExpr", ps := o LExpr (o LExpr), r := LExpr, args := ["x", "y"],
    body := ifNumber "x" "m" (ifNumber "y" "n" (seq [.drop "x", .drop "y"] (con "Num" [.arith false "m" "n"])) (.ifz "m" (call "second" ["x", "y"]) (con "Op" [0, "x", "y"])))
      (ifNumber "y" "n" (.ifz "n" (call "second" ["y", "x"]) (con "Op" [0, "x", "y"])) (con "Op" [0, "x", "y"])) },
  { name := "times", ps := o .int (o LExpr (o LExpr)), r := LExpr, args := ["n", "x", "y"], body := .ifz "n" (call "second" ["y", "x"]) (same "n" 1 (call "second" ["x", "y"]) (con "Op" [1, "x", "y"])) },
  { name := "mulExpr", ps := o LExpr (o LExpr), r := LExpr, args := ["x", "y"],
    body := ifNumber "x" "m" (ifNumber "y" "n" (seq [.drop "x", .drop "y"] (con "Num" [call "product" ["m", "n"]])) (call "times" ["m", "x", "y"]))
      (ifNumber "y" "n" (call "times" ["n", "y", "x"]) (con "Op" [1, "x", "y"])) },
  { name := "simplify", ps := o LExpr, r := LExpr, args := ["e"], body := .case .open "e" "Num" ["n"] (con "Num" ["n"]) "Op" ["o", "x", "y"]
      (.ifz "o" (call "addExpr" [call "simplify" ["x"], call "simplify" ["y"]]) (same "o" 1 (call "mulExpr" [call "simplify" ["x"], call "simplify" ["y"]]) (con "Op" ["o", "x", "y"]))) },
  { name := "nodes", ps := w Expr, r := .int, args := ["e"], body := .case .view "e" "Num" ["_n"] 1 "Op" ["_o", "x", "y"] (.arith false 1 (plus (call "nodes" ["x"]) (call "nodes" ["y"]))) }]

/-! ## The shortest roads that join everything -/

def roads : List SFun := [
  { name := "group", ps := o .int (w (Tree .int .int)), r := .int, args := ["x", "g"], body := .lett "y" (call "lookupOr" ["x", "x", "g"]) (same "x" "y" "x" (call "group" ["y", "g"])) },
  { name := "kruskal", ps := o (LHeap Road) (o (LTree .int .int)), r := .int, args := ["h", "g"],
    body := .case .open (call "pop" ["h"]) "Done" [] (seq [.drop "g"] 0) "Popped" ["r", "rest"] (one .open "r" "Road" ["d", "a", "b"]
      (.lett "x" (call "group" ["a", "g"]) (.lett "y" (call "group" ["b", "g"]) (same "x" "y" (call "kruskal" ["rest", "g"]) (.arith false "d" (call "kruskal" ["rest", call "insert" ["x", "y", "g"]])))))) }]

/-! ## Queens

The rows are ordinary, as every column that's tried shares them, with an arena for each. -/

def queens : List SFun := [
  { name := "safe", ps := o .int (o .int (w (List' .int))), r := .int, args := ["c", "d", "ps"],
    body := viewList "ps" 0 "p" "rest" (same "p" "c" 1 (same "p" (.arith false "c" "d") 1 (same "p" (.arith true "c" "d") 1 (call "safe" ["c", .arith false "d" 1, "rest"])))) },
  { name := "place", ps := o .int (o .int (o (List' .int))), r := .int, args := ["n", "rows", "ps"], body := .ifz "rows" 1 (call "columns" ["n", "n", "rows", "ps"]) },
  { name := "columns", ps := o .int (o .int (o .int (o (List' .int)))), r := .int, args := ["n", "c", "rows", "ps"],
    body := .ifz "c" 0 (plus (call "column" ["n", "c", "rows", "ps"]) (call "columns" ["n", .arith true "c" 1, "rows", "ps"])) },
  { name := "column", ps := o .int (o .int (o .int (o (List' .int)))), r := .int, args := ["n", "c", "rows", "ps"], body := .arena "tmp" (callAt "tmp" "further" ["n", "c", "rows", "ps"]) },
  { name := "further", ps := o .int (o .int (o .int (o (List' .int)))), r := .int, args := ["n", "c", "rows", "ps"],
    body := .ifz (call "safe" ["c", 1, "ps"]) (call "place" ["n", .arith true "rows" 1, cons "c" "ps"]) 0 }]

/-! ## All of it -/

/-- `class Any f => Frontier f`: somewhere to put places, and take them back. What order they come in decides which
    search it is. -/
def frontier : SClass := {
  name := "Frontier", any := true, methods := [{ name := "add", ps := o At (o (a # At)), r := a # At }, { name := "take", ps := o (a # At), r := Took (a # At) }] }

/-- Compares two by their first field, which is a number. There are n more. -/
def byFirst (t : Ty) (c : String) (n : Nat) : List SInst :=
  let rest := (List.range n).map (s!"_{·}")
  let by' (m : String) : List String × Src := (["x", "y"], one .view "x" c ("m" :: rest) (one .view "y" c ("n" :: rest) (call m ["m", "n"])))
  [{ cls := 0, «for» := c, head := t, methods := [by' "eq"] }, { cls := 3, «for» := c, head := t, methods := [by' "lt"] }]

def instances : List SInst := byFirst At "At" 1 ++ byFirst Weighed "Weighed" 1 ++ byFirst Road "Road" 2 ++ [
  { cls := 0, «for» := "linear List", preds := [eq a], head := LL a, methods := [eqLists "Nil" "Cons"] },
  { cls := 3, «for» := "linear List", preds := [ord a], head := LL a, methods := [ltLists "Nil" "Cons"] },
  -- the nearest first
  { cls := 8, «for» := "Heap", head := twin 11, methods := [(["x", "h"], call "push" ["x", "h"]),
      (["h"], .case .open (call "pop" ["h"]) "Done" [] (con "None" []) "Popped" ["x", "rest"] (con "Took" ["x", "rest"]))] },
  -- the oldest first
  { cls := 8, «for» := "Queue", head := ord' 15, methods := [
      (["x", "q"], one .open "q" "Queue" ["front", "back"] (con "Queue" ["front", cons "x" "back"])),
      (["q"], one .open "q" "Queue" ["front", "back"] (openList "front"
        (openList (call "onto" ["back", nil]) (con "None" []) "x" "rest" (con "Took" ["x", con "Queue" ["rest", nil]]))
        "x" "rest" (con "Took" ["x", con "Queue" ["rest", "back"]])))] },
  -- the newest first
  { cls := 8, «for» := "linear List", head := twin 0, methods := [(["x", "s"], cons "x" "s"),
      (["s"], openList "s" (con "None" []) "x" "rest" (con "Took" ["x", "rest"]))] }]

/-- `swap` is left out, as `linear Pair` is further on here than Examples has it. -/
def program (fs : List SFun) : Source :=
  let S := source (times10 :: lists ++ trees ++ heaps ++ graphs ++ cursors ++ huffman ++ exprs ++ roads ++ queens ++ fs) instances
  { S with datas := datas ++ more, classes := S.classes ++ [frontier], funs := S.funs.filter (·.name != "swap") }

/-- That it's accepted, gives this, and has nothing linear left. -/
def gives (z : Int) (t : Src) (fs : List SFun := []) (said : List Int := []) : Bool :=
  let S := program (fs ++ [main t])
  verdict S == .accepted && runMain S "main" == s!"{z}, said {said}, holds 0"
def isRefused (who : String) (fs : List SFun) : Bool := verdict (program fs) == .refused [who]

#guard verdict (program []) == .accepted
#guard N == (datas ++ more).length

/-- The numbers in a list as the digits of one. -/
def digits (t : Src) : Src := call "foldOpen" [lam ["z", "x"] (plus (call "times10" ["z"]) "x"), 0, t]
def unsorted : Src := list [3, 1, 4, 1, 5, 2]
#guard gives 321 (digits (call "reverseL" [list [1, 2, 3]]))
#guard gives 234 (digits (call "mapOpen" [lam ["x"] (plus "x" 1), list [1, 2, 3]]))
#guard gives 112345 (digits (call "sort" [unsorted]))
#guard gives 112345 (digits (call "drain" [call "fill" [unsorted, empty]]))

/-- What's at k in a tree that's then dropped, or 99. -/
def at' (k : Int) (t : Src) : Src := .lett "t" t (.lett "n" (call "lookupOr" [99, .n k, "t"]) (seq [.drop "t"] "n"))
#guard gives 3 (at' 2 (call "tally" [list [2, 1, 2, 3, 2]]))

/-- Has each number, with 10 more than it. -/
def tree (xs : List Int) : Src := xs.foldl (fun t x => call "insert" [.n x, .n (x + 10), t]) tip
/-- Takes k out: what was there, or nothing, and then what's at 7. -/
def taken (k : Int) : Src := openPair (call "remove" [.n k, tree [5, 2, 8, 1, 3, 7, 9]]) "found" "t"
  (.lett "n" (at' 7 "t") (.case .open "found" "Nothing" [] "n" "Just" ["v"] (plus (call "times10" ["v"]) "n")))
#guard gives 167 (taken 5)
#guard gives 17 (taken 6)

/-! Files in a tree. Each still has to be closed, whether it's taken out or grouped. -/

def closeAll : SFun := {
  name := "closeAll", ps := o (LTree .int File), ε := IO, r := .int, args := ["t"],
  body := .case .open "t" "Tip" [] 0 "Branch" ["_k", "f", "l", "r"] (seq [call "close" ["f"], call "closeAll" ["l"]] (call "closeAll" ["r"])) }
#guard gives 0 (openPair (call "remove" [1, con "Branch" [1, call "open" [7], tip, tip]]) "found" "t"
  (seq [call "closeAll" ["t"]] (.case .open "found" "Nothing" [] 0 "Just" ["f"] (call "close" ["f"])))) [closeAll] [7, -1]
def closeGroups : SFun := {
  name := "closeGroups", ps := o (LTree .int (LL File)), ε := IO, r := .int, args := ["t"],
  body := .case .open "t" "Tip" [] 0 "Branch" ["_k", "fs", "l", "r"]
    (seq [call "foldOpen" [lam ["_n", "f"] (call "close" ["f"]), 0, "fs"], call "closeGroups" ["l"]] (call "closeGroups" ["r"])) }
#guard gives 0 (call "closeGroups" [call "groupBy" [lam ["f"] (call "size" ["f"]), cons (call "open" [4]) (cons (call "open" [5]) (cons (call "open" [4]) nil))]])
  [closeGroups] [4, 5, 4, 100, 100, 100, -1, -1, -1]
-- `insert` throws away what was there, so it can't be for `Any` values.
#guard isRefused "insertAny" [{ (trees.find? (·.name == "insert")).get! with name := "insertAny", any := [1] }]

/-! A loop that counts keys. Each is made in the step's arena, and copied only when it's new. -/

def bump : SFun := {
  name := "bump", any := [0], preds := [ord a], ps := w a (o (LTree a .int)), r := LTree a .int, args := ["k", "t"],
  body := .case .open "t" "Tip" [] tip "Branch" ["j", "n", "l", "r"]
    (lt "k" "j" (con "Branch" ["j", "n", call "bump" ["k", "l"], "r"]) (lt "j" "k" (con "Branch" ["j", "n", "l", call "bump" ["k", "r"]]) (con "Branch" ["j", plus "n" 1, "l", "r"]))) }
def step (e : Src) : SFun := {
  name := "step", ps := o (LTree (List' .int) .int), r := LTree (List' .int) .int, args := ["t"],
  body := .arena "tmp" (.lett "k" (callAt "tmp" "reverse" [list [1, 2]]) e) }
def onlyNew : Src := .ifz (call "contains" ["k", "t"]) (call "bump" ["k", "t"]) (call "count" [.copy "k", "t"])
def steps : Src := openPair (pair 0 (call "step" [call "step" [call "step" [tip]]])) "_z" "t"
  (.lett "n" (.case .view "t" "Tip" [] 0 "Branch" ["_k", "n", "_l", "_r"] "n") (seq [.drop "t"] "n"))
#guard gives 3 steps [bump, step onlyNew]
#guard isRefused "step" [bump, step (call "count" ["k", "t"])]

/-! Searches, from place 1. -/

def place (k : Int) (es : List (Int × Int)) (l r : Src) : Src := con "Branch" [.n k, es.foldr (fun (to, far) r => cons (con "Edge" [.n to, .n far]) r) nil, l, r]
def map' : Src := place 3 [(4, 1)] (place 1 [(2, 7), (3, 2)] tip (place 2 [(5, 1)] tip tip)) (place 4 [(2, 1), (5, 6)] tip tip)
/-- Where each search starts, as a function so that its kind is written. -/
def start (q : Ty) (t : Src) : SFun := { name := "start", ps := .nil, r := q # At, args := [], body := t }
def first : Src := con "At" [0, 1]
def found (k : Int) : Src := .lett "g" map' (at' k (call "search" ["g", call "start" [], tip]))
def nearest : SFun := start (twin 11) (call "push" [first, empty])
#guard gives 4 (found 2) [nearest] && gives 5 (found 5) [nearest] && gives 99 (found 6) [nearest]
#guard gives 8 (found 5) [start (ord' 15) (con "Queue" [cons first nil, nil])]
#guard gives 9 (found 5) [start (twin 0) (cons first nil)]

/-! Three to the right, one back, delete, and type a 9. -/

#guard gives 1934 (digits (call "finish" [call "type" [9, call "backspace" [call "left" [call "right" [call "right" [call "right" [con "Cursor" [nil, list [1, 2, 3, 4]]]]]]]]]))

/-! Used 5, 2, 1 and 1 times. -/

def weights : Src := [(1, 5), (2, 2), (3, 1), (4, 1)].foldr (fun ((s, n) : Int × Int) h => call "push" [con "Weighed" [.n n, con "Symbol" [.n s]], h]) empty
def code (s : Int) : Src := at' s (call "codes" [call "build" [weights], 1, tip])
#guard gives 11 (code 1) && gives 101 (code 2) && gives 1000 (code 3) && gives 1001 (code 4)

def num (n : Int) : Src := con "Num" [.n n]
def x : Src := con "Op" [2, num 0, num 0]
def adds (a b : Src) : Src := con "Op" [0, a, b]
def times (a b : Src) : Src := con "Op" [1, a, b]
def nodes (e : Src) : Src := .lett "e" (call "simplify" [e]) (.lett "n" (call "nodes" ["e"]) (seq [.drop "e"] "n"))
-- x * 1 + (2 + 3) is x + 5, and (0 + x) * (2 - 2) is 0. An x is three nodes.
#guard gives 5 (nodes (adds (times x (num 1)) (adds (num 2) (num 3))))
#guard gives 1 (nodes (times (adds (num 0) x) (adds (num 2) (num (-2)))))

#guard gives 5 (call "kruskal" [[(7, 1, 2), (2, 1, 3), (1, 3, 4), (1, 4, 2), (6, 4, 5), (1, 2, 5)].foldr
  (fun ((far, x, y) : Int × Int × Int) h => call "push" [con "Road" [.n far, .n x, .n y], h]) empty, tip])
#guard gives 2 (call "place" [4, 4, nil])

/-! ## What they put in an arena -/

/-- The ordinary data types that something makes a cell of. -/
partial def ordinary : ATm → List Nat
  | .con d lin _ _ xs => if lin || xs.isEmpty then [] else [d]
  | .lam _ _ _ _ _ b | .arena b | .lend _ b => ordinary b
  | .group _ _ sig _ fs c => (List.range sig.length).flatMap (fun i => ordinary (fs i)) ++ ordinary c
  | .locl _ _ _ _ _ b c | .case _ _ _ _ _ _ b c | .ifz _ b c | .lett _ _ b c => ordinary b ++ ordinary c
  | _ => []
-- Only queens makes any.
#guard match compile (program []) with
  | .ok A =>
    let ours := (lists ++ trees ++ heaps ++ graphs ++ cursors ++ huffman ++ exprs ++ roads ++ queens).map (·.name)
    ((program []).expand.funs.zip A.globs).filterMap (fun (F, _, b) => if ours.contains F.name && !(ordinary b).isEmpty then some F.name else none) == ["further"]
  | .error _ => false

end Core.Algorithms

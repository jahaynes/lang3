module Pretty.AnfTest ( tests ) where

import Core.Expression
import Pretty.Class     (prettyAnf)
import Transform.Anf
import TypeSystem.Types (MType (..))

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List.NonEmpty      (NonEmpty (..))
import qualified Data.Map.Strict as M
import qualified Data.Set as S

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, testCase, (@?=))

tests :: TestTree
tests = testGroup "Pretty.Anf"

    [ testCase "function with free variables and params" $
        printsAs [ NFun "ll_0" (arr [int] int) (S.fromList ["n"]) ["x"]
                       (CExpr (CBinOp int Plus (var "x") (var "n"))) ]
            [ "ll_0 : Int -> Int"
            , "ll_0 {n} x ="
            , "  x + n" ]

    , testCase "lets are annotated and chained" $
        printsAs [ fun "main" int
                       (NLet (arr [int] int) "add3" (CExpr (CApp (arr [int] int) (var "adder") [lit 3]))
                           (NLet int "anf_0" (CExpr (CApp int (var "add3") [lit (-1)]))
                               (AExpr (var "anf_0")))) ]
            [ "main : Int"
            , "main ="
            , "  let add3 : Int -> Int = adder 3 in"
            , "  let anf_0 : Int = add3 (-1) in"
            , "  anf_0" ]

    , testCase "closures, constructors and nullary calls" $
        printsAs [ fun "main" int
                       (NLet (arr [int, int] int) "c" (CExpr (CMkClo int (M.fromList [("a", "a"), ("b", "anf_3")]) "ll_1"))
                           (NLet list "xs" (CExpr (CDataCon list "Cons" (lit 1 :| [ACon list "Nil"])))
                               (CExpr (CApp int (var "g") [])))) ]
            [ "main : Int"
            , "main ="
            , "  let c : (Int, Int) -> Int = mkclo ll_1 {a, b = anf_3} in"
            , "  let xs : List Int = Cons 1 Nil in"
            , "  g ()" ]

    , testCase "multi-line let rhs and case alternatives hang" $
        printsAs [ fun "main" int
                       (NLet int "anf_0"
                           (CExpr (CCase int (var "x")
                               [ (PDataCon "Cons" [PVar "y", PWild], AExpr (var "y"))
                               , (PWild,
                                     NLet int "z" (CExpr (CApp int (var "f") [lit 0]))
                                         (CExpr (CBinOp int Times (var "z") (lit 2))))
                               ]))
                           (AExpr (var "anf_0"))) ]
            [ "main : Int"
            , "main ="
            , "  let anf_0 : Int ="
            , "    case x of"
            , "      Cons y _ -> y"
            , "      _ ->"
            , "        let z : Int = f 0 in"
            , "        z * 2"
            , "  in"
            , "  anf_0" ]

    , testCase "letrec" $
        printsAs [ fun "main" int
                       (NLetRec [ (arr [int] int, "ev", CExpr (CApp bool (var "od") [var "n"]))
                                , (arr [int] int, "od", CExpr (CApp bool (var "ev") [var "n"])) ]
                           (CExpr (CApp bool (var "ev") [lit 4]))) ]
            [ "main : Int"
            , "main ="
            , "  letrec"
            , "    ev : Int -> Int = od n"
            , "    od : Int -> Int = ev n"
            , "  in"
            , "  ev 4" ]

    , testCase "terminate" $
        printsAs [ fun "$start" int (NTerminate (var "code")) ]
            [ "$start : Int", "$start =", "  terminate code" ]

    , testCase "functions are separated by a blank line" $
        printsAs [ fun "a" int (AExpr (lit 1)), fun "b" int (AExpr (lit 2)) ]
            [ "a : Int", "a =", "  1", "", "b : Int", "b =", "  2" ]
    ]

printsAs :: [NFun (MType ByteString) ByteString] -> [ByteString] -> Assertion
printsAs fs expected =
    C8.lines (prettyAnf (NModule fs)) @?= expected

fun :: ByteString -> MType ByteString -> NExpr (MType ByteString) ByteString -> NFun (MType ByteString) ByteString
fun n t = NFun n t S.empty []

var :: ByteString -> Atom (MType ByteString) ByteString
var = ATerm . Var int

lit :: Int -> Atom (MType ByteString) ByteString
lit = ATerm . LitInt

int, bool, list :: MType ByteString
int  = MTyCon "Int"
bool = MTyCon "Bool"
list = MTyApp (MTyCon "List") int

arr :: [MType ByteString] -> MType ByteString -> MType ByteString
arr = MTyArr
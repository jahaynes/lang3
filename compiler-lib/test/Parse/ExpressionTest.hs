module Parse.ExpressionTest (tests) where

import Core.Expression
import Parse.LexAndParse

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Parse.Expression"

    [ testCase "simple binop" $
        parsesTo "x + 1"
            (BinOp () Plus (var "x") (int 1))

    , testCase "each operator" $ do
        parsesTo "a + b"  (BinOp () Plus   (var "a") (var "b"))
        parsesTo "a - b"  (BinOp () Minus  (var "a") (var "b"))
        parsesTo "a * b"  (BinOp () Times  (var "a") (var "b"))
        parsesTo "a / b"  (BinOp () Div    (var "a") (var "b"))
        parsesTo "a == b" (BinOp () Equals (var "a") (var "b"))
        parsesTo "a /= b" (BinOp () NotEquals (var "a") (var "b"))
        parsesTo "a < b"  (BinOp () Lt     (var "a") (var "b"))
        parsesTo "a <= b" (BinOp () LtEq   (var "a") (var "b"))
        parsesTo "a > b"  (BinOp () Gt     (var "a") (var "b"))
        parsesTo "a >= b" (BinOp () GtEq   (var "a") (var "b"))
        parsesTo "a && b" (BinOp () And    (var "a") (var "b"))
        parsesTo "a || b" (BinOp () Or     (var "a") (var "b"))

    , testCase "operators are left-associative" $
        parsesTo "a + b + c"
            (BinOp () Plus (BinOp () Plus (var "a") (var "b")) (var "c"))

    , testCase "times binds tighter than plus" $ do
        parsesTo "a + b * c"
            (BinOp () Plus (var "a") (BinOp () Times (var "b") (var "c")))
        parsesTo "a * b + c"
            (BinOp () Plus (BinOp () Times (var "a") (var "b")) (var "c"))

    , testCase "full precedence ladder" $
        parsesTo "a || b && c == d + e * f"
            (BinOp () Or (var "a")
                (BinOp () And (var "b")
                    (BinOp () Equals (var "c")
                        (BinOp () Plus (var "d")
                            (BinOp () Times (var "e") (var "f"))))))

    , testCase "application binds tighter than operators" $
        parsesTo "f x + g y"
            (BinOp () Plus (App () (var "f") [var "x"]) (App () (var "g") [var "y"]))

    , testCase "parentheses override precedence" $
        parsesTo "(a + b) * c"
            (BinOp () Times (BinOp () Plus (var "a") (var "b")) (var "c"))

    , testCase "parenthesised binop as an argument" $
        parsesTo "f (x + 1)"
            (App () (var "f") [BinOp () Plus (var "x") (int 1)])

    , testCase "subtraction is left-associative with addition" $
        parsesTo "a - b + c"
            (BinOp () Plus (BinOp () Minus (var "a") (var "b")) (var "c"))

    , testCase "subtraction binds looser than multiplication" $
        parsesTo "a - b * c"
            (BinOp () Minus (var "a") (BinOp () Times (var "b") (var "c")))

    , testCase "subtraction without spaces" $ do
        parsesTo "x-1" (BinOp () Minus (var "x") (int 1))
        parsesTo "(x)-1" (BinOp () Minus (var "x") (int 1))
        parsesTo "3-1" (BinOp () Minus (int 3) (int 1))

    , testCase "division is left-associative, at multiplication's level" $
        parsesTo "a / b * c"
            (BinOp () Times (BinOp () Div (var "a") (var "b")) (var "c"))

    , testCase "comparison binds looser than arithmetic, tighter than logic" $
        parsesTo "a + 1 < b && c >= d - 1"
            (BinOp () And
                (BinOp () Lt (BinOp () Plus (var "a") (int 1)) (var "b"))
                (BinOp () GtEq (var "c") (BinOp () Minus (var "d") (int 1))))

    , testCase "negative literal after a comparison" $ do
        parsesTo "x < -1"  (BinOp () Lt (var "x") (int (-1)))
        parsesTo "x /= -1" (BinOp () NotEquals (var "x") (int (-1)))

    , testCase "subtracting a negative literal" $
        parsesTo "x - -1"
            (BinOp () Minus (var "x") (int (-1)))

    , testCase "negative literal operand" $
        parsesTo "x + -1"
            (BinOp () Plus (var "x") (int (-1)))

    , testCase "lambda body extends over operators" $
        parsesTo "\\x. x + 1"
            (Lam () ["x"] (BinOp () Plus (var "x") (int 1)))

    , testCase "binops in let binding and body" $
        parsesTo "let y = x * 2 in y + 1"
            (Let [((), "y", BinOp () Times (var "x") (int 2))]
                 (BinOp () Plus (var "y") (int 1)))

    , testCase "case with constructor, literal, variable and wildcard patterns" $
        parsesTo "case xs of\n  Cons (Just y) _ -> y\n  Nil -> -1\n  (-2) -> 0\n  n -> n"
            (Case () (var "xs")
                [ (PDataCon "Cons" [PDataCon "Just" [PVar "y"], PWild], var "y")
                , (PDataCon "Nil" [], int (-1))
                , (PLitInt (-2), int 0)
                , (PVar "n", var "n") ])

    , testCase "nested case alternatives stop at the outer column" $
        parsesTo "case a of\n  0 -> case b of\n         True -> 1\n         False -> 2\n  _ -> 3"
            (Case () (var "a")
                [ (PLitInt 0, Case () (var "b")
                                  [ (PDataCon "True" [], int 1), (PDataCon "False" [], int 2) ])
                , (PWild, int 3) ])

    , testCase "booleans are constructors" $
        parsesTo "True && False"
            (BinOp () And (DataCon () "True" []) (DataCon () "False" []))

    , testCase "a constructor takes the arguments that follow it as fields" $
        parsesTo "Cons 1 (Cons x Nil)"
            (DataCon () "Cons" [int 1, DataCon () "Cons" [var "x", DataCon () "Nil" []]])

    , testCase "if-then-else is a case on Bool" $
        parsesTo "if x == 1 then f x else 0"
            (ifThenElse (BinOp () Equals (var "x") (int 1)) (App () (var "f") [var "x"]) (int 0))

    , testCase "if-then-else nests, and its else branch extends as far as it can" $
        parsesTo "if a then 1 else if b then 2 else 3 + 4"
            (ifThenElse (var "a") (int 1) (ifThenElse (var "b") (int 2) (BinOp () Plus (int 3) (int 4))))

    , testCase "if-then-else is an operand" $
        parsesTo "1 + if a then 2 else 3"
            (BinOp () Plus (int 1) (ifThenElse (var "a") (int 2) (int 3)))

    , testCase "if-then-else spans lines" $
        parsesTo "if a\n  then -1\n  else 2"
            (ifThenElse (var "a") (int (-1)) (int 2))

    , testCase "if without else is an error" $
        case runUntypedExpr "if a then 1" of
            Left _  -> pure ()
            Right e -> assertFailure [i|expected a parse error, got: #{e}|]

    , testCase "a constructor in argument position is nullary" $
        parsesTo "f Nil 1"
            (App () (var "f") [DataCon () "Nil" [], int 1])

    , testGroup "qualified names"

        [ testCase "a qualified function" $
            parsesTo "Data.List.map f xs"
                (App () (var "Data.List.map") [var "f", var "xs"])

        , testCase "a qualified constructor, applied" $
            parsesTo "M.Just 1" (DataCon () "M.Just" [int 1])

        , testCase "a qualified constructor in argument position" $
            parsesTo "f A.B.Nil" (App () (var "f") [DataCon () "A.B.Nil" []])

        , testCase "a qualified function before a minus is a subtraction" $
            parsesTo "A.x - 1" (BinOp () Minus (var "A.x") (int 1))

        , testCase "a lambda's dot isn't a qualifier" $ do
            parsesTo "\\x.x" (Lam () ["x"] (var "x"))
            parsesTo "\\x.M.f x" (Lam () ["x"] (App () (var "M.f") [var "x"]))

        , testCase "a qualified constructor in a pattern" $
            parsesTo "case m of\n  M.Just y -> y\n  M.Nothing -> 0"
                (Case () (var "m") [ (PDataCon "M.Just" [PVar "y"], var "y")
                                   , (PDataCon "M.Nothing" [], int 0) ])

        , testCase "a qualified name can't be bound" $ do
            rejects "\\M.x. 1"
            rejects "let M.x = 1 in 2"
        ]
    ]

rejects :: ByteString -> Assertion
rejects src =
    case runUntypedExpr src of
        Left _  -> pure ()
        Right e -> assertFailure [i|expected a parse error, got #{e}|]

parsesTo :: ByteString -> Expr () ByteString -> Assertion
parsesTo src expected =
    case runUntypedExpr src of
        Left err -> assertFailure $ "parse error: " <> C8.unpack err
        Right e  -> e @?= expected

var :: ByteString -> Expr () ByteString
var = Term . Var ()

int :: Int -> Expr () ByteString
int = Term . LitInt

ifThenElse :: Expr () ByteString -> Expr () ByteString -> Expr () ByteString -> Expr () ByteString
ifThenElse c a b = Case () c [(PDataCon "Core.True" [], a), (PDataCon "Core.False" [], b)]

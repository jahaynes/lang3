module Parse.ExpressionTest (tests) where

import Core.Expression
import Core.Module (Fun (..), Module (..))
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
        parsesTo "a == b" (call "==" (var "a") (var "b"))
        parsesTo "a /= b" (call "/=" (var "a") (var "b"))
        parsesTo "a < b"  (call "<" (var "a") (var "b"))
        parsesTo "a <= b" (call "<=" (var "a") (var "b"))
        parsesTo "a > b"  (call ">" (var "a") (var "b"))
        parsesTo "a >= b" (call ">=" (var "a") (var "b"))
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
                    (call "==" (var "c")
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
                (call "<" (BinOp () Plus (var "a") (int 1)) (var "b"))
                (call ">=" (var "c") (BinOp () Minus (var "d") (int 1))))

    , testCase "negative literal after a comparison" $ do
        parsesTo "x < -1"  (call "<" (var "x") (int (-1)))
        parsesTo "x /= -1" (call "/=" (var "x") (int (-1)))

    , testCase "subtracting a negative literal" $
        parsesTo "x - -1"
            (BinOp () Minus (var "x") (int (-1)))

    , testCase "negative literal operand" $
        parsesTo "x + -1"
            (BinOp () Plus (var "x") (int (-1)))

    , testCase "int literals are in range" $ do
        parsesTo "9223372036854775807"  (int maxBound)
        parsesTo "x + -9223372036854775808" (BinOp () Plus (var "x") (int minBound))
        bodyIs ["    f", "    -9223372036854775808"] (thenDo (var "f") (int minBound))
        mapM_ outOfRange ["9223372036854775808", "f 9223372036854775808", "-9223372036854775809", "x - 18446744073709551617"]

    , testCase "word literals" $ do
        parsesTo "x - 5w" (BinOp () Minus (var "x") (word 5))
        parsesTo "5w -1w" (BinOp () Minus (word 5) (word 1))
        parsesTo "18446744073709551615w" (word maxBound)
        mapM_ outOfRange ["18446744073709551616w", "case x of\n  18446744073709551616w -> 1"]
        parsesTo "f 5 w" (App () (var "f") [int 5, var "w"])
        parsesTo "case x of\n  0w -> 1\n  _ -> 2" (Case () (var "x") [(PLitWord 0, int 1), (PWild, int 2)])

    , testCase "symbols don't need spaces" $ do
        parsesTo "a<=b" (call "<=" (var "a") (var "b"))
        parsesTo "a<b&&c||d" (BinOp () Or (BinOp () And (call "<" (var "a") (var "b")) (var "c")) (var "d"))
        parsesTo "\\x.x+1" (Lam () ["x"] (BinOp () Plus (var "x") (int 1)))
        parsesTo "case a of 1->-1" (Case () (var "a") [(PLitInt 1, int (-1))])

    , testCase "a minus at the end of a symbol is its own" $ do
        parsesTo "let x=-1 in x" (Let [((), "x", int (-1))] (var "x"))
        parsesTo "x*-1" (BinOp () Times (var "x") (int (-1)))
        parsesTo "x==-1" (call "==" (var "x") (int (-1)))

    , testCase "a comment ends a symbol" $ do
        parsesTo "x --> y" (var "x")
        parsesTo "x +-- one\n  1" (BinOp () Plus (var "x") (int 1))

    , testCase "any symbol is a function, read whole" $ do
        parsesTo "a <+> b" (call "<+>" (var "a") (var "b"))
        parsesTo "a =! b"  (call "=!" (var "a") (var "b"))
        parsesTo "a M.<> b" (call "M.<>" (var "a") (var "b"))

    , testCase "a symbol's first character says how tightly it binds" $ do
        parsesTo "a ++ b ** c" (call "++" (var "a") (call "**" (var "b") (var "c")))
        parsesTo "a ** b ^ c" (call "**" (var "a") (call "^" (var "b") (var "c")))
        parsesTo "a == b ++ c" (call "==" (var "a") (call "++" (var "b") (var "c")))
        parsesTo "a <> b ++ c" (call "<>" (var "a") (call "++" (var "b") (var "c")))
        parsesTo "a <+> b <> c" (call "<+>" (var "a") (call "<>" (var "b") (var "c")))
        parsesTo "a <> b == c" (call "==" (call "<>" (var "a") (var "b")) (var "c"))

    , testCase ">>= and |> bind equally, and loosest" $ do
        parsesTo "a |> b >>= c |> d" (call "|>" (call ">>=" (call "|>" (var "a") (var "b")) (var "c")) (var "d"))
        parsesTo "a |> b M.>>= c" (call "M.>>=" (call "|>" (var "a") (var "b")) (var "c"))
        parsesTo "a >>= b == c" (call ">>=" (var "a") (call "==" (var "b") (var "c")))

    , testCase "<> and ^ group to the right, and others to the left" $ do
        parsesTo "a <> b <> c" (call "<>" (var "a") (call "<>" (var "b") (var "c")))
        parsesTo "a ^ b ^ c" (call "^" (var "a") (call "^" (var "b") (var "c")))
        parsesTo "a <+> b <+> c" (call "<+>" (call "<+>" (var "a") (var "b")) (var "c"))

    , testCase "a symbol in brackets is a function" $ do
        parsesTo "(==)" (var "==")
        parsesTo "f (M.<>) x" (App () (var "f") [var "M.<>", var "x"])
        parsesTo "(==) a b" (call "==" (var "a") (var "b"))
        parsesTo "(+)" (Lam () ["x", "y"] (BinOp () Plus (var "x") (var "y")))
        parsesTo "(-)" (Lam () ["x", "y"] (BinOp () Minus (var "x") (var "y")))
        parsesTo "(-1)" (int (-1))
        parsesTo "let (<+>) x y = x in 1 <+> 2"
            (Let [((), "<+>", Lam () ["x", "y"] (var "x"))] (call "<+>" (int 1) (int 2)))

    , testCase "a symbol isn't a parameter, and a built in one can't be defined" $ do
        rejects "let f (==) = 1 in f"
        rejects "let (+) x y = 1 in 2"

    , testCase "negative literal scrutinee" $
        parsesTo "case -1 of\n  -1 -> 5\n  _ -> 6"
            (Case () (int (-1)) [(PLitInt (-1), int 5), (PWild, int 6)])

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
            (ifThenElse (call "==" (var "x") (int 1)) (App () (var "f") [var "x"]) (int 0))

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

    , testCase "string escapes" $ do
        parsesTo [i|"a\\"b"|]         (Term (LitString "a\"b"))
        parsesTo [i|"a\\\\"|]         (Term (LitString "a\\"))
        parsesTo [i|"\\\\n"|]         (Term (LitString "\\n"))
        parsesTo [i|"a\\nb\\tc\\rd"|] (Term (LitString "a\nb\tc\rd"))
        parsesTo [i|""|]              (Term (LitString ""))
        rejects [i|"a\\qb"|]
        rejects [i|"a\\"|]

    , testGroup "holes"

        [ testCase "are values" $ do
            parsesTo "_" (var "_")
            parsesTo "f _ x" (App () (var "f") [var "_", var "x"])
            parsesTo "_ + 1" (BinOp () Plus (var "_") (int 1))

        , testCase "aren't patterns" $
            parsesTo "case a of\n  0 -> _\n  _ -> _"
                (Case () (var "a") [(PLitInt 0, var "_"), (PWild, var "_")])

        , testCase "nor the next alternative's, on one line" $
            parsesTo "case a of 0 -> 1 _ -> 2"
                (Case () (var "a") [(PLitInt 0, int 1), (PWild, int 2)])

        , testCase "nor a discarded value's name" $
            parsesTo "let _ = _ in 1"
                (Case () (var "_") [(PWild, int 1)])
        ]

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

    , testGroup "arguments on their own lines"

        [ testCase "stacked under each other" $
            bodyIs ["    f 1", "      2", "      3"]
                (App () (var "f") [int 1, int 2, int 3])

        , testCase "further left than the first, but right of the function" $
            bodyIs ["    f   1", "      2"]
                (App () (var "f") [int 1, int 2])

        , testCase "in the function's column, end the call" $
            bodyIs ["    f 1", "    g 2"]
                (thenDo (App () (var "f") [int 1]) (App () (var "g") [int 2]))
        ]

    , testGroup "blocks"

        [ testCase "lines run in order, and the last is the result" $
            bodyIs ["    f", "    g", "    0"]
                (thenDo (var "f") (thenDo (var "g") (int 0)))

        , testCase "can start on the definition's line" $
            parsesBody "main = f\n       0" (thenDo (var "f") (int 0))

        , testCase "a let is in scope for the lines below it" $
            bodyIs ["    let x = 1", "    let f y = y", "    f x"]
                (Let [((), "x", int 1)]
                    (Let [((), "f", Lam () ["y"] (var "y"))]
                        (App () (var "f") [var "x"])))

        , testCase "let _ discards any result" $ do
            bodyIs ["    let _ = f 1", "    0"]
                (Case () (App () (var "f") [int 1]) [(PWild, int 0)])
            parsesTo "let _ = f 1 in 0"
                (Case () (App () (var "f") [int 1]) [(PWild, int 0)])

        , testCase "let-in is an expression, on one line or two" $ do
            let letIn = Let [((), "x", int 1)] (BinOp () Plus (var "x") (int 2))
            bodyIs ["    let x = 1 in x + 2"] letIn
            bodyIs ["    let x = 1", "    in x + 2"] letIn
            bodyIs ["    let x = 1 in x + 2", "    0"] (thenDo letIn (int 0))

        , testCase "can't end in a let" $ do
            rejectsBody ["    let x = 1"]
            rejectsBody ["    f", "    let x = 1"]
            rejectsBody ["    let y =", "        let x = 1", "    y"]

        , testCase "lines further left or right don't start a line" $ do
            rejectsBody ["    f", "  g"]
            rejectsBody ["    let x = 1", "      let y = 2", "    x"]

        , testCase "a line further right continues the one above" $
            bodyIs ["    f", "      x", "    0"]
                (thenDo (App () (var "f") [var "x"]) (int 0))

        , testCase "a line starting with an operator, then or else continues the one above" $
            bodyIs ["    a", "    + b", "    == c"]
                (call "==" (BinOp () Plus (var "a") (var "b")) (var "c"))
                >> bodyIs ["    if a", "    then 1", "    else 2"] (ifThenElse (var "a") (int 1) (int 2))

        , testCase "operators left of the block continue it" $
            parsesBody "main = a\n     + b\n     - c"
                (BinOp () Minus (BinOp () Plus (var "a") (var "b")) (var "c"))

        , testCase "in a let, nested" $
            bodyIs ["    let x =", "        let y = 1", "        f y", "        y", "    x"]
                (Let [((), "x", Let [((), "y", int 1)] (thenDo (App () (var "f") [var "y"]) (var "y")))]
                    (var "x"))

        , testCase "in case branches" $
            bodyIs ["    case a of", "        0 ->", "            f", "            1", "        _ -> g", "             2", "    3"]
                (thenDo (Case () (var "a") [ (PLitInt 0, thenDo (var "f") (int 1))
                                           , (PWild, thenDo (var "g") (int 2)) ])
                    (int 3))

        , testCase "in then and else" $
            bodyIs ["    if a", "        then", "            f", "            1", "        else", "            g", "            2"]
                (ifThenElse (var "a") (thenDo (var "f") (int 1)) (thenDo (var "g") (int 2)))

        , testCase "in a lambda" $
            bodyIs ["    each (\\x.", "        f x", "        g x) xs"]
                (App () (var "each") [ Lam () ["x"] (thenDo (App () (var "f") [var "x"]) (App () (var "g") [var "x"]))
                                     , var "xs" ])

        , testCase "in an instance's method" $
            case runModule "instance C Int\n    m x =\n        f x\n        0\n    n x = x" of
                Left err -> assertFailure (C8.unpack err)
                Right md -> [ e | Fun _ e <- getFunDefns md ] @?=
                    [ Lam () ["x"] (thenDo (App () (var "f") [var "x"]) (int 0)), Lam () ["x"] (var "x") ]

        , testCase "parse in linear time" $
            bodyIs (replicate 200 "    let x = f 1" <> ["    x"])
                (iterate (\e -> Let [((), "x", App () (var "f") [int 1])] e) (var "x") !! 200)
        ]

    , testGroup "a minus at the start of a line"

        [ testCase "in the block's column is a negative literal, whatever is above it" $ do
            bodyIs ["    f", "    -1"] (thenDo (var "f") (int (-1)))
            bodyIs ["    5", "    -1"] (thenDo (int 5) (int (-1)))
            bodyIs ["    f \"s\"", "    -1"] (thenDo (App () (var "f") [Term (LitString "s")]) (int (-1)))
            bodyIs ["    f (x)", "    -1"] (thenDo (App () (var "f") [var "x"]) (int (-1)))
            bodyIs ["    A", "    -1"] (thenDo (DataCon () "A" []) (int (-1)))
            bodyIs ["    let x = f 1", "    -1"] (Let [((), "x", App () (var "f") [int 1])] (int (-1)))

        , testCase "further right is a subtraction" $ do
            bodyIs ["    5", "      - 1"] (BinOp () Minus (int 5) (int 1))
            bodyIs ["    let x = f", "      -1", "    x"]
                (Let [((), "x", BinOp () Minus (var "f") (int 1))] (var "x"))

        , testCase "in the alternatives' column is a negative pattern" $ do
            parsesTo "case a of\n  0 -> 5\n  -1 -> 6\n  -2 -> b\n  -3 -> A\n  _ -> 7"
                (Case () (var "a") [ (PLitInt 0, int 5), (PLitInt (-1), int 6), (PLitInt (-2), var "b")
                                   , (PLitInt (-3), DataCon () "A" []), (PWild, int 7) ])
            parsesTo "case a of\n  0 ->\n    f\n    -1\n  -1 -> 6"
                (Case () (var "a") [(PLitInt 0, thenDo (var "f") (int (-1))), (PLitInt (-1), int 6)])
            parsesTo "case a of\n  0 -> case b of\n    0 -> 1\n    -1 -> 2\n  -1 -> 3"
                (Case () (var "a") [ (PLitInt 0, Case () (var "b") [(PLitInt 0, int 1), (PLitInt (-1), int 2)])
                                   , (PLitInt (-1), int 3) ])

        , testCase "further right than the alternatives is a subtraction" $
            parsesTo "case a of\n  0 -> b\n    - 1\n  _ -> 2"
                (Case () (var "a") [(PLitInt 0, BinOp () Minus (var "b") (int 1)), (PWild, int 2)])

        , testCase "in an outer block's column, inside a block further left, is a subtraction" $
            parsesBody "main = if a then 1 else\n  x\n       -1"
                (ifThenElse (var "a") (int 1) (BinOp () Minus (var "x") (int 1)))

        , testCase "in the block's column but not at the start of a line is a subtraction" $
            parsesBody "main = a\n  * bb - c"
                (BinOp () Minus (BinOp () Times (var "a") (var "bb")) (var "c"))
        ]
    ]

bodyIs :: [ByteString] -> Expr () ByteString -> Assertion
bodyIs ls = parsesBody (C8.intercalate "\n" ("main =" : ls))

parsesBody :: ByteString -> Expr () ByteString -> Assertion
parsesBody src expected =
    case runModule src of
        Left err -> assertFailure $ "parse error: " <> C8.unpack err
        Right md -> getFunDefns md @?= [Fun "main" expected]

rejectsBody :: [ByteString] -> Assertion
rejectsBody ls =
    case runModule (C8.intercalate "\n" ("main =" : ls)) of
        Left _   -> pure ()
        Right md -> assertFailure [i|expected a parse error, got #{getFunDefns md}|]

thenDo :: Expr () ByteString -> Expr () ByteString -> Expr () ByteString
thenDo e rest = Case () e [(PDataCon "Core.()" [], rest)]

rejects :: ByteString -> Assertion
rejects src =
    case runUntypedExpr src of
        Left _  -> pure ()
        Right e -> assertFailure [i|expected a parse error, got #{e}|]

outOfRange :: ByteString -> Assertion
outOfRange src =
    case runUntypedExpr src of
        Left err | "is out of range" `C8.isInfixOf` err -> pure ()
        result -> assertFailure [i|expected an out of range literal, got #{show result}|]

parsesTo :: ByteString -> Expr () ByteString -> Assertion
parsesTo src expected =
    case runUntypedExpr src of
        Left err -> assertFailure $ "parse error: " <> C8.unpack err
        Right e  -> e @?= expected

var :: ByteString -> Expr () ByteString
var = Term . Var ()

call :: ByteString -> Expr () ByteString -> Expr () ByteString -> Expr () ByteString
call f x y = App () (var f) [x, y]

int :: Int -> Expr () ByteString
int = Term . LitInt

word :: Word -> Expr () ByteString
word = Term . LitWord

ifThenElse :: Expr () ByteString -> Expr () ByteString -> Expr () ByteString -> Expr () ByteString
ifThenElse c a b = Case () c [(PDataCon "Core.True" [], a), (PDataCon "Core.False" [], b)]

module Transform.HoistTest ( tests ) where

import Core.Expression
import Core.Module
import Parse.LexAndParse
import Transform.ClosureConvert
import Transform.Hoist

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Functor.Identity   (Identity (..))
import qualified Data.Set as S

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Hoist"

    [ testCase "application without lambdas is unchanged" $
        hoistsTo "f (g x)"
            [ fun "main" [] [] (app (var "f") [app (var "g") [var "x"]]) ]

    , testCase "top-level lambda becomes the function's parameters" $
        hoistsTo "\\x. x"
            [ fun "main" [] ["x"] (var "x") ]

    , testCase "inner lambda is hoisted and replaced by a closure" $
        hoistsTo "\\x. \\y. x"
            [ fun "main$0" ["x"] ["y"] (var "x")
            , fun "main" []    ["x"] (mkClo ["x"] "main$0")
            ]

    , testCase "inner closure that captures nothing still gets a MkClo" $
        hoistsTo "\\x. \\y. y"
            [ fun "main$0" [] ["y"] (var "y")
            , fun "main" [] ["x"] (mkClo [] "main$0")
            ]

    , testCase "nested lambdas are hoisted innermost first" $
        hoistsTo "\\x. \\y. \\z. x y z"
            [ fun "main$1" ["x", "y"] ["z"] (app (var "x") [var "y", var "z"])
            , fun "main$0" ["x"]      ["y"] (mkClo ["x", "y"] "main$1")
            , fun "main" []         ["x"] (mkClo ["x"] "main$0")
            ]

    , testCase "lambda in argument position is hoisted" $
        hoistsTo "\\x. f (\\y. x)"
            [ fun "main$0" ["x"] ["y"] (var "x")
            , fun "main" []    ["x"] (app (var "f") [mkClo ["x"] "main$0"])
            ]

    , testCase "sibling lambdas get distinct names" $
        hoistsTo "\\x. f (\\y. x) (\\z. z)"
            [ fun "main$0" ["x"] ["y"] (var "x")
            , fun "main$1" []    ["z"] (var "z")
            , fun "main" []    ["x"]
                (app (var "f") [mkClo ["x"] "main$0", mkClo [] "main$1"])
            ]

    , testCase "closed let-bound function is lifted and its binding removed" $
        hoistsTo "\\x. let f y = y in \\z. f z"
            [ fun "main$0" [] ["y"] (var "y")
            , fun "main$1" [] ["z"] (app (var "main$0") [var "z"])
            , fun "main" [] ["x"] (mkClo [] "main$1")
            ]

    , testCase "recursive reference in a lifted function is renamed" $
        hoistsTo "let f x = f x in f 1"
            [ fun "main$0" [] ["x"] (app (var "main$0") [var "x"])
            , fun "main" [] []    (app (var "main$0") [int 1])
            ]

    , testCase "let-bound function with free locals keeps its binding" $
        hoistsTo "\\x. let f y = x in \\z. f z"
            [ fun "main$0" ["x"] ["y"] (var "x")
            , fun "main$1" ["f"] ["z"] (app (var "f") [var "z"])
            , fun "main" []    ["x"]
                (lett [("f", mkClo ["x"] "main$0")] (mkClo ["f"] "main$1"))
            ]

    , testCase "let-bound value keeps its binding" $
        hoistsTo "\\x. let a = 1 in \\z. a"
            [ fun "main$0" ["a"] ["z"] (var "a")
            , fun "main" []    ["x"] (lett [("a", int 1)] (mkClo ["a"] "main$0"))
            ]

    , testCase "lambda parameter shadows a lifted name" $
        hoistsTo "let f x = x in \\f. f"
            [ fun "main$0" [] ["x"] (var "x")
            , fun "main$1" [] ["f"] (var "f")
            , fun "main" [] []    (mkClo [] "main$1")
            ]

    , testCase "let binder shadows a lifted name" $
        hoistsTo "let f x = x in let f = 1 in f"
            [ fun "main$0" [] ["x"] (var "x")
            , fun "main" [] []    (lett [("f", int 1)] (var "f"))
            ]

    , testCase "lifted name is not renamed outside its let" $
        hoistsTo "g (let f x = x in f) f"
            [ fun "main$0" [] ["x"] (var "x")
            , fun "main" [] []    (app (var "g") [var "main$0", var "f"])
            ]

    , testCase "globals are referenced directly" $
        hoistsModuleTo [("main", "\\x. \\y. g x"), ("g", "\\a. a")]
            [ fun "main$0" ["x"] ["y"] (app (var "g") [var "x"])
            , fun "main" []    ["x"] (mkClo ["x"] "main$0")
            , fun "g"    []    ["a"] (var "a")
            ]

    , testCase "hoisted names are numbered per top level, under its name" $
        hoistsModuleTo [("main", "\\x. \\y. x"), ("Data.List.other", "\\a. \\b. \\c. a")]
            [ fun "main$0"            ["x"] ["y"] (var "x")
            , fun "Data.List.other$1" ["a"] ["c"] (var "a")
            , fun "Data.List.other$0" ["a"] ["b"] (mkClo ["a"] "Data.List.other$1")
            , fun "main"              []    ["x"] (mkClo ["x"] "main$0")
            , fun "Data.List.other"   []    ["a"] (mkClo ["a"] "Data.List.other$0")
            ]

    , testCase "mixed lifted and captured bindings" $
        hoistsTo "let f x = f x in let a = 1 in let g y = a in g f"
            [ fun "main$0" []    ["x"] (app (var "main$0") [var "x"])
            , fun "main$1" ["a"] ["y"] (var "a")
            , fun "main" []    []
                (lett [("a", int 1)]
                    (lett [("g", mkClo ["a"] "main$1")]
                        (app (var "g") [var "main$0"])))
            ]

    , testCase "lambda in a case alternative is hoisted" $
        hoistsExprTo
            (eLam ["x"] (Case () (eVar "x")
                [ (PDataCon "Cons" [PVar "h", PWild], eLam ["y"] (eVar "h")) ]))
            [ fun "main$0" ["h"] ["y"] (var "h")
            , fun "main" []    ["x"]
                (caseOf (var "x") [ (PDataCon "Cons" [PVar "h", PWild], mkClo ["h"] "main$0") ])
            ]

    , testCase "lifted name is renamed in scrutinee and constructor fields" $
        hoistsExprTo
            (Let [((), "f", eLam ["x"] (eVar "x"))]
                 (Case () (eVar "f")
                     [ (PWild, DataCon () "Cons" [eVar "f", DataCon () "Nil" []]) ]))
            [ fun "main$0" [] ["x"] (var "x")
            , fun "main" [] []
                (caseOf (var "main$0") [ (PWild, dataCon "Cons" [var "main$0", dataCon "Nil" []]) ])
            ]

    , testCase "pattern variable shadows a lifted name" $
        hoistsExprTo
            (Let [((), "f", eLam ["x"] (eVar "x"))]
                 (Case () (eVar "v")
                     [ (PDataCon "Cons" [PVar "f", PWild], eVar "f")
                     , (PWild, eVar "f") ]))
            [ fun "main$0" [] ["x"] (var "x")
            , fun "main" [] []
                (caseOf (var "v")
                    [ (PDataCon "Cons" [PVar "f", PWild], var "f")
                    , (PWild, var "main$0") ])
            ]
    ]

hoistsTo :: ByteString -> [HFun () ByteString] -> Assertion
hoistsTo src = hoistsModuleTo [("main", src)]

hoistsModuleTo :: [(ByteString, ByteString)] -> [HFun () ByteString] -> Assertion
hoistsModuleTo srcs expected =

    case traverse (\(n, src) -> Fun n <$> runUntypedExpr src) srcs of

        Left err ->
            assertFailure $ "parse error: " <> C8.unpack err

        Right parsed ->
            hoistsParsedTo parsed expected

hoistsExprTo :: Expr () ByteString -> [HFun () ByteString] -> Assertion
hoistsExprTo e = hoistsParsedTo [Fun "main" e]

hoistsParsedTo :: [Fun (Expr () ByteString) ByteString] -> [HFun () ByteString] -> Assertion
hoistsParsedTo parsed expected = do
    let Identity cc               = closureConvert (mempty { getFunDefns = parsed }) :: Identity (Module (CCExpr () ByteString) ByteString)
        Identity (HModule actual) = hoist cc
    actual @?= expected

eVar :: ByteString -> Expr () ByteString
eVar = Term . Var ()

eLam :: [ByteString] -> Expr () ByteString -> Expr () ByteString
eLam = Lam ()

fun :: ByteString -> [ByteString] -> [ByteString] -> HExpr () ByteString -> HFun () ByteString
fun name env = HFun name () (S.fromList env)

var :: ByteString -> HExpr () ByteString
var = HTerm . Var ()

int :: Int -> HExpr () ByteString
int = HTerm . LitInt

app :: HExpr () ByteString -> [HExpr () ByteString] -> HExpr () ByteString
app = HApp ()

mkClo :: [ByteString] -> ByteString -> HExpr () ByteString
mkClo env = HMkClo () (S.fromList env)

dataCon :: ByteString -> [HExpr () ByteString] -> HExpr () ByteString
dataCon = HDataCon ()

caseOf :: HExpr () ByteString -> [(Pattern ByteString, HExpr () ByteString)] -> HExpr () ByteString
caseOf = HCase ()

lett :: [(ByteString, HExpr () ByteString)] -> HExpr () ByteString -> HExpr () ByteString
lett bs = HLet [((), n, e) | (n, e) <- bs]

module TypeSystem.InferTest ( tests ) where

import Core.Expression
import Core.Module
import Loader                 (loadSource)
import Parse.LexAndParse
import Pipeline               (compileProgram)
import Support                (withPrelude)
import TypeSystem.Class       (TypeOf (..))
import TypeSystem.InferModule
import TypeSystem.Types

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List             (isInfixOf)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Infer"

    [ testCase "integer literal" $
        typesTo [("main", "1")] [("main", "Int")]

    , testCase "string literal" $
        typesTo [("main", "\"hi\"")] [("main", "String")]

    , testCase "identity is polymorphic" $
        typesTo [("id", "\\x. x")] [("id", "a0 -> a0")]

    , testCase "two-argument function" $
        typesTo [("k", "\\x y. x")] [("k", "(a0, b0) -> a0")]

    , testCase "top-level functions are instantiated at each use" $
        typesTo [ ("id", "\\x. x"), ("k", "\\x y. x"), ("main", "k (id 1) (id True)") ]
                [ ("id", "a0 -> a0"), ("k", "(a0, b0) -> a0"), ("main", "Int") ]

    , testCase "partial application gives an arrow over the rest" $
        typesTo [ ("k", "\\x y. x"), ("main", "k 1") ]
                [ ("k", "(a0, b0) -> a0"), ("main", "a0 -> Int") ]

    , testCase "a function's arity is part of its type" $
        typesTo [("main", "let apply = \\f. f 1 2 in apply (\\a b. a)")] [("main", "Int")]

    , testCase "let-bound recursive function" $
        typesTo [("main", "let f x = f x in f 1")] [("main", "a0")]

    , testCase "mutually recursive top-level functions" $
        typesTo [ ("ping", "\\n. pong n"), ("pong", "\\n. ping n"), ("main", "ping 1") ]
                [ ("ping", "a0 -> b0"), ("pong", "a0 -> b0"), ("main", "a0") ]

    , testCase "a function may refer to one defined after it" $
        typesTo [ ("main", "id 1"), ("id", "\\x. x") ]
                [ ("main", "Int"), ("id", "a0 -> a0") ]

    , testCase "three-way mutual recursion, used from outside the cycle" $
        typesTo [ ("main", "a 1")
                , ("a", "\\n. b n")
                , ("b", "\\n. c n")
                , ("c", "\\n. a n")
                , ("id", "\\x. x")
                , ("d", "\\n. id (a n)") ]
                [ ("main", "a0"), ("a", "a0 -> b0"), ("b", "a0 -> b0"), ("c", "a0 -> b0")
                , ("id", "a0 -> a0"), ("d", "a0 -> b0") ]

    , testCase "two cycles, one depending on the other" $
        typesTo [ ("p", "\\n. q (r n)"), ("q", "\\n. p n")
                , ("r", "\\n. s n"), ("s", "\\n. r 1") ]
                [ ("p", "Int -> a0"), ("q", "Int -> a0")
                , ("r", "Int -> a0"), ("s", "Int -> a0") ]

    , testCase "data constructors and case" $
        typesModuleTo [listDefn]
            [ ("main", eCase (DataCon () "Cons" [int 1, DataCon () "Nil" []])
                         [ (PDataCon "Cons" [PVar "x", PWild], eVar "x")
                         , (PDataCon "Nil" [], int 0) ]) ]
            [ ("main", "Int") ]

    , testCase "nullary constructor is polymorphic" $
        typesModuleTo [listDefn] [("main", DataCon () "Nil" [])] [("main", "List a0")]

    , testCase "every node is annotated" $
        annotatesTo [("id", "\\x. x"), ("main", "id 1")] "main" $
            App typeInt (Term (Var (TyArr [typeInt] typeInt) "id")) [Term (LitInt 1)]

    , testCase "over-application is rejected" $
        failsWith [("k", "\\x y. x"), ("main", "k 1 2 3")] "over-application"

    , testCase "applying a literal is rejected" $
        failsWith [("main", "1 2")] "not a function"

    , testCase "unbound variable is rejected" $
        failsWith [("main", "f 1")] "Not in scope: function f"

    , testCase "unknown arity is rejected" $
        failsWith [("main", "\\f. f 1")] "ambiguous arity"

    , testCase "passing a function of too few parameters is rejected" $
        failsWith [("main", "let apply = \\f. f 1 2 in apply (\\x. x)")] "over-application"

    , testCase "arity mismatch is rejected" $
        failsModuleWith [listDefn]
            [ ("main", DataCon () "Cons" [ Lam () ["x"] (eVar "x")
                                         , DataCon () "Cons" [ Lam () ["x", "y"] (eVar "x")
                                                             , DataCon () "Nil" [] ] ]) ]
            "arity mismatch"

    , testCase "too many constructor fields are rejected" $
        failsModuleWith [listDefn]
            [("main", DataCon () "Cons" [int 1, DataCon () "Nil" [], DataCon () "Nil" []])]
            "expects 2 field(s)"

    , testCase "a constructor given no fields is a function" $
        typesModuleTo [listDefn] [("main", DataCon () "Cons" [])]
            [("main", "(a0, List a0) -> List a0")]

    , testCase "a constructor given some fields is a function over the rest" $
        typesModuleTo [listDefn] [("main", DataCon () "Cons" [int 1])]
            [("main", "List Int -> List Int")]

    , testCase "constructor pattern field count is checked" $
        failsModuleWith [listDefn]
            [("main", eCase (DataCon () "Nil" []) [(PDataCon "Cons" [PVar "x"], eVar "x")])]
            "expects 2 field(s)"

    , testCase "arithmetic is on Ints" $
        typesTo [("main", "\\x y. x + y * 2")] [("main", "(Int, Int) -> Int")]

    , testCase "logic is on Bools" $
        typesTo [("main", "\\x y. x && y || True")] [("main", "(Bool, Bool) -> Bool")]

    , testCase "equality is polymorphic and gives a Bool" $
        typesTo [("eq", "\\x y. x == y")] [("eq", "(a0, a0) -> Bool")]

    , testCase "equality's operands must have the same type" $
        failsWith [("main", "1 == True")] "Unification fail"

    , testCase "subtraction and division are on Ints" $
        typesTo [("main", "\\x y. x - y / 2")] [("main", "(Int, Int) -> Int")]

    , testCase "inequality is polymorphic and gives a Bool" $
        typesTo [("ne", "\\x y. x /= y")] [("ne", "(a0, a0) -> Bool")]

    , testCase "ordering comparisons are on Ints and give a Bool" $ do
        typesTo [("main", "\\x y. x < y")]  [("main", "(Int, Int) -> Bool")]
        typesTo [("main", "\\x y. x <= y")] [("main", "(Int, Int) -> Bool")]
        typesTo [("main", "\\x y. x > y")]  [("main", "(Int, Int) -> Bool")]
        typesTo [("main", "\\x y. x >= y")] [("main", "(Int, Int) -> Bool")]

    , testCase "comparisons combine with logic" $
        typesTo [("main", "\\x. 0 <= x && x < 10 || x == 100")] [("main", "Int -> Bool")]

    , testCase "ordering on a Bool is rejected" $
        failsWith [("main", "True < False")] "Unification fail"

    , testCase "arithmetic on a Bool is rejected" $
        failsWith [("main", "1 + True")] "Unification fail"

    , testCase "logic on an Int is rejected" $
        failsWith [("main", "True && 1")] "Unification fail"

    , testCase "a binop is annotated with its result type" $
        annotatesTo [("main", "1 == 2")] "main" $
            BinOp typeBool Equals (Term (LitInt 1)) (Term (LitInt 2))

    , testCase "a function called in a binop is found in the call graph" $
        typesTo [ ("main", "inc 1 + 1"), ("inc", "\\n. n + 1") ]
                [ ("main", "Int"), ("inc", "Int -> Int") ]

    , testCase "a signature fixes a polymorphic definition's type" $
        typesSignedTo [("id", "Int -> Int")] [("id", "\\x. x"), ("main", "id 1")]
                      [("id", "Int -> Int"), ("main", "Int")]

    , testCase "a signature's annotations reach every node" $
        annotatesSignedTo [("id", "Int -> Int")] [("id", "\\x. x")] "id" $
            Lam (TyArr [typeInt] typeInt) ["x"] (Term (Var typeInt "x"))

    , testCase "a definition that contradicts its signature is rejected" $
        failsSignedWith [("f", "Int -> Bool")] [("f", "\\x. x + 1")] "Unification fail"

    , testCase "a definition less polymorphic than its signature is rejected" $
        failsSignedWith [("f", "a -> a")] [("f", "\\x. x + 1")] "less polymorphic"

    , testCase "a signature's type variables are distinct" $
        failsSignedWith [("k", "a -> b -> a")] [("k", "\\x y. y")] "less polymorphic"

    , testCase "a signature's arity is checked" $
        failsSignedWith [("k", "a -> b -> a")] [("k", "\\x. \\y. x")] "arity mismatch"

    , testCase "a signed function is polymorphic in its own recursion" $
        typesSignedTo [("f", "a -> Int")]
                      [("f", "\\x. let g = f 1 in let h = f True in 0")]
                      [("f", "a0 -> Int")]

    , testCase "a signed function is used at its declared type" $
        failsSignedWith [("f", "Int -> Int")] [("f", "\\x. x"), ("main", "f True")] "Unification fail"

    , testCase "a signature for an undefined function is rejected" $
        failsSignedWith [("g", "Int")] [("main", "1")] "not defined"

    , testCase "duplicate signatures are rejected" $
        failsSignedWith [("main", "Int"), ("main", "Int")] [("main", "1")] "duplicate type signature"

    , testCase "a signature's type constructors must exist" $
        failsSignedWith [("main", "Foo")] [("main", "1")] "Not in scope: type Foo"

    , testCase "if-then-else gives its branches' type" $
        typesTo [("f", "\\x. if x == 0 then x else x + 1")] [("f", "Int -> Int")]

    , testCase "if-then-else's condition must be a Bool" $
        failsWith [("main", "if 1 then 2 else 3")] "Unification fail"

    , testCase "if-then-else's branches must have the same type" $
        failsWith [("main", "if True then 1 else False")] "Unification fail"

    , testCase "pipeline runs if-then-else" $
        compiles "abs n = if n == 0 then 0 else n * 2\nmain = abs 3"

    , testCase "pipeline runs on a typed module, with Core in scope" $
        compiles "id x = x\nmain = case id True of\n  True -> 1\n  False -> 2"

    , testGroup "polymorphic recursion"

        [ testCase "a signed function calling itself at a larger type is rejected, though unused" $
            rejectsWith (C8.unlines
                [ "List a = Nil | Cons a (List a)"
                , "f : a -> Int -> Int"
                , "f x n = case n of"
                , "  0 -> 0"
                , "  _ -> f (Cons x Nil) (n - 1)"
                , "main = 7"
                ]) "Main.f calls itself at type (Main.List a0, Int) -> Int"

        , testCase "a cycle through a signed function is rejected" $
            rejectsWith (C8.unlines
                [ "List a = Nil | Cons a (List a)"
                , "g : a -> Int"
                , "g x = h x"
                , "h x = g (Cons x Nil)"
                , "main = 7"
                ]) "Main.h calls Main.g at type Main.List a0 -> Int"

        , testCase "recursion over a nested data type is rejected" $
            rejectsWith (C8.unlines
                [ "List a = Nil | Cons a (List a)"
                , "Nested a = Done | N a (Nested (List a))"
                , "depth : Nested a -> Int"
                , "depth t = case t of"
                , "  Done -> 0"
                , "  N x rest -> 1 + depth rest"
                , "main = 7"
                ]) "polymorphic recursion is not supported"

        , testCase "recursion that reorders type variables is accepted" $
            compiles (C8.unlines
                [ "f : a -> b -> Int -> Int"
                , "f x y n = if n == 0 then 0 else f y x (n - 1)"
                , "main = f 1 True 3"
                ])

        , testCase "recursion at a closed type is accepted" $
            compiles (C8.unlines
                [ "f : a -> Int -> Int"
                , "f x n = if n == 0 then 0 else f True (n - 1)"
                , "main = f 1 3"
                ])

        , testCase "recursion at the same type is accepted" $
            compiles (C8.unlines
                [ "List a = Nil | Cons a (List a)"
                , "Maybe a = Nothing | Just a"
                , "map : (a -> b) -> List a -> List b"
                , "map f xs = case xs of"
                , "  Nil -> Nil"
                , "  Cons y ys -> Cons (f y) (map f ys)"
                , "catMaybes xs = case xs of"
                , "  Nil -> Nil"
                , "  Cons Nothing ys -> catMaybes ys"
                , "  Cons (Just y) ys -> Cons y (catMaybes ys)"
                , "main = catMaybes (map Just (Cons 1 Nil))"
                ])
        ]
    ]

compiles :: ByteString -> Assertion
compiles src =
    fmap (>>= compileProgram) (loadSource [] src) >>= \case
            Left err -> assertFailure (C8.unpack err)
            Right _  -> pure ()

rejectsWith :: ByteString -> String -> Assertion
rejectsWith src msg =
    fmap (>>= compileProgram) (loadSource [] src) >>= \case
            Left err | msg `isInfixOf` C8.unpack err -> pure ()
                     | otherwise -> assertFailure $ "wrong error: " <> C8.unpack err
            Right _  -> assertFailure "expected an error"

listDefn :: DataDefn ByteString
listDefn = DataDefn "List" ["a"]
    [ DCon "Nil" []
    , DCon "Cons" [TyVar "a", TyApp (TyCon "List") (TyVar "a")] ]

parseModule :: [(ByteString, ByteString)] -> Either ByteString (Module (Expr () ByteString) ByteString)
parseModule defs = Module [] [] <$> traverse (\(n, src) -> Fun n <$> runUntypedExpr src) defs

-- | Infers a module after merging Core into it.
infer :: Module (Expr () ByteString) ByteString
      -> IO (Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString))
infer md = (>>= inferModule) <$> withPrelude md

inferEither :: Either ByteString (Module (Expr () ByteString) ByteString)
            -> IO (Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString))
inferEither = either (pure . Left) infer

typesTo :: [(ByteString, ByteString)] -> [(ByteString, String)] -> Assertion
typesTo defs expected =
    either (assertFailure . ("parse error: " <>) . C8.unpack)
           (\md -> typesModuleTo [] [ (n, e) | Fun n e <- getFunDefns md ] expected)
           (parseModule defs)

typesModuleTo :: [DataDefn ByteString] -> [(ByteString, Expr () ByteString)] -> [(ByteString, String)] -> Assertion
typesModuleTo dataDefns defs expected =
    infer (Module dataDefns [] [ Fun n e | (n, e) <- defs ]) >>= \case
        Left err -> assertFailure $ "type error: " <> C8.unpack err
        Right md -> [ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md ] @?= expected

annotatesTo :: [(ByteString, ByteString)] -> ByteString -> Expr (Type ByteString) ByteString -> Assertion
annotatesTo defs name expected =
    inferEither (parseModule defs) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> lookup name [ (n, e) | Fun n e <- getFunDefns md ] @?= Just expected

failsWith :: [(ByteString, ByteString)] -> String -> Assertion
failsWith defs msg =
    either (assertFailure . ("parse error: " <>) . C8.unpack)
           (\md -> failsModuleWith [] [ (n, e) | Fun n e <- getFunDefns md ] msg)
           (parseModule defs)

failsModuleWith :: [DataDefn ByteString] -> [(ByteString, Expr () ByteString)] -> String -> Assertion
failsModuleWith dataDefns defs msg =
    infer (Module dataDefns [] [ Fun n e | (n, e) <- defs ]) >>= \case
        Left err | msg `isInfixOf` C8.unpack err -> pure ()
                 | otherwise -> assertFailure $ "wrong error: " <> C8.unpack err
        Right md -> assertFailure $ "expected a type error, got: "
                                 <> show [ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md ]

-- | Signatures, given as source, and definitions.
signedModule :: [(ByteString, ByteString)] -> [(ByteString, ByteString)]
             -> Either ByteString (Module (Expr () ByteString) ByteString)
signedModule sigs defs = do
    md <- parseModule defs
    ts <- traverse (\(n, t) -> runModule (n <> " : " <> t)) sigs
    pure md { getTypeSigs = concatMap getTypeSigs ts }

typesSignedTo :: [(ByteString, ByteString)] -> [(ByteString, ByteString)] -> [(ByteString, String)] -> Assertion
typesSignedTo sigs defs expected =
    inferEither (signedModule sigs defs) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> [ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md ] @?= expected

annotatesSignedTo :: [(ByteString, ByteString)] -> [(ByteString, ByteString)] -> ByteString
                  -> Expr (Type ByteString) ByteString -> Assertion
annotatesSignedTo sigs defs name expected =
    inferEither (signedModule sigs defs) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> lookup name [ (n, e) | Fun n e <- getFunDefns md ] @?= Just expected

failsSignedWith :: [(ByteString, ByteString)] -> [(ByteString, ByteString)] -> String -> Assertion
failsSignedWith sigs defs msg =
    inferEither (signedModule sigs defs) >>= \case
        Left err | msg `isInfixOf` C8.unpack err -> pure ()
                 | otherwise -> assertFailure $ "wrong error: " <> C8.unpack err
        Right md -> assertFailure $ "expected a type error, got: "
                                 <> show [ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md ]

eVar :: ByteString -> Expr () ByteString
eVar = Term . Var ()

int :: Int -> Expr () ByteString
int = Term . LitInt

eCase :: Expr () ByteString -> [(Pattern ByteString, Expr () ByteString)] -> Expr () ByteString
eCase = Case ()

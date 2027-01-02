module Parse.ModuleTest (tests) where

import Core.Expression
import Core.Module
import Parse.LexAndParse
import Pretty.Class
import TypeSystem.Types

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Set as S
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, localOption, mkTimeout, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Parse.Module"

    [ testCase "simple definition" $
        funsAre "x = 5" [Fun "x" (int 5)]

    , testCase "arguments become a lambda" $
        funsAre "f x y = x + y"
            [Fun "f" (Lam () ["x", "y"] (BinOp () Plus (var "x") (var "y")))]

    , testCase "definitions split at line starts" $
        funsAre "f x = g x\ng y = y\nmain = f 1"
            [ Fun "f"    (Lam () ["x"] (App () (var "g") [var "x"]))
            , Fun "g"    (Lam () ["y"] (var "y"))
            , Fun "main" (App () (var "f") [int 1])
            ]

    , testCase "indented continuation belongs to the definition" $
        funsAre "f x =\n  g\n    x\nh = 1"
            [ Fun "f" (Lam () ["x"] (App () (var "g") [var "x"]))
            , Fun "h" (int 1)
            ]

    , testGroup "comments"

        [ testCase "run to the end of the line" $
            funsAre "x = 5 -- five\ny = 6--six" [Fun "x" (int 5), Fun "y" (int 6)]

        , testCase "can be lines of their own, at any indentation" $
            funsAre "-- a\n  -- b\n\nf x =\n-- c\n  g\n        -- d\n    x\n--\nh = 1\n-- e"
                [ Fun "f" (Lam () ["x"] (App () (var "g") [var "x"]))
                , Fun "h" (int 1)
                ]

        , testCase "don't split a block" $
            getFunDefns <$> runModule "f =\n    a\n-- c\n    -- d\n    b"
                @?= getFunDefns <$> runModule "f =\n    a\n    b"

        , testCase "end at any line ending" $
            funsAre "x = 5 -- a\r\ny = 6 -- b\rz = 7" [Fun "x" (int 5), Fun "y" (int 6), Fun "z" (int 7)]

        , testCase "aren't found in strings" $
            funsAre "x = \"a -- b\"" [Fun "x" (Term (LitString "a -- b"))]

        , testCase "can contain anything" $
            funsAre "x = 5 -- \" -- let ( \\ #\ny = 6" [Fun "x" (int 5), Fun "y" (int 6)]

        , testCase "aren't two separate minuses" $
            funsAre "f = \\x. x - -1" [Fun "f" (Lam () ["x"] (BinOp () Minus (var "x") (int (-1))))]

        , testCase "can be all there is" $
            funsAre "-- nothing" []
        ]

    , testCase "a signature can name a qualified type" $
        typeSigsAre "f : M.Maybe Int -> Data.List.List a"
            [TypeSig "f" [] (tyArr [TyApp (TyCon "M.Maybe") (TyCon "Int")]
                                (TyApp (TyCon "Data.List.List") (TyVar "a")))]

    , testCase "spaces around the dot don't make a qualified name" $
        case runModule "main = M . f" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected a parse error, got #{r}|]

    , testCase "a definition's name can't be qualified" $
        case runModule "M.f = 1" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected a parse error, got #{r}|]

    , testCase "comparisons don't chain" $
        case runModule "f = a == b == c" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected a parse error, got #{r}|]

    , testCase "parenthesised comparisons chain" $
        funsAre "f = (a < b) == c"
            [Fun "f" (call "==" (call "<" (var "a") (var "b")) (var "c"))]

    , testCase "data definition" $
        dataDefnsAre "data List a = Nil | Cons a (List a)"
            [DataDefn "List" ["a"]
                [ DCon "Nil" []
                , DCon "Cons" [TyVar "a", TyApp (TyCon "List") (TyVar "a")]
                ]]

    , testCase "data definition over several lines" $
        dataDefnsAre "data Either a b\n  = Left a\n  | Right b\ndata Bool2 = T | F"
            [ DataDefn "Either" ["a", "b"] [DCon "Left" [TyVar "a"], DCon "Right" [TyVar "b"]]
            , DataDefn "Bool2" [] [DCon "T" [], DCon "F" []]
            ]

    , testCase "a newtype has one constructor, with one field" $ do
        parsed "newtype Id a = Id a\nlinear newtype File = File Int\ndata Box a = Box a" $ \pm ->
            (getNewtypes pm, getLinears pm) @?= (S.fromList ["Id", "File"], S.fromList ["File"])
        refused "one constructor, with one field" "1:14" "newtype A = A"
        refused "one constructor, with one field" "1:19" "newtype A = A Int Int"
        refused "one constructor, with one field" "1:19" "newtype A = A Int | B Int"
        refused "one constructor, with one field" "2:1" "newtype A = A\nmain = 3"

    , testCase "a type's definition has to say which it is" $ do
        refused "starts with data or newtype" "1:3" "A = A Int"
        parsed "data = 1\nnewtype x = x" $ \pm -> map (\(Fun f _) -> f) (getFunDefns pm) @?= ["data", "newtype"]

    , testCase "nullary constructor doesn't take the next line" $
        dataDefnsAre "data Unit = Unit\ndata Other = Other"
            [ DataDefn "Unit"  [] [DCon "Unit" []]
            , DataDefn "Other" [] [DCon "Other" []]
            ]

    , testCase "() is a type, a value and a pattern" $
        parsed "f : () -> Maybe ()\nf x = case x of\n  () -> Just ()" $ \pm -> do
            getTypeSigs pm @?= [TypeSig "f" [] (tyArr [TyCon "Core.()"] (TyApp (TyCon "Maybe") (TyCon "Core.()")))]
            getFunDefns pm @?= [Fun "f" (Lam () ["x"] (Case () (var "x") [(unitP, DataCon () "Just" [DataCon () "Core.()" []])]))]

    , testCase "a () parameter is matched against ()" $ do
        funsAre "f () = 1"
            [Fun "f" (Lam () ["unit_0"] (Case () (var "unit_0") [(unitP, int 1)]))]
        funsAre "f () x () = x"
            [Fun "f" (Lam () ["unit_0", "x", "unit_2"]
                         (Case () (var "unit_0") [(unitP, Case () (var "unit_2") [(unitP, var "x")])]))]
        funsAre "f = \\(). 1"
            [Fun "f" (Lam () ["unit_0"] (Case () (var "unit_0") [(unitP, int 1)]))]

    , testCase "() can't be defined as a function" $
        case runModule "() x = 1" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected a parse error, got #{r}|]

    , testCase "a _ parameter is ignored" $ do
        funsAre "f _ = 1"
            [Fun "f" (Lam () ["ignored_0"] (int 1))]
        funsAre "f _ x _ () = x"
            [Fun "f" (Lam () ["ignored_0", "x", "ignored_2", "unit_3"]
                         (Case () (var "unit_3") [(unitP, var "x")]))]
        funsAre "f = \\_ x. x"
            [Fun "f" (Lam () ["ignored_0", "x"] (var "x"))]
        funsAre "f = let g _ = 1 in g"
            [Fun "f" (Let [((), "g", Lam () ["ignored_0"] (int 1))] (var "g"))]

    , testCase "and is still a hole in the body" $
        funsAre "f _ = _"
            [Fun "f" (Lam () ["ignored_0"] (var "_"))]

    , testCase "_ can't be defined as a function" $
        case runModule "_ x = 1" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected a parse error, got #{r}|]

    , testCase "type signature" $
        typeSigsAre "f : Int"
            [TypeSig "f" [] (TyCon "Int")]

    , testCase "bracketed parameters are taken at once" $
        typeSigsAre "f : (Int, List a) -> Bool"
            [TypeSig "f" [] (tyArr [TyCon "Int", TyApp (TyCon "List") (TyVar "a")] (TyCon "Bool"))]

    , testCase "arrows associate to the right" $
        typeSigsAre "f : a -> b -> c\ng : a -> (b -> c)\nh : (a -> b) -> c"
            [ TypeSig "f" [] (tyArr [TyVar "a"] (tyArr [TyVar "b"] (TyVar "c")))
            , TypeSig "g" [] (tyArr [TyVar "a"] (tyArr [TyVar "b"] (TyVar "c")))
            , TypeSig "h" [] (tyArr [tyArr [TyVar "a"] (TyVar "b")] (TyVar "c"))
            ]

    , testCase "a function parameter needs no brackets of its own" $
        typeSigsAre "f : (a -> b, (a, b) -> c) -> (a, b) -> c"
            [TypeSig "f" [] (tyArr [ tyArr [TyVar "a"] (TyVar "b")
                                   , tyArr [TyVar "a", TyVar "b"] (TyVar "c") ]
                                (tyArr [TyVar "a", TyVar "b"] (TyVar "c")))]

    , testCase "a signature's context before bracketed parameters" $
        typeSigsAre "f : (Show a, Eq b) => (a, b) -> a"
            [TypeSig "f" [Pred "Show" (TyVar "a"), Pred "Eq" (TyVar "b")] (tyArr [TyVar "a", TyVar "b"] (TyVar "a"))]

    , localOption (mkTimeout 1000000) $ testCase "nested brackets parse in time linear in their depth" $ do
        let nested 0 = "Int"
            nested n = "(" <> nested (n - 1 :: Int) <> ")"
            params 0 = "a"
            params n = "(" <> params (n - 1 :: Int) <> ", b) -> c"
        typeSigsAre ("f : " <> nested 30) [TypeSig "f" [] (TyCon "Int")]
        typeSigsAre ("f : " <> params 30) [TypeSig "f" [] (iterate (\t -> tyArr [t, TyVar "b"] (TyVar "c")) (TyVar "a") !! 30)]

    , testCase "brackets are parameters straight before an arrow, and a pair anywhere else" $ do
        let pair con a b = TyApp (TyApp (con "Core.(,)") (TyVar a)) (TyVar b)
        typeSigsAre "f : (a, b)" [TypeSig "f" [] (pair TyCon "a" "b")]
        typeSigsAre "f : (a, b) -> c" [TypeSig "f" [] (tyArr [TyVar "a", TyVar "b"] (TyVar "c"))]
        typeSigsAre "f : ((a, b)) -> c" [TypeSig "f" [] (tyArr [pair TyCon "a" "b"] (TyVar "c"))]
        typeSigsAre "f : linear (a, b) -> c" [TypeSig "f" [] (tyArr [pair (TyKind linear) "a" "b"] (TyVar "c"))]
        typeSigsAre "f : view (a, b) -> c" [TypeSig "f" [] (tyArr [TyView (pair TyCon "a" "b")] (TyVar "c"))]
        typeSigsAre "f : List (a, b) -> c" [TypeSig "f" [] (tyArr [TyApp (TyCon "List") (pair TyCon "a" "b")] (TyVar "c"))]

    , testCase "pairs print as they're written" $
        roundTrips "data (,) a b = (,) a b\n\
                   \f : ((a, b), linear (a, List (a, b)), (a, b, c)) -> (b, a)\n\
                   \f p q r = case p of\n\
                   \    (x, (y, 1)) -> (y, x)"

    , testCase "a foreign function has only a type" $
        parsed "foreign put : Bytes ->IO ()\nf = 1" $ \pm -> do
            getForeigns pm @?= [TypeSig "put" [] (TyArr [TyCon "Bytes"] (Effect (S.singleton "IO") mempty) (TyCon "Core.()"))]
            getTypeSigs pm @?= []
            getFunDefns pm @?= [Fun "f" (int 1)]

    , testCase "and prints as it's written" $
        printsAs "foreign put : (Int, Int) -> Int" ["foreign put : (Int, Int) -> Int"]

    , testCase "a foreign file is what implements them, and file is still a name" $ do
        parsed "foreign file \"a/b.c\"\nforeign file : Int -> Int\nf = 1" $ \pm -> do
            getForeignFiles pm @?= ["a/b.c"]
            getForeigns pm @?= [TypeSig "file" [] (tyArr [TyCon "Int"] (TyCon "Int"))]
        printsAs "foreign file \"a/b.c\"" ["foreign file \"a/b.c\""]

    , testCase "effects follow the arrow" $
        typeSigsAre "f : (a ->{e} b, a) ->{IO, e} b\ng : a ->{IO} b -> c\nh : a ->{} b"
            [ TypeSig "f" [] (TyArr [TyArr [TyVar "a"] (Effect mempty (S.singleton "e")) (TyVar "b"), TyVar "a"] (Effect (S.singleton "IO") (S.singleton "e")) (TyVar "b"))
            , TypeSig "g" [] (TyArr [TyVar "a"] (Effect (S.singleton "IO") mempty) (tyArr [TyVar "b"] (TyVar "c")))
            , TypeSig "h" [] (tyArr [TyVar "a"] (TyVar "b"))
            ]

    , testCase "a single effect needs no braces" $
        typeSigsAre "f : (a ->e b, a) ->e b\ng : a ->IO b -> c\nh : a -> b ->IO List c"
            [ TypeSig "f" [] (TyArr [TyArr [TyVar "a"] (Effect mempty (S.singleton "e")) (TyVar "b"), TyVar "a"] (Effect mempty (S.singleton "e")) (TyVar "b"))
            , TypeSig "g" [] (TyArr [TyVar "a"] (Effect (S.singleton "IO") mempty) (tyArr [TyVar "b"] (TyVar "c")))
            , TypeSig "h" [] (tyArr [TyVar "a"] (TyArr [TyVar "b"] (Effect (S.singleton "IO") mempty) (TyApp (TyCon "List") (TyVar "c"))))
            ]

    , testCase "but has to touch the arrow" $
        typeSigsAre "f : a -> List b"
            [TypeSig "f" [] (tyArr [TyVar "a"] (TyApp (TyCon "List") (TyVar "b")))]

    , testCase "a lone type touching the arrow is the result" $
        typeSigsAre "f : a->b->c"
            [TypeSig "f" [] (tyArr [TyVar "a"] (tyArr [TyVar "b"] (TyVar "c")))]

    , testCase "a signature's context" $
        typeSigsAre "f : Show a => a -> Bytes"
            [TypeSig "f" [Pred "Show" (TyVar "a")] (tyArr [TyVar "a"] (TyCon "Bytes"))]

    , testCase "a signature's context of several constraints" $
        typeSigsAre "f : (Show a, Eq b) => a -> b"
            [TypeSig "f" [Pred "Show" (TyVar "a"), Pred "Eq" (TyVar "b")] (tyArr [TyVar "a"] (TyVar "b"))]

    , testCase "an effect as a type's argument" $ do
        typeSigsAre "f : P {IO} a -> P {} {e}"
            [TypeSig "f" [] (tyArr [TyApp (TyApp (TyCon "P") (TyEff (Effect (S.singleton "IO") mempty))) (TyVar "a")]
                                   (TyApp (TyApp (TyCon "P") (TyEff mempty)) (TyEff (Effect mempty (S.singleton "e")))))]
        typeSigsAre "f : f{e} a -> f{} a"
            [TypeSig "f" [] (tyArr [TyApp (TyApp (TyVar "f") (TyEff (Effect mempty (S.singleton "e")))) (TyVar "a")]
                                   (TyApp (TyApp (TyVar "f") (TyEff mempty)) (TyVar "a")))]

    , testCase "a class, its methods' types ending at the next method" $
        parsed "class Show a\n    show : a -> Bytes\n    showList : List a -> Bytes\nmain = 1" $ \pm -> do
            getClasses pm @?=
                [ClassDefn [] "Show" "a" [ TypeSig "show" [] (tyArr [TyVar "a"] (TyCon "Bytes"))
                                      , TypeSig "showList" [] (tyArr [TyApp (TyCon "List") (TyVar "a")] (TyCon "Bytes")) ]]
            getFunDefns pm @?= [Fun "main" (int 1)]

    , testCase "a method's context" $
        parsed "class Any f => LFunctor f\n    lmap : (Any a, Any b) => (a -> b, f a) -> f b\nmain = 1" $ \pm ->
            getClasses pm @?=
                [ClassDefn [Pred "Any" (TyVar "f")] "LFunctor" "f"
                    [TypeSig "lmap" [Pred "Any" (TyVar "a"), Pred "Any" (TyVar "b")]
                        (tyArr [tyArr [TyVar "a"] (TyVar "b"), TyApp (TyVar "f") (TyVar "a")] (TyApp (TyVar "f") (TyVar "b")))]]

    , testCase "a class's superclass" $
        parsed "class Eq a => Ord a\n    (<=) : (a, a) -> Bool\nmain = 1" $ \pm ->
            getClasses pm @?=
                [ClassDefn [Pred "Eq" (TyVar "a")] "Ord" "a"
                    [TypeSig "<=" [] (tyArr [TyVar "a", TyVar "a"] (TyCon "Bool"))]]

    , testCase "a class's superclasses" $
        parsed "class (Eq a, Show a) => Key a\n    key : a -> Int\nmain = 1" $ \pm ->
            getClasses pm @?=
                [ClassDefn [Pred "Eq" (TyVar "a"), Pred "Show" (TyVar "a")] "Key" "a"
                    [TypeSig "key" [] (tyArr [TyVar "a"] (TyCon "Int"))]]

    , testCase "an instance's methods are functions named for it" $
        parsed "instance Show a => Show (List a)\n    show xs = 1\n    other = 2\nmain = 1" $ \pm -> do
            getInstances pm @?=
                [InstanceDefn [Pred "Show" (TyVar "a")] "Show" (TyApp (TyCon "List") (TyVar "a"))
                              [("show", "Show$List$show"), ("other", "Show$List$other")]]
            getFunDefns pm @?=
                [ Fun "Show$List$show"  (Lam () ["xs"] (int 1))
                , Fun "Show$List$other" (int 2)
                , Fun "main"            (int 1) ]

    , testCase "mixed module" $
        case runModule "data Maybe a = Nothing | Just a\nid : a -> a\nid x = x\nmain = id 1" of
            Left err -> assertFailure $ "parse error: " <> C8.unpack err
            Right pm -> do
                getDataDefns pm @?= [DataDefn "Maybe" ["a"] [DCon "Nothing" [], DCon "Just" [TyVar "a"]]]
                getTypeSigs  pm @?= [TypeSig "id" [] (tyArr [TyVar "a"] (TyVar "a"))]
                getFunDefns pm @?=
                    [ Fun "id"   (Lam () ["x"] (var "x"))
                    , Fun "main" (App () (var "id") [int 1])
                    ]

    , testCase "unparseable definition is an error" $
        case runModule "f = 1\n= 2" of
            Left _   -> pure ()
            Right pm -> assertFailure [i|expected a parse error, got #{pm}|]

    , testCase "indented definition is an error" $
        case runModule "  f = 1" of
            Left _   -> pure ()
            Right pm -> assertFailure [i|expected a parse error, got #{pm}|]

    , testCase "lets chain without staircasing" $
        printsAs "main = let a = 1 in let b = let c = a in c in a + b"
            [ "main = let a = 1 in"
            , "       let b ="
            , "         let c = a in"
            , "         c"
            , "       in"
            , "       a + b" ]

    , testCase "case alternatives line up under the case" $
        printsAs "main = let a = case x of\n             0 -> 1\n             n -> n in a"
            [ "main = let a ="
            , "         case x of"
            , "           0 -> 1"
            , "           n -> n"
            , "       in"
            , "       a" ]

    , testCase "pretty-printed module reparses to the same module" $
        roundTrips "data List a = Nil | Cons a (List a)\n\
                   \data Pair a b = Pair a b\n\
                   \newtype Money = Money Int\n\
                   \linear newtype File = File Int\n\
                   \linear data Two = Two Int Int\n\
                   \len : List a -> Int\n\
                   \len xs = 0\n\
                   \apply : (a -> b, a) -> Int -> b\n\
                   \apply f x = f x\n\
                   \main = let a = 1 in let b = a + 2 in apply (len a) b + b\n\
                   \first xs = let h = let y = xs in y in let g = \\x. let z = x in z in g h\n\
                   \second xs = let h = case xs of\n\
                   \                       Cons y (Cons _ Nil) -> y\n\
                   \                       Cons 0 _ -> case len xs of\n\
                   \                                     -1 -> 0\n\
                   \                                     n -> n\n\
                   \                       _ -> -2 in h + 1\n\
                   \(<+>) : (Int, Int) -> Int\n\
                   \(<+>) x y = let (%) a b = a in fold (<+>) x % y\n\
                   \act : (Int ->{e} Int, List (Int ->{IO} Int)) ->{IO, e} Int -> Int\n\
                   \orphan : Pair Int (List Bool)"
    ]

unitP :: Pattern ByteString
unitP = PDataCon "Core.()" []

parsed :: ByteString -> (Module (Expr () ByteString) ByteString -> Assertion) -> Assertion
parsed src k =
    case runModule src of
        Left err -> assertFailure $ "parse error: " <> C8.unpack err
        Right pm -> k pm

-- | With this in the error, and it starting here.
refused :: ByteString -> ByteString -> ByteString -> Assertion
refused why at src =
    case runModule src of
        Right _                                                         -> assertFailure (C8.unpack src <> " parses")
        Left err | why `C8.isInfixOf` err, (at <> ":") `C8.isPrefixOf` err -> pure ()
                 | otherwise                                            -> assertFailure (C8.unpack err)

roundTrips :: ByteString -> Assertion
roundTrips src = parsed src $ \pm ->
    case runModule (prettyModule pm) of
        Left err  -> assertFailure [i|reparse error: #{err}\nprinted:\n#{prettyModule pm}|]
        Right pm' -> pm' @?= pm

printsAs :: ByteString -> [ByteString] -> Assertion
printsAs src expected = parsed src $ \pm ->
    C8.lines (prettyModule pm) @?= expected

call :: ByteString -> Expr () ByteString -> Expr () ByteString -> Expr () ByteString
call f x y = App () (Term (Var () f)) [x, y]

funsAre :: ByteString -> [Fun (Expr () ByteString) ByteString] -> Assertion
funsAre src expected = parsed src $ \pm -> getFunDefns pm @?= expected

dataDefnsAre :: ByteString -> [DataDefn ByteString] -> Assertion
dataDefnsAre src expected = parsed src $ \pm -> getDataDefns pm @?= expected

typeSigsAre :: ByteString -> [TypeSig ByteString] -> Assertion
typeSigsAre src expected = parsed src $ \pm -> getTypeSigs pm @?= expected

var :: ByteString -> Expr () ByteString
var = Term . Var ()

int :: Int -> Expr () ByteString
int = Term . LitInt

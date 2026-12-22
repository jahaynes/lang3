module TypeSystem.CheckProgramTest ( tests ) where

import Core.Expression         (Expr)
import Core.Module             (Fun (..), Module (..), ModuleName (..))
import Loader                  (LoadedModule (..), fromDisk, libraryDir, loadWith)
import Pipeline                (compileProgram)
import TypeSystem.CheckProgram (CheckedModule (..), checkProgram, inferProgram)
import TypeSystem.Class        (TypeOf (..))
import TypeSystem.Common       (canonical)
import TypeSystem.InferModule  (inferModule)
import TypeSystem.Interface    (Interface (..))
import TypeSystem.Kinds        (Kind (..))
import TypeSystem.Classes      (renderPred)
import TypeSystem.Types        (Polytype (..), Type (..), renderType)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.List               (intercalate, nub)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "CheckProgram"

    [ testGroup "agrees with checking the whole program at once"

        [ testCase "an unsigned generic function used from another module" $
            agrees [("A", "twice : (a -> a, a) -> a\ntwice f x = f (f x)\npair x y = Pair x y\nPair a b = Pair a b")]
                   "import A\nmain = case pair (twice (\\n. n + 1) 1) True of\n  Pair n b -> n"

        , testCase "signed functions, data types and a chain of imports" $
            agrees [ ("Data.List", "List a = Nil | Cons a (List a)\nmap : (a -> b, List a) -> List b\nmap f xs = case xs of\n  Nil -> Nil\n  Cons y ys -> Cons (f y) (map f ys)")
                   , ("Data.Option", "import Data.List\nOption a = None | Some a\ncatOptions : List (Option a) -> List a\ncatOptions xs = case xs of\n  Nil -> Nil\n  Cons m ms -> case m of\n    None -> catOptions ms\n    Some x -> Cons x (catOptions ms)") ]
                   "import Data.List\nimport Data.Option\nxs = catOptions (map Some (Cons 1 Nil))"
        ]

    , testGroup "interfaces"

        [ testCase "hold only what the module exports" $
            ifaceOf [("A", "export (f, Box, T(..))\nf x = g x\ng x = x\nBox = MkBox Int\nT a = C a | D")] "A" >>= \iface -> do
                M.keys (ifaceFunctions iface)    @?= ["A.f"]
                ifaceTypes iface                 @?= M.fromList [("A.Box", Star), ("A.T", KArr Star Star)]
                M.keys (ifaceConstructors iface) @?= ["A.C", "A.D"]

        , testCase "type schemes are renamed by order of appearance" $
            ifaceOf [("A", "k x y = x\nflip : ((b, a) -> c, a, b) -> c\nflip f x y = f y x")] "A" >>= \iface -> do
                fmap render (ifaceFunctions iface) @?= M.fromList
                    [ ("A.k",    "forall a0 b0. (a0, b0) -> a0")
                    , ("A.flip", "forall a0 b0 c0. ((a0, b0) -> c0, b0, a0) -> c0") ]

        , testCase "constructors have their type schemes" $
            ifaceOf [("A", "T a = C a Int | D")] "A" >>= \iface ->
                fmap render (ifaceConstructors iface) @?= M.fromList
                    [ ("A.C", "forall a0. (a0, Int) -> A.T a0"), ("A.D", "forall a0. A.T a0") ]

        , testCase "arities count a definition's parameters, not its type's" $
            ifaceOf [("A", "f x y = x + y\ng = f\nh = 1")] "A" >>= \iface ->
                ifaceArities iface @?= M.fromList [("A.f", 2), ("A.g", 0), ("A.h", 0)]

        , testCase "hold what the module re-exports" $
            ifaceOf [("A", "id x = x\nf n = n + 1\nT a = C a"), ("B", "import A\nexport (id, T(..))")] "B" >>= \iface -> do
                fmap render (ifaceFunctions iface)    @?= M.fromList [("A.id", "forall a0. a0 -> a0")]
                fmap render (ifaceConstructors iface) @?= M.fromList [("A.C", "forall a0. a0 -> A.T a0")]
                ifaceTypes iface                      @?= M.fromList [("A.T", KArr Star Star)]
                ifaceArities iface                    @?= M.fromList [("A.id", 1)]
                M.keys (ifaceGenerics iface)          @?= ["A.id"]

        , testCase "a re-exported type is the same type" $
            agrees [("A", "T = C Int"), ("B", "import A\nexport (T(..))"), ("D", "import A\nget t = case t of\n  C n -> n")]
                   "import B\nimport D\nmain = get (C 1)"
        ]

    , testGroup "foreign functions"

        [ testCase "are exported, with their declared types" $
            ifaceOf [("A", "export (f)\nforeign f : Int ->IO ()\nforeign g : Int ->IO ()")] "A" >>= \iface ->
                fmap render (ifaceFunctions iface) @?= M.fromList [("A.f", "Int ->{IO} ()")]

        , testCase "are called from another module like any other" $
            agrees [("A", "foreign f : Int ->IO ()")] "import A\nmain () = let u = f 1 in 0"

        , testCase "can't be private and used from another module" $
            load [("A", "export (g)\nforeign f : Int ->IO ()\ng = 1")] "import A\nmain () = let u = f 1 in 0" >>= \case
                Left _  -> pure ()
                Right _ -> assertFailure "expected an error"

        , testCase "can't be defined too" $
            failsWith [] "foreign f : Int -> Int\nf x = x\nmain = 1" "duplicate definition of f"

        , testCase "can't be polymorphic" $
            failsWith [] "foreign f : a -> Int\nmain = 1" "foreign function f must be a function from Bool, Int, Word, Bytes and ()"

        , testCase "can't be effect-polymorphic, over data, or a plain value" $ do
            failsWith [] "foreign f : Int ->e Int\nmain = 1"  "foreign function f must be"
            failsWith [] "foreign f : Ordering -> Int\nmain = 1" "foreign function f must be"
            failsWith [] "foreign f : Int\nmain = 1"         "foreign function f must be"
        ]

    , testGroup "an interface's hash"

        [ testCase "doesn't change with a body that keeps its type" $
            sameHash "f x = x + 1" "f x = 2 * x - 3"

        , testCase "doesn't change with a private function" $
            sameHash "export (f)\nf x = x\ng = 1" "export (f)\nf x = x\ng = True"

        , testCase "doesn't change with how many type variables a private function uses" $ do
            let nested k = iterate (\e -> "i (" <> e <> ")") "n" !! k
                src k    = "export (f)\ng : Int -> Int\ng n = let i x = x in " <> nested k
                        <> "\nf x y = case g 1 of _ -> x"
            hs <- traverse (hashOf . src) [0 .. 30 :: Int]
            nub hs @?= take 1 hs

        , testCase "doesn't change with how a signature names its type variables" $
            sameHash "k : (a, b) -> a\nk x y = x" "k : (q, p) -> q\nk x y = x"

        , testCase "changes with an exported function's type" $
            differentHash "f x = x + 1" "f x = x == 1"

        , testCase "changes with an exported function's arity" $
            differentHash "f x y = x + y" "f x = \\y. x + y"

        , testCase "changes with what is exported" $
            differentHash "export (f)\nf = 1\ng = 1" "export (f, g)\nf = 1\ng = 1"

        , testCase "changes when a type becomes abstract" $
            differentHash "export (T(..))\nT = C" "export (T)\nT = C"
        ]

    , testGroup "classes"

        [ testCase "an exported function's scheme has its context" $
            ifaceOf [("A", sizeModule <> "f x = size x + 1")] "A" >>= \iface ->
                render <$> M.lookup "A.f" (ifaceFunctions iface) @?= Just "forall a0. A.Size a0 => a0 -> Int"

        , testCase "a method's scheme has its class's constraint" $
            ifaceOf [("A", sizeModule)] "A" >>= \iface ->
                render <$> M.lookup "A.size" (ifaceFunctions iface) @?= Just "forall a0. A.Size a0 => a0 -> Int"

        , testCase "C(..) exports a class's methods, C only the class" $ do
            withMethods <- ifaceOf [("A", "export (Size(..))\n" <> sizeModule)] "A"
            without     <- ifaceOf [("A", "export (Size)\n" <> sizeModule)] "A"
            (M.keys (ifaceFunctions withMethods), M.keys (ifaceFunctions without)) @?= (["A.size"], [])

        , testCase "a module's instances are in its own interface, and no other" $ do
            own   <- ifaceOf [("A", sizeModule), ("B", "import A\nf = 1")] "A"
            other <- ifaceOf [("A", sizeModule), ("B", "import A\nf = 1")] "B"
            (M.keys (ifaceInstances own), M.keys (ifaceInstances other)) @?= ([("A.Size", "A.List"), ("A.Size", "Int")], [])

        , testCase "but are found through an import of an import" $
            agrees [ ("A", sizeModule)
                   , ("B", "import A\nexport (xs, measure)\nxs = Cons 1 Nil\nmeasure : Size a => a -> Int\nmeasure x = size x") ]
                   "import B\nmain = measure xs"

        , testCase "if the class and the type are from different ones, too" $
            compiles [ ("A", sizeModule), ("T", "import A\nT = T\ninstance Size T\n    size t = 7")
                     , ("B", "import A\nexport (measure)\nmeasure : Size a => a -> Int\nmeasure x = size x")
                     , ("C", "import T\nexport (t)\nt = T") ]
                     "import B\nimport C\nmain = measure t"

        , testCase "or only a generic function's body uses it" $
            compiles [ ("A", sizeModule), ("P", "import A\nP a = P a\ninstance Size a => Size (P a)\n    size p = case p of\n        P x -> size x + 1")
                     , ("B", "import P\nimport A\nexport (wrapped)\nwrapped : Size a => a -> Int\nwrapped x = size (P (Cons x Nil))")
                     , ("C", "import B\nexport (twice)\ntwice : Int -> Int\ntwice n = wrapped n + wrapped n") ]
                     "import B\nimport C\nmain = twice 1 + wrapped 2"

        , testCase "one that can't be used isn't given to a module" $ do
            program <- loaded [("A", sizeModule), ("B", "import A\nexport (n)\nn = size 1")] "import B\nmain = n"
            checked <- either (assertFailure . C8.unpack) pure (checkProgram program)
            [ k | c <- checked, cmName c == ModuleName ["Main"], k@("A.Size", _) <- concatMap (M.keys . ifaceInstances) (cmImported c) ] @?= []

        , testCase "what a module's types keep is in its own interface, and no other" $ do
            let mods = [("A", "Wrap f e a = Wrap (f{e} a)\nPlain a = Plain a"), ("B", "import A\nf = 1")]
            own   <- ifaceOf mods "A"
            other <- ifaceOf mods "B"
            (M.keys (ifaceSlots own), M.keys (ifaceSlots other)) @?= (["A.Wrap"], [])

        , testCase "every instance method's arity is in the interface, point-free ones too" $
            ifaceOf [("A", "export (Size)\n" <> sizeModule)] "A" >>= \iface ->
                ifaceArities iface @?= M.fromList [("A.Size$A.List$A.size", 1), ("A.Size$Int$A.size", 0)]

        , testCase "a generic instance's methods, and what they reach, are in the generics" $
            ifaceOf [("A", "export (Size)\n" <> sizeModule)] "A" >>= \iface ->
                M.keys (ifaceGenerics iface) @?= ["A.Size$A.List$A.size"]

        , testCase "the hash changes with an instance" $
            differentHash "class C a\n    c : a -> Int\nT = T" "class C a\n    c : a -> Int\nT = T\ninstance C T\n    c t = 1"

        , testCase "agrees with checking the whole program at once" $
            agrees [("A", sizeModule)] "import A\ntotal xs = size (Cons xs Nil) + 1\nmain = total 3"

        , testCase "an orphan instance is rejected" $
            failsWith [("A", sizeModule), ("B", "T = T")]
                      "import A\nimport B\ninstance Size T\n    size t = 1\nmain = 1"
                      "orphan instance A.Size B.T"

        , testCase "an instance in its type's module, of an imported class, is accepted" $
            agrees [("A", sizeModule), ("B", "import A\nT = T\ninstance Size T\n    size t = 1")]
                   "import A\nimport B\nmain = size T"

        , testCase "polymorphic recursion through an imported instance is rejected" $
            failsWith [("A", sizeModule)]
                      (C8.unlines [ "import A"
                                  , "Nested a = N a"
                                  , "instance Size a => Size (Nested a)"
                                  , "    size n = case n of"
                                  , "        N x -> size (Cons (N (Cons x Nil)) Nil)"
                                  , "main = 1" ])
                      "polymorphic recursion is not supported"
        ]

    , testGroup "errors"

        [ testCase "a use that doesn't fit an imported type, in the module using it" $
            failsWith [("A", "f x = x + 1")] "import A\nmain = f True" "In <main>:"

        , testCase "a type error in an imported module names that module" $
            failsWith [("A", "f x = x + True")] "import A\nmain = f 1" "In A:"

        , testCase "an imported type applied to the wrong number of arguments" $
            failsWith [("A", "T a = C a")] "import A\nf : T -> Int\nf t = 1\nmain = 1"
                "type A.T takes 1 argument(s), but is given 0"

        , testCase "a constructor field missing its type's arguments" $
            failsWith [] "W = W Maybe\nmain = 1"
                "type Maybe takes 1 argument(s), but is given 0 in constructor W of data type W"

        , testCase "a constructor field given too many type arguments" $
            failsWith [] "W = W (Maybe Int Int)\nmain = 1"
                "type Maybe takes 1 argument(s), but is given 2"

        , testCase "a constructor field misusing an imported type, in the importing module" $
            failsWith [("A", "T a = C a")] "import A\nW = W T\nmain = 1"
                "In <main>: 2:1: type A.T takes 1 argument(s), but is given 0"

        , testCase "a function type applied to arguments in a constructor field" $
            failsWith [] "W = W ((Int -> Int) Int)\nmain = 1"
                "a function type is applied to arguments in constructor W"

        , testCase "a type variable used at two kinds in a constructor" $ do
            failsWith [] "Box f = MkBox (f Int) f\nmain = 1"
                "type variable f takes 1 argument(s), but is given 0 in constructor MkBox of data type Box"
            failsWith [] "Both a = MkBoth a (a Int)\nmain = 1"
                "type variable a takes 0 argument(s), but is given 1 in constructor MkBoth of data type Both"

        , testCase "a type variable used at two kinds in a signature" $
            failsWith [] "weird : (a Int, a) -> Int\nweird x y = 7\nmain = 1"
                "type variable a takes 1 argument(s), but is given 0 in the type signature for weird"

        , testCase "a type variable applied to itself" $
            failsWith [] "T f = MkT (f f)\nmain = 1"
                "type variable f would need an infinite kind in constructor MkT of data type T"

        , testCase "an argument of the wrong kind" $
            failsWith [] "Wrap f a = W (f a)\nbad : Wrap Int Int -> Int\nbad w = 0\nmain = 1"
                "type Wrap needs an argument of kind * -> *, but Int has kind *, in the type signature for bad"

        , testCase "a type constructor can be a type's argument" $ do
            agrees [] (C8.unlines
                [ "Wrap f a = W (f a)"
                , "get : Wrap Maybe Int -> Int"
                , "get w = case w of"
                , "    W m -> case m of"
                , "        Just n -> n"
                , "        Nothing -> 0"
                , "main = get (W (Just 4))" ])
            agrees [] (C8.unlines
                [ "Fix f = In (f (Fix f))"
                , "ListF a r = NilF | ConsF a r"
                , "len : Fix (ListF a) -> Int"
                , "len l = case l of"
                , "    In x -> case x of"
                , "        NilF -> 0"
                , "        ConsF _ rest -> 1 + len rest"
                , "main = len (In (ConsF 1 (In (ConsF 2 (In NilF)))))" ])

        , testCase "an imported type's kind is its own" $
            agrees [("A", "Wrap f a = W (f a)")]
                   "import A\nget : Wrap Maybe Int -> Int\nget w = 0\nmain = get (W (Just 4))"

        , testCase "an imported class's kind is its own" $
            failsWith [("A", "class Sized f\n    size : f a -> Int")] "import A\nf : Sized a => a -> Int\nf x = 1\nmain = 1"
                "type variable a has kind *, but class A.Sized is of types of kind * -> *"

        , testCase "an unconstrained parameter is of kind *" $
            agrees [] "Phantom a = P\nx : Phantom Int\nx = P\nmain = case x of\n  P -> 1"

        , testCase "well-kinded constructor fields are accepted" $
            agrees [("A", "T a = C a")]
                   "import A\nW a = W (T a) (T (T Int)) (a -> Int)\nmain = case W (C 1) (C (C 2)) (\\x. 3) of\n  W _ _ _ -> 1"

        , testCase "an abstract type can be named in a signature" $
            agrees [("A", "export (T, mk, get)\nT = C Int\nmk = C 1\nget t = case t of\n  C n -> n")]
                   "import A\nf : T -> Int\nf t = get t\nmain = f mk"
        ]
    ]

-- | Load a program: the modules given, from memory; anything else (Core)
-- from the library directory.
load :: [(ByteString, ByteString)] -> ByteString -> IO (Either ByteString [LoadedModule])
load mods src = do
    lib <- libraryDir
    let fetch name = maybe (fromDisk [lib] name) (pure . Right) (M.lookup name table)
    loadWith fetch src
    where
    table = M.fromList [ (ModuleName (C8.split '.' n), s) | (n, s) <- mods ]

loaded :: [(ByteString, ByteString)] -> ByteString -> IO [LoadedModule]
loaded mods src = load mods src >>= either (assertFailure . C8.unpack) pure

-- | Every function has the same type, up to renaming its type variables,
-- whether the program is checked a module at a time or all at once.
agrees :: [(ByteString, ByteString)] -> ByteString -> Assertion
agrees mods src = do
    program <- loaded mods src
    separate <- either (assertFailure . C8.unpack) pure (inferProgram program)
    whole    <- either (assertFailure . C8.unpack) pure (inferModule (foldMap lmModule program))
    types separate @?= types whole
    where
    types :: Module (Expr (Type ByteString) ByteString) ByteString -> [(ByteString, String)]
    types md = [ (n, render (canonical [] (typeOf e))) | Fun n e <- getFunDefns md ]

ifaceOf :: [(ByteString, ByteString)] -> ByteString -> IO Interface
ifaceOf mods name = do
    program <- loaded mods ("import " <> name <> "\nmain = 1")
    checked <- either (assertFailure . C8.unpack) pure (checkProgram program)
    case [ cmInterface c | c <- checked, cmName c == ModuleName (C8.split '.' name) ] of
        iface : _ -> pure iface
        []        -> assertFailure [i|no module #{name}|]

-- | All the way to a program, so with every instance it needs.
compiles :: [(ByteString, ByteString)] -> ByteString -> Assertion
compiles mods src = do
    program <- loaded mods src
    either (assertFailure . C8.unpack) (const (pure ())) (compileProgram mempty program)

hashOf :: ByteString -> IO String
hashOf a = show . ifaceHash <$> ifaceOf [("A", a)] "A"

sameHash, differentHash :: ByteString -> ByteString -> Assertion
sameHash a b = do
    ha <- hashOf a
    hb <- hashOf b
    ha @?= hb
differentHash a b = do
    ha <- hashOf a
    hb <- hashOf b
    if ha /= hb then pure () else assertFailure "expected the hashes to differ"

failsWith :: [(ByteString, ByteString)] -> ByteString -> ByteString -> Assertion
failsWith mods src needle = do
    program <- loaded mods src
    case checkProgram program of
        Left err | needle `BS.isInfixOf` err -> pure ()
                 | otherwise -> assertFailure [i|error #{show err} doesn't mention #{show needle}|]
        Right _ -> assertFailure "expected an error"

render :: Polytype ByteString -> String
render (Forall vs ps t) = quantified <> context <> renderType t
    where
    quantified | null vs   = ""
               | otherwise = "forall " <> unwords (map C8.unpack vs) <> ". "
    context = case ps of
        []  -> ""
        [p] -> renderPred p <> " => "
        _   -> "(" <> intercalate ", " (map renderPred ps) <> ") => "

-- | A class with a point-free instance for Int, and a generic one for List.
sizeModule :: ByteString
sizeModule = C8.unlines
    [ "List a = Nil | Cons a (List a)"
    , "class Size a"
    , "    size : a -> Int"
    , "sizeInt n = n"
    , "instance Size Int"
    , "    size = sizeInt"
    , "instance Size a => Size (List a)"
    , "    size xs = case xs of"
    , "        Nil -> 0"
    , "        Cons y ys -> size y + size ys"
    ]

module TypeSystem.CheckProgramTest ( tests ) where

import Core.Expression         (Expr)
import Core.Module             (Fun (..), Module (..), ModuleName (..))
import Loader                  (LoadedModule (..), fromDisk, libraryDir, loadWith)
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
import           Data.List               (intercalate, nub, sort)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "CheckProgram"

    [ testGroup "agrees with checking the whole program at once"

        [ testCase "an unsigned generic function used from another module" $
            agrees [("A", "twice : (a -> a, a) -> a\ntwice f x = f (f x)\npair x y = Pair x y\ndata Pair a b = Pair a b")]
                   "import A\nmain = case pair (twice (\\n. n + 1) 1) True of\n  Pair n b -> n"

        , testCase "signed functions, data types and a chain of imports" $
            agrees [ ("Data.List", "data List a = Nil | Cons a (List a)\nmap : (a -> b, List a) -> List b\nmap f xs = case xs of\n  Nil -> Nil\n  Cons y ys -> Cons (f y) (map f ys)")
                   , ("Data.Option", "import Data.List\ndata Option a = None | Some a\ncatOptions : List (Option a) -> List a\ncatOptions xs = case xs of\n  Nil -> Nil\n  Cons m ms -> case m of\n    None -> catOptions ms\n    Some x -> Cons x (catOptions ms)") ]
                   "import Data.List\nimport Data.Option\nxs = catOptions (map Some (Cons 1 Nil))"
        ]

    , testGroup "interfaces"

        [ testCase "hold only what the module exports" $
            ifaceOf [("A", "export (f, Box, T(..))\nf x = g x\ng x = x\ndata Box = MkBox Int\ndata T a = C a | D")] "A" >>= \iface -> do
                M.keys (ifaceFunctions iface)    @?= ["A.f"]
                ifaceTypes iface                 @?= M.fromList [("A.Box", Star), ("A.T", KArr Star Star)]
                M.keys (ifaceConstructors iface) @?= ["A.C", "A.D"]

        , testCase "type schemes are renamed by order of appearance" $
            ifaceOf [("A", "k x y = x\nflip : ((b, a) -> c, a, b) -> c\nflip f x y = f y x")] "A" >>= \iface -> do
                fmap render (ifaceFunctions iface) @?= M.fromList
                    [ ("A.k",    "forall a0 b0. (a0, b0) -> a0")
                    , ("A.flip", "forall a0 b0 c0. ((a0, b0) -> c0, b0, a0) -> c0") ]

        , testCase "constructors have their type schemes, which are also of whether they're linear" $
            ifaceOf [("A", "data T a = C a Int | D")] "A" >>= \iface ->
                fmap render (ifaceConstructors iface) @?= M.fromList
                    [ ("A.C", "forall a0 b0. (a0, Int) -> A.T a0"), ("A.D", "forall a0 b0. A.T a0") ]

        , testCase "arities count a definition's parameters, not its type's" $
            ifaceOf [("A", "f x y = x + y\ng = f\nh = 1")] "A" >>= \iface ->
                written (ifaceArities iface) @?= M.fromList ([("A.f", 2), ("A.g", 0), ("A.h", 0)] <> coreArities)

        , testCase "hold what the module re-exports" $
            ifaceOf [("A", "id x = x\nf n = n + 1\ndata T a = C a"), ("B", "import A\nexport (id, T(..))")] "B" >>= \iface -> do
                fmap render (ifaceFunctions iface)    @?= M.fromList [("A.id", "forall a0. a0 -> a0")]
                fmap render (ifaceConstructors iface) @?= M.fromList [("A.C", "forall a0 b0. a0 -> A.T a0")]
                ifaceTypes iface                      @?= M.fromList [("A.T", KArr Star Star)]
                written (ifaceArities iface)                    @?= M.fromList (("A.id", 1) : coreArities)
                M.keys (written (ifaceGenerics iface))          @?= "A.id" : coreGenerics

        , testCase "a re-exported type is the same type" $
            agrees [("A", "data T = C Int"), ("B", "import A\nexport (T(..))"), ("D", "import A\nget t = case t of\n  C n -> n")]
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
            differentHash "export (T(..))\ndata T = C" "export (T)\ndata T = C"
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

        , testCase "instances are visible through an import of an import" $
            ifaceOf [("A", sizeModule), ("B", "import A\nf = 1")] "B" >>= \iface ->
                filter ((/= "Copy") . fst) (M.keys (ifaceInstances iface)) @?= [("A.Size", "A.List"), ("A.Size", "Int")] <> coreInstances

        , testCase "every visible instance method's arity is in the interface, point-free ones too" $
            ifaceOf [("A", sizeModule), ("B", "import A\nexport (f)\nf = 1")] "B" >>= \iface ->
                written (ifaceArities iface) @?= M.fromList ([ ("A.Size$A.List$A.size", 1), ("A.Size$Int$A.size", 0), ("B.f", 0) ] <> coreArities)

        , testCase "a generic instance's methods, and what they reach, are in the generics" $
            ifaceOf [("A", sizeModule), ("B", "import A\nexport (f)\nf = 1")] "B" >>= \iface ->
                M.keys (written (ifaceGenerics iface)) @?= "A.Size$A.List$A.size" : coreGenerics

        , testCase "the hash changes with an instance" $
            differentHash "class C a\n    c : a -> Int\ndata T = T" "class C a\n    c : a -> Int\ndata T = T\ninstance C T\n    c t = 1"

        , testCase "agrees with checking the whole program at once" $
            agrees [("A", sizeModule)] "import A\ntotal xs = size (Cons xs Nil) + 1\nmain = total 3"

        , testCase "an orphan instance is rejected" $
            failsWith [("A", sizeModule), ("B", "data T = T")]
                      "import A\nimport B\ninstance Size T\n    size t = 1\nmain = 1"
                      "orphan instance Size T"

        , testCase "an instance in its type's module, of an imported class, is accepted" $
            agrees [("A", sizeModule), ("B", "import A\ndata T = T\ninstance Size T\n    size t = 1")]
                   "import A\nimport B\nmain = size T"

        , testCase "polymorphic recursion through an imported instance is rejected" $
            failsWith [("A", sizeModule)]
                      (C8.unlines [ "import A"
                                  , "data Nested a = N a"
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
            failsWith [("A", "data T a = C a")] "import A\nf : T -> Int\nf t = 1\nmain = 1"
                "type T takes 1 argument(s), but is given 0"

        , testCase "a constructor field missing its type's arguments" $
            failsWith [] "data W = W Maybe\nmain = 1"
                "type Maybe takes 1 argument(s), but is given 0 in constructor W of data type W"

        , testCase "a constructor field given too many type arguments" $
            failsWith [] "data W = W (Maybe Int Int)\nmain = 1"
                "type Maybe takes 1 argument(s), but is given 2"

        , testCase "a constructor field misusing an imported type, in the importing module" $
            failsWith [("A", "data T a = C a")] "import A\ndata W = W T\nmain = 1"
                "In <main>: 2:1: type T takes 1 argument(s), but is given 0"

        , testCase "a function type applied to arguments in a constructor field" $
            failsWith [] "data W = W ((Int -> Int) Int)\nmain = 1"
                "a function type is applied to arguments in constructor W"

        , testCase "a type variable used at two kinds in a constructor" $ do
            failsWith [] "data Box f = MkBox (f Int) f\nmain = 1"
                "type variable f takes 1 argument(s), but is given 0 in constructor MkBox of data type Box"
            failsWith [] "data Both a = MkBoth a (a Int)\nmain = 1"
                "type variable a takes 0 argument(s), but is given 1 in constructor MkBoth of data type Both"

        , testCase "a type variable used at two kinds in a signature" $
            failsWith [] "weird : (a Int, a) -> Int\nweird x y = 7\nmain = 1"
                "type variable a takes 1 argument(s), but is given 0 in the type signature for weird"

        , testCase "a type variable applied to itself" $
            failsWith [] "data T f = MkT (f f)\nmain = 1"
                "type variable f would need an infinite kind in constructor MkT of data type T"

        , testCase "an argument of the wrong kind" $
            failsWith [] "data Wrap f a = W (f a)\nbad : Wrap Int Int -> Int\nbad w = 0\nmain = 1"
                "type Wrap needs an argument of kind * -> *, but Int has kind *, in the type signature for bad"

        , testCase "a type constructor can be a type's argument" $ do
            agrees [] (C8.unlines
                [ "data Wrap f a = W (f a)"
                , "get : Wrap Maybe Int -> Int"
                , "get w = case w of"
                , "    W m -> case m of"
                , "        Just n -> n"
                , "        Nothing -> 0"
                , "main = get (W (Just 4))" ])
            agrees [] (C8.unlines
                [ "data Fix f = In (f (Fix f))"
                , "data ListF a r = NilF | ConsF a r"
                , "len : Fix (ListF a) -> Int"
                , "len l = case l of"
                , "    In x -> case x of"
                , "        NilF -> 0"
                , "        ConsF _ rest -> 1 + len rest"
                , "main = len (In (ConsF 1 (In (ConsF 2 (In NilF)))))" ])

        , testCase "an imported type's kind is its own" $
            agrees [("A", "data Wrap f a = W (f a)")]
                   "import A\nget : Wrap Maybe Int -> Int\nget w = 0\nmain = get (W (Just 4))"

        , testCase "an imported class's kind is its own" $
            failsWith [("A", "class Sized f\n    size : f a -> Int")] "import A\nf : Sized a => a -> Int\nf x = 1\nmain = 1"
                "type variable a has kind *, but class Sized is of types of kind * -> *"

        , testCase "names are as the module would write them" $ do
            let wrong name imports = failsWith [ ("Some.A", "data T a = C a\nmk : Int -> T Int\nmk n = C n"), ("B", "data T a = D a")
                                               , ("Mid", "import Some.A\nmade = mk 1") ]
                                               (imports <> "\nmain = made + 1") (name <> " Int")
            wrong " T"        "import Mid\nimport Some.A"
            wrong " T"        "import Mid\nimport Some.A (T) qualified as S"
            wrong " S.T"      "import Mid\nimport Some.A qualified as S"
            wrong " S.T"      "import Mid\nimport Some.A qualified as S (T)"
            wrong " S.T"      "import Mid\nimport Some.A (T) qualified as S\ndata T = Own"
            wrong " S.T"      "import Mid\nimport Some.A (T) qualified as S\nimport B (T)"
            wrong " Some.A.T" "import Mid\nimport Some.A (T)\nimport B (T)"
            wrong " Some.A.T" "import Mid\nimport Some.A (mk)"
            wrong " Some.A.T" "import Mid\ndata T = Own"

        , testCase "and so are the prelude's, which are only in full if they'd seem to be others" $ do
            failsWith [] "main = Just 1 + 1" " Maybe Int"
            failsWith [("A", "class C a\n    c : a -> Int")] "import A qualified as B\nf x = B.c x\ng = f True\nmain = 1" "B.C Bool"
            failsWith [] "data Maybe = Own\nmain = Just 1 + 1" " Core.Maybe Int"

        , testCase "an unconstrained parameter is of kind *" $
            agrees [] "data Phantom a = P\nx : Phantom Int\nx = P\nmain = case x of\n  P -> 1"

        , testCase "well-kinded constructor fields are accepted" $
            agrees [("A", "data T a = C a")]
                   "import A\ndata W a = W (T a) (T (T Int)) (a -> Int)\nmain = case W (C 1) (C (C 2)) (\\x. 3) of\n  W _ _ _ -> 1"

        , testCase "an abstract type can be named in a signature" $
            agrees [("A", "export (T, mk, get)\ndata T = C Int\nmk = C 1\nget t = case t of\n  C n -> n")]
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
    types md = sort [ (n, render (canonical [] (typeOf e))) | Fun n e <- getFunDefns md ]

ifaceOf :: [(ByteString, ByteString)] -> ByteString -> IO Interface
ifaceOf mods name = do
    program <- loaded mods ("import " <> name <> "\nmain = 1")
    checked <- either (assertFailure . C8.unpack) pure (checkProgram program)
    case [ cmInterface c | c <- checked, cmName c == ModuleName (C8.split '.' name) ] of
        iface : _ -> pure iface
        []        -> assertFailure [i|no module #{name}|]

written :: M.Map ByteString a -> M.Map ByteString a
written = M.filterWithKey (\f _ -> not ("Copy$" `BS.isPrefixOf` f))

-- | Every module sees the prelude's instances. The compiler writes those of Copy, for every
-- type, so they're left out here: see LinearTest and RulesTest.
coreInstances :: [(ByteString, ByteString)]
coreInstances = [ ("Eq", "(,)"), ("Eq", "Bool"), ("Eq", "Bytes"), ("Eq", "Down"), ("Eq", "Int"), ("Eq", "Ordering"), ("Eq", "Word"), ("Eq", "linear (,)"), ("Eq", "linear Bytes")
                , ("Foldable", "Maybe"), ("Foldable", "linear Maybe"), ("Functor", "Maybe"), ("Functor", "linear Maybe")
                , ("Monoid", "Bytes")
                , ("Ord", "(,)"), ("Ord", "Bytes"), ("Ord", "Down"), ("Ord", "Int"), ("Ord", "Word"), ("Ord", "linear (,)"), ("Ord", "linear Bytes")
                , ("Semigroup", "Bytes")
                , ("Traverse", "Maybe"), ("Traverse", "linear Maybe") ]

-- | The methods of the generic ones.
coreGenerics :: [ByteString]
coreGenerics = [ "Core.Pair.atMost", "Core.Pair.equal", "Eq$(,)$Core.Eq.=="
               , "Eq$Down$Core.Eq.==", "Eq$linear (,)$Core.Eq.==", "Foldable$Maybe$Core.Foldable.fold", "Foldable$linear Maybe$Core.Foldable.fold"
               , "Functor$Maybe$Core.Functor.map", "Functor$linear Maybe$Core.Functor.map", "Ord$(,)$Core.Ord.<="
               , "Ord$Down$Core.Ord.<=", "Ord$linear (,)$Core.Ord.<=", "Traverse$Maybe$Core.Traverse.traverse"
               , "Traverse$linear Maybe$Core.Traverse.traverse" ]

coreArities :: [(ByteString, Int)]
coreArities = [ ("Core.Bool.not", 1), ("Core.Pair.atMost", 2), ("Core.Pair.equal", 2) ] <> [ (c <> "$" <> t <> "$Core." <> c <> "." <> m, arity c) | (c, t) <- coreInstances, m <- methods c ]
    where
    methods = \case
        "Eq"       -> ["=="]
        "Foldable" -> ["fold"]
        "Functor"  -> ["map"]
        "Monoid"   -> ["empty"]
        "Ord"      -> ["<="]
        "Traverse" -> ["traverse"]
        _          -> ["<>"]

    arity :: ByteString -> Int
    arity = \case
        "Foldable" -> 3
        "Monoid"   -> 0
        _          -> 2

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
    [ "data List a = Nil | Cons a (List a)"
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

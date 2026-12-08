module TypeSystem.CheckProgramTest ( tests ) where

import Core.Expression         (Expr)
import Core.Module             (Fun (..), Module (..), ModuleName (..))
import Loader                  (LoadedModule (..), fromDisk, libraryDir, loadWith)
import TypeSystem.CheckProgram (CheckedModule (..), checkProgram, inferProgram)
import TypeSystem.Class        (TypeOf (..))
import TypeSystem.Common       (numToVar)
import TypeSystem.InferModule  (inferModule)
import TypeSystem.Interface    (Interface (..))
import TypeSystem.Types        (Polytype (..), Type (..), renderType)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.List             (nub)
import qualified Data.Map.Strict as M

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "CheckProgram"

    [ testGroup "agrees with checking the whole program at once"

        [ testCase "an unsigned generic function used from another module" $
            agrees [("A", "twice : (a -> a) -> a -> a\ntwice f x = f (f x)\npair x y = Pair x y\nPair a b = Pair a b")]
                   "import A\nmain = case pair (twice (\\n. n + 1) 1) True of\n  Pair n b -> n"

        , testCase "signed functions, data types and a chain of imports" $
            agrees [ ("Data.List", "List a = Nil | Cons a (List a)\nmap : (a -> b) -> List a -> List b\nmap f xs = case xs of\n  Nil -> Nil\n  Cons y ys -> Cons (f y) (map f ys)")
                   , ("Data.Maybe", "import Data.List\nMaybe a = Nothing | Just a\ncatMaybes : List (Maybe a) -> List a\ncatMaybes xs = case xs of\n  Nil -> Nil\n  Cons m ms -> case m of\n    Nothing -> catMaybes ms\n    Just x -> Cons x (catMaybes ms)") ]
                   "import Data.List\nimport Data.Maybe\nmain = catMaybes (map Just (Cons 1 Nil))"
        ]

    , testGroup "interfaces"

        [ testCase "hold only what the module exports" $
            ifaceOf [("A", "export f Box T(..)\nf x = g x\ng x = x\nBox = Box Int\nT a = C a | D")] "A" >>= \i -> do
                M.keys (ifaceFunctions i)    @?= ["A.f"]
                ifaceTypes i                 @?= M.fromList [("A.Box", 0), ("A.T", 1)]
                M.keys (ifaceConstructors i) @?= ["A.C", "A.D"]

        , testCase "type schemes are renamed by order of appearance" $
            ifaceOf [("A", "k x y = x\nflip : (b -> a -> c) -> a -> b -> c\nflip f x y = f y x")] "A" >>= \i -> do
                fmap render (ifaceFunctions i) @?= M.fromList
                    [ ("A.k",    "forall a0 b0. (a0, b0) -> a0")
                    , ("A.flip", "forall a0 b0 c0. ((a0, b0) -> c0, b0, a0) -> c0") ]

        , testCase "constructors have their type schemes" $
            ifaceOf [("A", "T a = C a Int | D")] "A" >>= \i ->
                fmap render (ifaceConstructors i) @?= M.fromList
                    [ ("A.C", "forall a0. (a0, Int) -> A.T a0"), ("A.D", "forall a0. A.T a0") ]

        , testCase "arities count a definition's parameters, not its type's" $
            ifaceOf [("A", "f x y = x + y\ng = f\nh = 1")] "A" >>= \i ->
                ifaceArities i @?= M.fromList [("A.f", 2), ("A.g", 0), ("A.h", 0)]
        ]

    , testGroup "an interface's hash"

        [ testCase "doesn't change with a body that keeps its type" $
            sameHash "f x = x + 1" "f x = 2 * x - 3"

        , testCase "doesn't change with a private function" $
            sameHash "export f\nf x = x\ng = 1" "export f\nf x = x\ng = True"

        , testCase "doesn't change with how a signature names its type variables" $
            sameHash "k : a -> b -> a\nk x y = x" "k : q -> p -> q\nk x y = x"

        , testCase "changes with an exported function's type" $
            differentHash "f x = x + 1" "f x = x == 1"

        , testCase "changes with an exported function's arity" $
            differentHash "f x y = x + y" "f x = \\y. x + y"

        , testCase "changes with what is exported" $
            differentHash "export f\nf = 1\ng = 1" "export f g\nf = 1\ng = 1"

        , testCase "changes when a type becomes abstract" $
            differentHash "export T(..)\nT = C" "export T\nT = C"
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
            failsWith [] "Maybe a = Nothing | Just a\nW = W Maybe\nmain = 1"
                "type Main.Maybe takes 1 argument(s), but is given 0 in constructor Main.W of data type Main.W"

        , testCase "a constructor field given too many type arguments" $
            failsWith [] "Maybe a = Nothing | Just a\nW = W (Maybe Int Int)\nmain = 1"
                "type Main.Maybe takes 1 argument(s), but is given 2"

        , testCase "a constructor field misusing an imported type, in the importing module" $
            failsWith [("A", "T a = C a")] "import A\nW = W T\nmain = 1"
                "In <main>: type A.T takes 1 argument(s), but is given 0"

        , testCase "a function type applied to arguments in a constructor field" $
            failsWith [] "W = W ((Int -> Int) Int)\nmain = 1"
                "a function type is applied to arguments in constructor Main.W"

        , testCase "well-kinded constructor fields are accepted" $
            agrees [("A", "T a = C a")]
                   "import A\nW a = W (T a) (T (T Int)) (a -> Int)\nmain = case W (C 1) (C (C 2)) (\\x. 3) of\n  W _ _ _ -> 1"

        , testCase "an abstract type can be named in a signature" $
            agrees [("A", "export T mk get\nT = C Int\nmk = C 1\nget t = case t of\n  C n -> n")]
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
    types md = [ (n, render (canonical (typeOf e))) | Fun n e <- getFunDefns md ]

ifaceOf :: [(ByteString, ByteString)] -> ByteString -> IO Interface
ifaceOf mods name = do
    program <- loaded mods ("import " <> name <> "\nmain = 1")
    checked <- either (assertFailure . C8.unpack) pure (checkProgram program)
    case [ cmInterface c | c <- checked, cmName c == ModuleName (C8.split '.' name) ] of
        i : _ -> pure i
        []    -> assertFailure ("no module " <> C8.unpack name)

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
                 | otherwise -> assertFailure $ "error " <> show err <> " doesn't mention " <> show needle
        Right _ -> assertFailure "expected an error"

canonical :: Type ByteString -> Polytype ByteString
canonical t = Forall (map (sub M.!) vs) (go t)
    where
    vs  = nub (vars t)
    sub = M.fromList (zip vs (map numToVar [0 ..]))
    vars = \case
        TyVar v    -> [v]
        TyCon _    -> []
        TyArr ps r -> concatMap vars ps <> vars r
        TyApp f x  -> vars f <> vars x
    go = \case
        TyVar v    -> TyVar (sub M.! v)
        TyCon c    -> TyCon c
        TyArr ps r -> TyArr (map go ps) (go r)
        TyApp f x  -> TyApp (go f) (go x)

render :: Polytype ByteString -> String
render (Forall [] t) = renderType t
render (Forall vs t) = "forall " <> unwords (map C8.unpack vs) <> ". " <> renderType t

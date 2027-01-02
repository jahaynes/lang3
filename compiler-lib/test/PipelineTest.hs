module PipelineTest ( tests ) where

import Core.Expression  (Op (..), Term (..))
import Core.Module      (ModuleName (..), fromPrelude, startPoint)
import Loader           (fromDisk, libraryDir, loadWith)
import Pipeline         (compileProgram)
import Transform.Anf    (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types (MType (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List               (isPrefixOf)
import qualified Data.Set as S
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Pipeline"

    [ testCase "the program starts by calling main and terminating with its value" $
        startOf "main = 42" >>= (@?=
            NFun startPoint int S.empty []
                (NLet int "code" (CExpr (CApp int (ATerm (Var int "Main.main")) []))
                    (NTerminate (ATerm (Var int "code")))))

    , testCase "a program whose main gives () terminates with 0" $ do
        let unit = MTyCon "()"
            callMain t = NLet unit "code" (CExpr (CApp unit (ATerm (Var t "Main.main")) [ACon unit "()"]))
        startOf "main () = ()" >>= (@?= NFun startPoint int S.empty [] (callMain (MTyArr [unit] unit) (NTerminate (ATerm (LitInt 0)))))
        startOf "main = ()" >>= (@?=
            NFun startPoint int S.empty []
                (NLet unit "code" (CExpr (CApp unit (ATerm (Var unit "Main.main")) []))
                    (NTerminate (ATerm (LitInt 0)))))

    , testCase "< at Int is one call and one primitive" $
        compiledFun "main = if 1 < 2 then 1 else 0" "Core.Ord.<$Int" >>= (@?=
            NFun "Core.Ord.<$Int" (MTyArr [int, int] bool) S.empty ["x", "y"]
                (NLet bool "anf_0" (CExpr (CApp bool (ATerm (Var (MTyArr [int, int] bool) "Ord$Int$Core.Ord.<="))
                                               [ATerm (Var int "y"), ATerm (Var int "x")]))
                    (CExpr (CBinOp bool Equals (ATerm (Var bool "anf_0")) (ACon bool "False")))))

    , testCase "== at Int is one primitive" $
        compiledFun "main = if 1 == 2 then 1 else 0" "Eq$Int$Core.Eq.==" >>= (@?=
            NFun "Eq$Int$Core.Eq.==" (MTyArr [int, int] bool) S.empty ["x", "y"]
                (CExpr (CBinOp bool Equals (ATerm (Var int "x")) (ATerm (Var int "y")))))

    , testCase "only the prelude's functions are from the prelude" $
        compiled (C8.unlines
            [ "data Box = Box Int"
            , "instance Eq Box"
            , "    (==) a b = True"
            , "class Size a"
            , "    size : a -> Int"
            , "instance Size Int"
            , "    size n = n"
            , "f x = \\y. x + y"
            , "main = if Box 1 /= Box 2 && 1 < 2 then size ((f 1) 2) else 0"
            ]) >>= \case
            Left err -> assertFailure (C8.unpack err)
            Right (NModule fs) ->
                S.fromList [ n | NFun n _ _ _ _ <- fs, not (fromPrelude n) ] @?=
                    S.fromList [ "Copy$Main.Box$Core.Copy.copy", "Copy$linear Main.Box$Core.Copy.copy", "Eq$Main.Box$Core.Eq.==", "Main.Size$Int$Main.size"
                               , "Main.f", "Main.f$0", "Main.main", startPoint ]

    , testGroup "main must be an Int or (), or a function from () to one"

        [ testCase "a Bool" $
            rejectsWith "main = True" "In <main>: 1:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type Bool"

        , testCase "a signed Bool" $
            rejectsWith "main : Bool\nmain = True" "In <main>: 2:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type Bool"

        , testCase "a function" $
            rejectsWith "main = \\x. x" "In <main>: 1:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type a0 -> a0"

        , testCase "a type variable" $
            rejectsWith "f x = f x\nmain = f 1" "In <main>: 2:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type a0"

        , testCase "a class method" $
            rejectsWith "main = (==)"
                "In <main>: 1:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type Eq a0 => (a0, a0) -> Bool"

        , testCase "a function of something else" $
            rejectsWith "main : Int ->{IO} Int\nmain n = n" "In <main>: 2:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type Int ->{IO} Int"

        , testCase "a function of any type" $
            rejectsWith "main x = 1" "In <main>: 1:1: main must have type Int, (), () ->{IO} Int or () ->{IO} (), but has type a0 -> Int"
        ]

    , testGroup "a hole is reported with what it needs"

        [ testCase "and the local variables" $
            rejectsWith (list <> "map : (a -> b, List a) -> List b\nmap f xs = case xs of\n    Nil -> Nil\n    Cons y ys -> Cons (f y) _\nmain = 1")
                "In <main>: 5:29: map has a hole _ : List b\n    f : a -> b\n    xs : List a\n    y : a\n    ys : List a"

        , testCase "without a signature" $
            rejectsWith "f x = x + _\nmain = 1" "In <main>: 1:11: f has a hole _ : Int\n    x : Int"

        , testCase "when nothing says" $
            rejectsWith "f x = _\nmain = 1" "In <main>: 1:7: f has a hole _ : a0\n    x : b0"

        , testCase "with its class's constraint" $
            rejectsWith "f x = x < _\nmain = 1" "In <main>: 1:11: f has a hole _ : Ord a0 => a0\n    x : a0"

        , testCase "each of them" $
            rejectsWith "f : Bool -> Int\nf b = if _ then _ else 0\nmain = 1"
                "In <main>: 2:10: f has a hole _ : Bool\n    b : Bool\n2:17: f has a hole _ : Int\n    b : Bool"

        , testCase "when it's called" $
            rejectsWith "f : Int -> Bytes\nf x = _ x True\nmain = 1" "In <main>: 2:7: f has a hole _ : (Int, Bool) -> Bytes\n    x : Int"

        , testCase "with the effects it's allowed" $ do
            let each = list <> "each : (a ->e (), List a) ->e ()\neach f xs = ()\n"
            rejectsWith (each <> "main () =\n    each _ (Cons \"a\" Nil)\n    0") "In <main>: 5:10: main has a hole _ : Bytes ->{IO} ()"
            rejectsWith (each <> "f : Int -> ()\nf n = each _ (Cons n Nil)\nmain = 1") "In <main>: 5:12: f has a hole _ : Int -> ()\n    n : Int"

        , testCase "as main's result" $ do
            rejectsWith "main = _" "In <main>: 1:8: main has a hole _ : Int"
            rejectsWith "main () =\n    putLine \"a\"\n    _" "In <main>: 3:5: main has a hole _ : Int"

        , testCase "in an instance" $
            rejectsWith "data Box = Box Int\ninstance Eq Box\n    (==) a b = _\nmain = 1"
                "In <main>: 3:16: instance Eq Box has a hole _ : Bool\n    a : Box\n    b : Box"

        , testCase "with a let's variables, and not a () or _ parameter" $ do
            rejectsWith "f () = let y = 1 in _ + y\nmain = 1" "In <main>: 1:21: f has a hole _ : Int\n    y : Int"
            rejectsWith "f _ = let y = 1 in _ + y\nmain = 1" "In <main>: 1:20: f has a hole _ : Int\n    y : Int"
        ]

    , testGroup "a missing instance"

        [ testCase "names the definition and the operator" $
            rejectsWith "data List a = Nil | Cons a (List a)\nf : List Int -> Bool\nf xs = xs == xs\nmain = 1"
                "In <main>: 3:11: f needs Eq (List Int) for its use of ==, but there is no such instance"

        , testCase "names a function's use" $
            rejectsWith "data List a = Nil | Cons a (List a)\nhas x xs = case xs of\n  Nil -> False\n  Cons y ys -> x == y\nf = has (\\z. z) Nil\nmain = 1"
                "In <main>: 5:5: f needs Eq (a0 -> a0) for its use of has, but there is no such instance"

        , testCase "names the instance it got stuck at" $
            rejectsWith "data List a = Nil | Cons a (List a)\ninstance Eq a => Eq (List a)\n    (==) xs ys = True\nf = Cons (\\z. z + 1) Nil == Nil\nmain = 1"
                "In <main>: 4:26: f needs Eq (List (Int -> Int)) for its use of ==, which needs Eq (Int -> Int), but there is no such instance"

        , testCase "in an instance's method, names the instance" $
            rejectsWith "data Pair a b = Pair a b\ninstance Eq (Pair a b)\n    (==) p q = case p of\n        Pair x y -> case q of\n            Pair u v -> x == u\nmain = 1"
                "In <main>: 3:5: instance Eq (Pair a b) needs Eq a, which its context doesn't provide"

        , testCase "names other modules' types as its imports do" $ do
            rejectsWithModules [("A", "export (T(..))\ndata T = T")] "import A\nf = T == T\nmain = 1"
                "In <main>: 2:7: f needs Eq T for its use of ==, but there is no such instance"
            rejectsWithModules [("A", "export (T(..))\ndata T = T")] "import A qualified as B\nf = B.T == B.T\nmain = 1"
                "In <main>: 2:9: f needs Eq B.T for its use of ==, but there is no such instance"
        ]
    ]

list :: ByteString
list = "data List a = Nil | Cons a (List a)\n"

int, bool :: MType ByteString
int  = MTyCon "Int"
bool = MTyCon "Bool"

compiled :: ByteString -> IO (Either ByteString (NModule (MType ByteString) ByteString))
compiled = compiledWith []

compiledWith :: [(ByteString, ByteString)] -> ByteString -> IO (Either ByteString (NModule (MType ByteString) ByteString))
compiledWith mods src = fmap (>>= compileProgram mempty) (loadWith fetch src)
    where
    fetch (ModuleName parts) = case lookup (C8.intercalate "." parts) mods of
        Just m  -> pure (Right m)
        Nothing -> libraryDir >>= \lib -> fromDisk [lib] (ModuleName parts)

startOf :: ByteString -> IO (NFun (MType ByteString) ByteString)
startOf src = compiledFun src startPoint

compiledFun :: ByteString -> ByteString -> IO (NFun (MType ByteString) ByteString)
compiledFun src name = compiled src >>= \case
    Left err -> assertFailure (C8.unpack err)
    Right (NModule fs) ->
        case [ f | f@(NFun n _ _ _ _) <- fs, n == name ] of
            [f] -> pure f
            fs' -> assertFailure [i|expected one #{name}, got #{length fs'}|]

rejectsWith :: ByteString -> String -> Assertion
rejectsWith = rejectsWithModules []

-- | The program is rejected, with an error that starts with this message.
rejectsWithModules :: [(ByteString, ByteString)] -> ByteString -> String -> Assertion
rejectsWithModules mods src msg = compiledWith mods src >>= \case
    Left err | msg `isPrefixOf` C8.unpack err -> pure ()
             | otherwise -> assertFailure $ "wrong error: " <> C8.unpack err
    Right _  -> assertFailure "expected an error"

module Transform.MonomorphiseProgramTest ( tests ) where

import Core.Expression                (Expr)
import Core.Module                    (Fun (..), Module (..), ModuleName (..), mainModuleName)
import Loader                         (LoadedModule, fromDisk, libraryDir, loadWith)
import Transform.Monomorphise.Program (linkSpecialisations, monomorphiseProgram)
import TypeSystem.CheckProgram        (CheckedModule (..), checkProgram)
import TypeSystem.Interface           (Interface (..))
import TypeSystem.Types               (MType)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List               (sort)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Monomorphise, a module at a time"

    [ testCase "a generic function isn't emitted in its own module" $
        emits [("A", "id x = x\none = 1")] "import A\nmain = one"
            ["A.one", "Main.main"]

    , testCase "it's emitted, specialised, in the module that uses it" $
        emitsIn [("A", "id x = x")] "import A\nmain = id 1" "Main"
            ["Main.main", "A.id$Int"]

    , testCase "two modules' copies of a specialisation are linked into one" $
        emits [("A", "id x = x"), ("B", "import A\nb = id 2")] "import A\nimport B\nmain = id 1 + b"
            ["A.id$Int", "B.b", "Main.main"]

    , testCase "a generic's private and indirectly imported generics come with it" $
        emits [ ("B", "inner x = x")
              , ("A", "import B\nexport (wrap)\nwrap x = helper x\nhelper x = inner x") ]
              "import A\nmain = wrap 1"
              ["A.helper$Int", "A.wrap$Int", "B.inner$Int", "Main.main"]

    , testCase "a private monomorphic function a generic uses is emitted at home" $
        emits [("A", "export (wrap)\nwrap x = case two of\n  n -> x\ntwo = 2")] "import A\nb = wrap True"
            ["A.two", "A.wrap$Bool", "Main.b"]

    , testCase "a monomorphic type with type variables left in its body is emitted at home" $
        emits [("A", "f = let g = \\x. x in 1")] "import A\nmain = f"
            ["A.f", "Main.main"]

    , testGroup "interfaces carry generic bodies"

        [ testCase "the exported generics, and the generics they reach" $
            genericsOf [ ("B", "inner x = x\nunused x = x")
                       , ("A", "import B\nexport (wrap, one)\nwrap x = helper x\nhelper x = inner x\nother x = x\none = 1") ]
                       "A"
                       ["A.helper", "A.wrap", "B.inner", "Core.Pair.atMost", "Core.Pair.equal", "Eq$(,)$Core.Eq.==", "Eq$Down$Core.Eq.==", "Eq$linear (,)$Core.Eq.==", "Foldable$Maybe$Core.Foldable.fold", "Foldable$linear Maybe$Core.Foldable.fold", "Functor$Maybe$Core.Functor.map", "Functor$linear Maybe$Core.Functor.map", "Ord$(,)$Core.Ord.<=", "Ord$Down$Core.Ord.<=", "Ord$linear (,)$Core.Ord.<=", "Traverse$Maybe$Core.Traverse.traverse", "Traverse$linear Maybe$Core.Traverse.traverse"]

        , testCase "a changed generic body changes the hash" $ do
            a <- hashOf "f x = case x of\n  y -> x"
            b <- hashOf "f x = x"
            if a /= b then pure () else assertFailure "expected the hashes to differ"
        ]

    , testCase "differing copies of one name are an error" $
        case linkSpecialisations [[Fun "A.f$Int" (1 :: Int)], [Fun ("A.f$Int" :: ByteString) 2]] of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected an error, got #{r}|]
    ]

load :: [(ByteString, ByteString)] -> ByteString -> IO [LoadedModule]
load mods src = do
    lib <- libraryDir
    let fetch name = maybe (fromDisk [lib] name) (pure . Right) (M.lookup name table)
    loadWith fetch src >>= either (assertFailure . C8.unpack) pure
    where
    table = M.fromList [ (ModuleName (C8.split '.' n), s) | (n, s) <- mods ]

checked :: [(ByteString, ByteString)] -> ByteString -> IO [CheckedModule]
checked mods src = load mods src >>= either (assertFailure . C8.unpack) pure . checkProgram

-- | The functions the test's modules emit, linked.
emits :: [(ByteString, ByteString)] -> ByteString -> [ByteString] -> Assertion
emits mods src expected = do
    cs <- checked mods src
    emitted <- emittedBy (mainModuleName : [ ModuleName (C8.split '.' n) | (n, _) <- mods ]) cs
    sort emitted @?= sort expected

-- | The functions one module emits, before linking, in order.
emitsIn :: [(ByteString, ByteString)] -> ByteString -> ByteString -> [ByteString] -> Assertion
emitsIn mods src name expected = do
    cs <- checked mods src
    emitted <- emittedBy [ModuleName [name]] cs
    emitted @?= expected

emittedBy :: [ModuleName] -> [CheckedModule] -> IO [ByteString]
emittedBy ms cs =
    names <$> either (assertFailure . C8.unpack) pure (monomorphiseProgram only)
    where
    only = [ if cmName c `elem` ms then c else c { cmTyped = mempty } | c <- cs ]

names :: Module (Expr (MType ByteString) ByteString) ByteString -> [ByteString]
names md = [ n | Fun n _ <- getFunDefns md ]

genericsOf :: [(ByteString, ByteString)] -> ByteString -> [ByteString] -> Assertion
genericsOf mods name expected = do
    cs <- checked mods ("import " <> name <> "\nmain = 1")
    case [ cmInterface c | c <- cs, cmName c == ModuleName [name] ] of
        iface : _ -> [ f | f <- M.keys (ifaceGenerics iface), not ("Copy$" `C8.isPrefixOf` f) ] @?= expected
        []        -> assertFailure [i|no module #{name}|]

hashOf :: ByteString -> IO String
hashOf a = do
    cs <- checked [("A", a)] "import A\nmain = 1"
    pure (concat [ show (ifaceHash (cmInterface c)) | c <- cs, cmName c == ModuleName ["A"] ])

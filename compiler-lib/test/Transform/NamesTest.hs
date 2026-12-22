module Transform.NamesTest ( tests ) where

import Parse.Lex        (runLexer)
import Parse.Token      (Token (..))
import Transform.Names
import TypeSystem.Types (Type (..), tyArr, typeBool, typeInt)

import           Data.ByteString (ByteString)
import           Data.List       (nub, tails)
import qualified Data.Set as S
import qualified Data.Vector as V

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (testCase, (@?=))

tests :: TestTree
tests = testGroup "Names"

    [ testCase "a program can write source names" $
        filter (not . writable) sources @?= []

    , testCase "but no generated name" $
        [ n | (_, ns) <- generated, n <- ns, writable n ] @?= []

    , testCase "no two phases generate the same name" $
        [ (p, q, n) | (p, ns) : rest <- tails (("source", sources) : generated)
                    , (q, ms)        <- rest
                    , n              <- S.toList (S.fromList ns `S.intersection` S.fromList ms) ]
            @?= []

    , testCase "different type arguments give different specialisations" $
        let names = map (specialisationName "f") typeArgs
        in length (nub names) @?= length names
    ]

writable :: ByteString -> Bool
writable n = case runLexer n of
    Right (_, ts) -> V.toList ts `elem` map pure [TLowerStart n, TUpperStart n, TQualLower n, TQualUpper n]
    Left _        -> False

sources :: [ByteString]
sources = ["f", "main", "x1", "Main.f", "Core.id", "A.B.g", "Main.Box", "List", "Eq"]

generated :: [(String, [ByteString])]
generated =
    [ ("instance",       instances)
    , ("specialisation", specialisations)
    , ("eta",            map etaParam [0 .. 20])
    , ("lifted",         [ lifted top n | top <- sources <> instances <> specialisations, n <- [0 .. 20] ])
    , ("inlined",        map inlined [0 .. 20])
    , ("anf",            map anfTemp [0 .. 20])
    , ("unit",           map unitParam [0 .. 20])
    , ("ignored",        map ignoredParam [0 .. 20])
    , ("start",          [startPoint])
    , ("initialiser",    map initialiser (sources <> instances <> specialisations))
    ]

instances :: [ByteString]
instances = [ instanceFunName c t m | c <- ["Eq", "Main.Size"], t <- ["Int", "Main.Box", "List"]
                                    , m <- ["equals", "Core.equals", "m0", "Main.size", "==", "Core.Ord.<="] ]

specialisations :: [ByteString]
specialisations = [ specialisationName f args | f <- sources <> instances, args <- typeArgs ]

typeArgs :: [[Type ByteString]]
typeArgs =
    [ []
    , [typeInt]
    , [typeBool]
    , [typeInt, typeBool]
    , [typeBool, typeInt]
    , [list typeInt]
    , [list (list typeInt)]
    , [TyCon "Pair" `TyApp` typeInt `TyApp` typeBool]
    , [TyCon "Pair" `TyApp` typeInt, typeBool]
    , [tyArr [typeInt] typeInt]
    , [tyArr [typeInt, typeInt] typeBool]
    , [tyArr [tyArr [typeInt] typeInt] typeInt]
    ]
    where
    list = TyApp (TyCon "List")

module Optimisation.UnwrapTest ( tests ) where

import Core.Module      (startPoint)
import Link             (reachable)
import Loader           (fromDisk, libraryDir, loadWith)
import Optimisation     (Optimisation (..), Optimisations)
import Pipeline         (compileProgram)
import Transform.Anf    (NFun (..), NModule (..))
import TypeSystem.Types (MType)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Set as S

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertBool, assertFailure, testCase)

-- What a program does is the same either way: the interpreters' tests, and codegen's, run
-- every program both ways. These are of what's left in it.
tests :: TestTree
tests = testGroup "Unwrap"

    [ testCase "a newtype leaves nothing, in values or types" $
        gone "Id" [ "newtype Id = Id Word", "less : (Id, Id) -> Bool", "less a b = case (a, b) of", "    (Id x, Id y) -> x < y"
                  , "main = if less (Id 1w) (Id 2w) then 1 else 0" ]

    , testCase "nor inside another type, or as a type's argument" $
        gone "Id" [ "data Maybe a = Nothing | Just a", "newtype Id a = Id a", "f : Maybe (Id (Id Int)) -> Id Int", "f m = case m of", "    Just (Id x) -> x"
                  , "    Nothing -> Id 0", "main = case f (Just (Id (Id 3))) of", "    Id n -> n" ]

    , testCase "nor if it's linear" $
        gone "File" [ "linear newtype File = File Int", "close : File -> Int", "close f = open f of", "    File n -> n", "main = close (File 3)" ]

    , testCase "nor around a function" $
        gone "Fn" [ "newtype Fn = Fn (Int -> Int)", "f = Fn (\\n. n + 1)", "main = case f of", "    Fn g -> g 2" ]

    , testCase "data stays as it is" $
        left "Id" [ "data Id = Id Int", "f : Id -> Id", "f i = case i of", "    Id n -> Id (n + 1)", "main = case f (Id 1) of", "    Id n -> n" ]

    , testCase "and so does a newtype that's made from itself" $
        left "Rec" [ "data Maybe a = Nothing | Just a", "newtype Rec = Rec (Maybe Rec)", "deep : Rec -> Int", "deep r = case r of"
                   , "    Rec Nothing -> 0", "    Rec (Just s) -> 1 + deep s", "main = deep (Rec (Just (Rec Nothing)))" ]
    ]

gone, left :: String -> [ByteString] -> Assertion
gone name src = mentions name src >>= assertBool "it's still there" . not
left name src = mentions name src >>= assertBool "it's gone"

-- | Whether what's compiled has a type or constructor of this name.
mentions :: String -> [ByteString] -> IO Bool
mentions name src = C8.isInfixOf (C8.pack ("Main." <> name <> "\"")) . C8.pack . show <$> program (S.singleton Unwrapping) (C8.unlines src)

program :: Optimisations -> ByteString -> IO [NFun (MType ByteString) ByteString]
program optimisations src = do
    lib <- libraryDir
    loadWith (fromDisk [lib]) src >>= \loaded -> case loaded >>= compileProgram optimisations of
        Left err           -> assertFailure (C8.unpack err)
        Right (NModule fs) -> pure (reachable startPoint fs)

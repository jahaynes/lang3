module TypeSystem.RulesTest ( tests ) where

import Loader                  (loadSource)
import TypeSystem.CheckProgram (checkProgram)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List               (partition)
import           Data.Maybe              (mapMaybe)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (assertBool, assertFailure, testCase, testCaseSteps)

-- | Each example in notes/memory-rules.md, which says on its first line whether it
-- works, or what the error has in it if it's refused.
tests :: TestTree
tests = testGroup "notes/memory-rules.md"

    [ testCaseSteps "every example does what it says" $ \step -> do
        (before, examples) <- partition ((== "-- before every example") . title) . blocks <$> C8.readFile "../notes/memory-rules.md"
        assertBool "there are some" (length examples > 40)
        mapM_ (\e -> step (C8.unpack (heading e <> ": " <> title e)) >> check (foldMap source before) e) examples

    , testCase "and one that doesn't would be noticed" $
        mapM_ (\t -> assertBool (C8.unpack t) (says t (Left "an error") /= Nothing)) ["-- works", "-- refused: another", "-- maybe"]
    ]

-- | A block of code, by the heading it's under, and its first line.
data Example =
    Example { heading :: !ByteString
            , title   :: !ByteString
            , source  :: !ByteString
            }

blocks :: ByteString -> [Example]
blocks = outside "" . C8.lines
    where
    outside under = \case
        []                              -> []
        l : ls | l == "```"             -> let (code, rest) = break (== "```") ls
                                           in Example under (C8.concat (take 1 code)) (C8.unlines code) : outside under (drop 1 rest)
               | "#" `C8.isPrefixOf` l  -> outside (C8.dropWhile (`elem` ("# " :: String)) l) ls
               | otherwise              -> outside under ls

check :: ByteString -> Example -> IO ()
check before e = do
    -- An example's own imports have to be first.
    let (imports, code) = partition ("import " `C8.isPrefixOf`) (C8.lines (source e))
    result <- loadSource [] (C8.unlines imports <> before <> C8.unlines (code <> ["main = 0"]))
    mapM_ (assertFailure . C8.unpack . ((heading e <> "\n" <> source e) <>)) $
        says (title e) (() <$ (result >>= checkProgram))

-- | What's wrong, if an example doesn't do what it says.
says :: ByteString -> Either ByteString () -> Maybe ByteString
says claim result = case (claim, result) of
    _ | works, Left err <- result                 -> Just ("is refused: " <> err)
      | works                                     -> Nothing
      | [why] <- refused, Left err <- result      -> if why `C8.isInfixOf` err then Nothing else Just ("is refused, but with: " <> err)
      | [_] <- refused                            -> Just "is accepted"
      | otherwise                                 -> Just "doesn't start with -- works, or -- refused: and why"
    where
    works   = "-- works" `C8.isPrefixOf` claim
    refused = mapMaybe (C8.stripPrefix "-- refused: ") [claim]

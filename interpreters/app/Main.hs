module Main (main) where

import Interpret.Both            (Both (..), runBoth)
import Interpret.Common          (Value, renderValue)
import Loader                    (loadFile)

import           Control.Monad           (join)
import           Data.ByteString         (ByteString)
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.IO               (hPutStrLn, stderr)

main :: IO ()
main = getArgs >>= parseArgs [] >>= \case

    Just (roots, path) -> do
        mods <- orDie "load" =<< loadFile roots path
        let both = runBoth mods
        core <- orDie "type" (bothCore both)
        let anf = join (bothAnf both)

        putStrLn [i|core: #{showResult core}|]
        putStrLn [i|anf:  #{showResult anf}|]

        if fmap renderValue core == fmap renderValue anf
            then pure ()
            else hPutStrLn stderr "interpreters disagree" >> exitFailure

    Nothing -> hPutStrLn stderr "usage: interpret [-I DIR]... FILE" >> exitFailure

    where
    parseArgs :: [FilePath] -> [String] -> IO (Maybe ([FilePath], FilePath))
    parseArgs roots = \case
        "-I" : dir : rest -> parseArgs (roots <> [dir]) rest
        [path]            -> pure (Just (roots, path))
        _                 -> pure Nothing

    showResult :: Either ByteString (Value ByteString) -> String
    showResult = either (\e -> [i|error: #{e}|]) renderValue

    orDie :: String -> Either ByteString a -> IO a
    orDie what = either (\e -> hPutStrLn stderr [i|#{what}: #{e}|] >> exitFailure) pure

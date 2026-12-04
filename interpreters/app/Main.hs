module Main (main) where

import Interpret.Anf             (runAnf)
import Interpret.Common          (Value, renderValue)
import Interpret.Core            (runCore)
import Loader                    (loadProgramFile)
import Pipeline                  (compileProgram)
import TypeSystem.CheckProgram   (inferProgram)

import           Data.ByteString         (ByteString)
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.IO               (hPutStrLn, stderr)

main :: IO ()
main = getArgs >>= parseArgs [] >>= \case

    Just (roots, path) -> do
        mods  <- orDie "load"  =<< loadProgramFile roots path
        typed <- orDie "type"  (inferProgram mods)

        let core = runCore typed
            anf  = compileProgram mods >>= runAnf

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

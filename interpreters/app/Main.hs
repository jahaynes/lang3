module Main (main) where

import Interpret.Both            (Both (..), runBoth)
import Interpret.Common          (Value (..), renderValue)
import Interpret.Eval            (Eval (..), collect)
import Loader                    (loadFile)
import Pipeline                  (Inlining (..))

import           Control.Monad           (when)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import qualified Data.ByteString.Lazy.Char8 as BLC
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (ExitCode (..), exitFailure, exitWith)
import           System.IO               (hPutStrLn, stderr)

main :: IO ()
main = getArgs >>= parseArgs Inline [] >>= \case

    Just (inlining, roots, path) -> do
        mods <- orDie "load" =<< loadFile roots path
        input <- map BL.toStrict . BLC.lines <$> BLC.getContents
        let both = runBoth inlining mods
        (output, core) <- collect input <$> orDie "type" (bothCore both)
        let (anfOutput, anf)         = collect input (either Failed id (bothAnf both))
            (machineOutput, machine) = collect input (either Failed id (bothAbstractMachine both))

        mapM_ C8.putStrLn output

        putStrLn [i|core:    #{showResult core}|]
        putStrLn [i|anf:     #{showResult anf}|]
        putStrLn [i|machine: #{either (\e -> "error: " <> show e) show machine}|]

        when (anfOutput /= output || machineOutput /= output) $
            hPutStrLn stderr "interpreters disagree on output" >> exitFailure

        case (core, anf) of
            (Right (VInt code), Right (VInt code')) | code == code' -> exitWith (exitCode code)
            _ | fmap renderValue core == fmap renderValue anf -> exitFailure
              | otherwise -> hPutStrLn stderr "interpreters disagree" >> exitFailure

    Nothing -> hPutStrLn stderr "usage: interpret [--inline|--no-inline] [-I DIR]... FILE" >> exitFailure

    where
    parseArgs :: Inlining -> [FilePath] -> [String] -> IO (Maybe (Inlining, [FilePath], FilePath))
    parseArgs inlining roots = \case
        "--inline" : rest    -> parseArgs Inline roots rest
        "--no-inline" : rest -> parseArgs NoInline roots rest
        "-I" : dir : rest -> parseArgs inlining (roots <> [dir]) rest
        [path]            -> pure (Just (inlining, roots, path))
        _                 -> pure Nothing

    -- As a compiled program's, one past what an exit status holds is 255.
    exitCode 0 = ExitSuccess
    exitCode n = ExitFailure (if n > 0 && n <= 255 then n else 255)

    showResult :: Either ByteString (Value ByteString) -> String
    showResult = either (\e -> [i|error: #{e}|]) renderValue

    orDie :: String -> Either ByteString a -> IO a
    orDie what = either (\e -> hPutStrLn stderr [i|#{what}: #{e}|] >> exitFailure) pure

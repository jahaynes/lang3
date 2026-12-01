module Main (main) where

import Interpret.Anf             (runAnf)
import Interpret.Common          (Value, renderValue)
import Interpret.Core            (runCore)
import Library.Core              (withCore)
import Parse.LexAndParse         (runModule)
import Pipeline                  (compile)
import TypeSystem.InferModule (inferModule)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.IO               (hPutStrLn, stderr)

main :: IO ()
main = getArgs >>= \case

    [path] -> do
        src <- C8.readFile path
        md    <- orDie "parse" (runModule src)
        typed <- orDie "type"  (inferModule (withCore md))

        let core = runCore typed
            anf  = compile md >>= runAnf

        putStrLn [i|core: #{showResult core}|]
        putStrLn [i|anf:  #{showResult anf}|]

        if fmap renderValue core == fmap renderValue anf
            then pure ()
            else hPutStrLn stderr "interpreters disagree" >> exitFailure

    _ -> hPutStrLn stderr "usage: interpret FILE" >> exitFailure

    where
    showResult :: Either ByteString (Value ByteString) -> String
    showResult = either (\e -> [i|error: #{e}|]) renderValue

    orDie :: String -> Either ByteString a -> IO a
    orDie what = either (\e -> hPutStrLn stderr [i|#{what}: #{e}|] >> exitFailure) pure

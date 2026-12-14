module Main (main) where

import CodeGen                 (codegen)
import CodeGen.RegisterMachine (registerMachine)
import CodeGen.X86_64.Emit     (emitAssembly)
import CodeGen.X86_64.Target   (x86_64)
import Loader                  (loadFile)
import TypeSystem.CheckProgram (checkProgram)

import qualified Data.ByteString.Lazy as BL
import           Data.ByteString         (ByteString)
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.FilePath         (dropExtension)
import           System.IO               (hPutStrLn, stderr)
import           System.Process          (callProcess)

data Opts =
    Opts { roots   :: [FilePath]
         , output  :: Maybe FilePath
         , asmOnly :: Bool
         }

main :: IO ()
main = getArgs >>= parseArgs (Opts [] Nothing False) >>= \case

    Just (opts, path) -> do
        mods <- orDie "load" =<< loadFile (roots opts) path
        asm  <- orDie "codegen" (checkProgram mods >>= codegen >>= registerMachine x86_64 >>= emitAssembly)
        let out = maybe (dropExtension path) id (output opts)
        if asmOnly opts
            then BL.writeFile out asm
            else do
                BL.writeFile (out <> ".s") asm
                callProcess "as" ["-o", out <> ".o", out <> ".s"]
                callProcess "ld" ["-o", out, out <> ".o"]

    Nothing -> hPutStrLn stderr "usage: l3c [-I DIR]... [-o OUT] [-S] FILE" >> exitFailure

    where
    parseArgs :: Opts -> [String] -> IO (Maybe (Opts, FilePath))
    parseArgs opts = \case
        "-I" : dir : rest -> parseArgs opts { roots = roots opts <> [dir] } rest
        "-o" : out : rest -> parseArgs opts { output = Just out } rest
        "-S" : rest       -> parseArgs opts { asmOnly = True } rest
        [path]            -> pure (Just (opts, path))
        _                 -> pure Nothing

    orDie :: String -> Either ByteString a -> IO a
    orDie what = either (\e -> hPutStrLn stderr [i|#{what}: #{e}|] >> exitFailure) pure

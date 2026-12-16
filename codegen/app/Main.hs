module Main (main) where

import CodeGen                 (codegen)
import CodeGen.RegisterMachine (registerMachine)
import CodeGen.X86_64.Emit     (emitAssembly)
import CodeGen.X86_64.Target   (x86_64)
import Loader                  (loadFile, sourceExtension)
import TypeSystem.CheckProgram (checkProgram)

import CodeGen.PortableHostInterface.LinuxX86_64 (buildExecutable)

import qualified Data.ByteString.Lazy as BL
import           Data.ByteString         (ByteString)
import           Data.List               (partition)
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.FilePath         (dropExtension, isExtensionOf, takeExtension)
import           System.IO               (hPutStrLn, stderr)

data Opts =
    Opts { roots   :: [FilePath]
         , output  :: Maybe FilePath
         , asmOnly :: Bool
         , files   :: [FilePath]
         , libs    :: [String]
         }

main :: IO ()
main = getArgs >>= parseArgs (Opts [] Nothing False [] []) >>= \case

    Just (opts, path) -> do
        mods <- orDie "load" =<< loadFile (roots opts) path
        prog <- orDie "codegen" (checkProgram mods >>= codegen >>= registerMachine x86_64)
        let out = maybe (dropExtension path) id (output opts)
        if asmOnly opts
            then orDie "codegen" (emitAssembly prog) >>= BL.writeFile out
            else buildExecutable (files opts) (libs opts) out prog >>= orDie "build"

    Nothing -> hPutStrLn stderr "usage: l3c [-I DIR]... [-o OUT] [-S] FILE.l3 [FILE.c|.s|.o|.a]... [-LDIR]... [-lLIB]..." >> exitFailure

    where
    parseArgs :: Opts -> [String] -> IO (Maybe (Opts, FilePath))
    parseArgs opts = \case
        "-I" : dir : rest -> parseArgs opts { roots = roots opts <> [dir] } rest
        "-o" : out : rest -> parseArgs opts { output = Just out } rest
        "-S" : rest       -> parseArgs opts { asmOnly = True } rest
        lib@('-' : c : _ : _) : rest | c `elem` ("lL" :: String) ->
            parseArgs opts { libs = libs opts <> [lib] } rest
        file : rest
            | takeExtension file `elem` ["." <> sourceExtension, ".c", ".s", ".o", ".a"] ->
                parseArgs opts { files = files opts <> [file] } rest
        []                -> pure $ case partition (sourceExtension `isExtensionOf`) (files opts) of
            ([path], others) -> Just (opts { files = others }, path)
            _                -> Nothing
        _                 -> pure Nothing

    orDie :: String -> Either ByteString a -> IO a
    orDie what = either (\e -> hPutStrLn stderr [i|#{what}: #{e}|] >> exitFailure) pure

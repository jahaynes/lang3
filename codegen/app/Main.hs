module Main (main) where

import CodeGen                 (codegen, codegenUnits)
import CodeGen.Mode            (Mode (..), arenasByHand, countsUsed)
import CodeGen.Platform        (Platform (..), buildExecutable)
import CodeGen.Platforms       (platforms, thisPlatform)
import CodeGen.RegisterMachine (registerMachine)
import CodeGen.Wasm            (buildWasm)
import Loader                  (LoadedModule, loadFile, sourceExtension)
import Optimisation            (Optimisations, allOptimisations, optimisationFlag, optimisationFlags)
import TypeSystem.CheckProgram (CheckedModule, checkProgram)

import qualified Data.ByteString.Lazy as BL
import           Data.ByteString         (ByteString)
import           Data.List               (find, intercalate, partition)
import           Data.String.Interpolate (i)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.FilePath         (dropExtension, isExtensionOf, takeExtension)
import           System.IO               (hPutStrLn, stderr)

data Opts =
    Opts { roots   :: [FilePath]
         , output  :: Maybe FilePath
         , asmOnly :: Bool
         , target  :: Maybe Backend
         , mode    :: Mode
         , optimisations :: Optimisations
         , files   :: [FilePath]
         , libs    :: [String]
         }

-- | WebAssembly is a directory: see CodeGen.Wasm.
data Backend
    = Native Platform
    | Wasm

main :: IO ()
main = getArgs >>= parseArgs (Opts [] Nothing False (Native <$> thisPlatform) Release allOptimisations [] []) >>= \case

    Just (opts, path) | Just Wasm <- target opts -> do
        orDie "wasm" (if null (files opts) && null (libs opts) && not (asmOnly opts) then Right () else Left "takes only the .l3 file: foreign functions are given in JS, to main")
        mods <- orDie "load" =<< loadFile (roots opts) path
        refuseByHand opts mods
        checked <- orDie "codegen" (checkProgram mods)
        warnCounts opts "wasm" False checked
        units <- orDie "codegen" (codegenUnits (optimisations opts) checked)
        buildWasm (maybe (dropExtension path) id (output opts)) units >>= orDie "build"

    Just (opts, path) -> do
        platform <- orDie "target" (maybe (Left [i|none for this machine: give one of #{names} with --target|]) Right (nativeTarget opts))
        mods <- orDie "load" =<< loadFile (roots opts) path
        refuseByHand opts mods
        checked <- orDie "codegen" (checkProgram mods)
        warnCounts opts (platformName platform) (platformCounts platform) checked
        prog <- orDie "codegen" (codegen (optimisations opts) checked >>= registerMachine (platformTarget platform))
        let out = maybe (dropExtension path) id (output opts)
        if asmOnly opts
            then orDie "codegen" (platformAssembly platform (mode opts) prog) >>= BL.writeFile out
            else buildExecutable (mode opts) platform (files opts) (libs opts) out prog >>= orDie "build"

    Nothing -> hPutStrLn stderr [i|usage: l3c [-I DIR]... [-o OUT] [-S] [--debug] #{optimisationFlags} [--target #{names}] FILE.l3 [FILE.c|.s|.o|.a]... [-LDIR]... [-lLIB]...|] >> exitFailure

    where
    names = intercalate "|" (map platformName platforms <> ["wasm"])

    nativeTarget opts = case target opts of
        Just (Native p) -> Just p
        _               -> Nothing

    refuseByHand :: Opts -> [LoadedModule] -> IO ()
    refuseByHand opts mods = case arenasByHand mods of
        es@(_ : _) | mode opts == Release -> mapM_ (\e -> hPutStrLn stderr [i|codegen: #{e}|]) es >> exitFailure
        _                                 -> pure ()

    warnCounts :: Opts -> String -> Bool -> [CheckedModule] -> IO ()
    warnCounts opts name counts checked
        | not counts           = warn [i|on #{name}|]
        | mode opts == Release = warn "without --debug"
        | otherwise            = pure ()
        where
        warn why = mapM_ (\w -> hPutStrLn stderr [i|warning: #{w}|]) (countsUsed why checked)

    parseArgs :: Opts -> [String] -> IO (Maybe (Opts, FilePath))
    parseArgs opts = \case
        "-I" : dir : rest -> parseArgs opts { roots = roots opts <> [dir] } rest
        "-o" : out : rest -> parseArgs opts { output = Just out } rest
        "--debug" : rest  -> parseArgs opts { mode = Debug } rest
        "-S" : rest       -> parseArgs opts { asmOnly = True } rest
        flag : rest | Just change <- optimisationFlag flag -> parseArgs opts { optimisations = change (optimisations opts) } rest
        "--target" : "wasm" : rest -> parseArgs opts { target = Just Wasm } rest
        "--target" : name : rest | Just p <- find ((== name) . platformName) platforms ->
            parseArgs opts { target = Just (Native p) } rest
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

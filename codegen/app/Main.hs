module Main (main) where

import CodeGen                 (codegen, codegenUnits)
import CodeGen.Native          (buildNative)
import CodeGen.Platform        (Platform (..))
import CodeGen.Platforms       (platforms, thisPlatform)
import CodeGen.RegisterMachine (registerMachine)
import CodeGen.Wasm            (buildWasm)
import Loader                  (fromRoots, sourceExtension)
import Optimisation            (Optimisations, allOptimisations, optimisationFlag, optimisationFlags)
import Store                   (Store, withStore)
import TypeSystem.CheckProgram (CheckedModule)
import TypeSystem.Incremental  (checkIncrementally)

import qualified Data.ByteString as B
import qualified Data.ByteString.Lazy as BL
import           Data.ByteString         (ByteString)
import           Data.List               (find, intercalate, partition)
import           Data.String.Interpolate (i)
import           GHC.Fingerprint         (Fingerprint)
import           System.Environment      (getArgs)
import           System.Exit             (exitFailure)
import           System.FilePath         (dropExtension, isExtensionOf, takeDirectory, takeExtension)
import           System.IO               (hPutStrLn, stderr)

data Opts =
    Opts { roots   :: [FilePath]
         , output  :: Maybe FilePath
         , asmOnly :: Bool
         , target  :: Maybe Backend
         , optimisations :: Optimisations
         , caching :: Bool
         , files   :: [FilePath]
         , libs    :: [String]
         }

-- | WebAssembly is a directory: see CodeGen.Wasm.
data Backend
    = Native Platform
    | Wasm

main :: IO ()
main = getArgs >>= parseArgs (Opts [] Nothing False (Native <$> thisPlatform) allOptimisations True [] []) >>= \case

    Just (opts, path) | Just Wasm <- target opts -> do
        orDie "wasm" (if null (files opts) && null (libs opts) && not (asmOnly opts) then Right () else Left "takes only the .l3 file: foreign functions are given in JS, to main")
        withStore (caching opts) $ \store -> do
            checked <- check store opts path
            units <- orDie "codegen" (codegenUnits (optimisations opts) (map snd checked))
            buildWasm (maybe (dropExtension path) id (output opts)) units >>= orDie "build"

    Just (opts, path) -> do
        platform <- orDie "target" (maybe (Left [i|none for this machine: give one of #{names} with --target|]) Right (nativeTarget opts))
        let out = maybe (dropExtension path) id (output opts)
        withStore (caching opts) $ \store -> do
            checked <- check store opts path
            if asmOnly opts
                then orDie "codegen" (codegen (optimisations opts) (map snd checked) >>= registerMachine (platformTarget platform) >>= platformAssembly platform) >>= BL.writeFile out
                else buildNative store platform (optimisations opts) (files opts) (libs opts) out checked >>= orDie "build"

    Nothing -> hPutStrLn stderr [i|usage: l3c [-I DIR]... [-o OUT] [-S] [--no-cache] #{optimisationFlags} [--target #{names}] FILE.l3 [FILE.c|.s|.o|.a]... [-LDIR]... [-lLIB]...|] >> exitFailure

    where
    names = intercalate "|" (map platformName platforms <> ["wasm"])

    check :: Store -> Opts -> FilePath -> IO [(Fingerprint, CheckedModule)]
    check store opts path = do
        src   <- B.readFile path
        fetch <- fromRoots (roots opts <> [takeDirectory path])
        checkIncrementally store fetch src >>= orDie "check"

    nativeTarget opts = case target opts of
        Just (Native p) -> Just p
        _               -> Nothing

    parseArgs :: Opts -> [String] -> IO (Maybe (Opts, FilePath))
    parseArgs opts = \case
        "-I" : dir : rest -> parseArgs opts { roots = roots opts <> [dir] } rest
        "-o" : out : rest -> parseArgs opts { output = Just out } rest
        "-S" : rest       -> parseArgs opts { asmOnly = True } rest
        "--no-cache" : rest -> parseArgs opts { caching = False } rest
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

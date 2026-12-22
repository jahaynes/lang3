module CodeGen.Platform ( Job
                        , Platform (..)
                        , assemble
                        , buildExecutable
                        , objectFile
                        ) where

import CodeGen.PortableHostInterface          (HostFunction (..), hostSymbol)
import CodeGen.RegisterMachine.InstructionSet (Program, Reg)
import CodeGen.RegisterMachine.Target         (Target)
import Loader                                 (runtimeDir)
import Store                                  (Store, keyFor, recall, remember, stored)

import           Control.Exception          (finally)
import           Control.Monad              (filterM)
import           Control.Monad.IO.Class     (liftIO)
import           Control.Monad.Trans.Except (ExceptT (..), except, runExceptT, throwE)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import qualified Data.Map.Strict as M
import           Data.Maybe                 (fromMaybe)
import           Data.Set                   (Set)
import qualified Data.Set as S
import           Data.String.Interpolate    (i)
import           GHC.Conc                   (getNumProcessors)
import           GHC.Fingerprint            (Fingerprint)
import           System.Directory           (doesFileExist, removeFile, renameFile)
import           System.Exit                (ExitCode (..))
import           System.FilePath            ((<.>), (</>), takeDirectory, takeExtension, takeFileName)
import           System.IO                  (hClose, openBinaryTempFile)
import           System.Process             (CreateProcess (..), createProcess, proc, rawSystem, readProcessWithExitCode, waitForProcess)

-- | Somewhere native code can run, and how to build it. A tool is a command
-- and its first arguments. 'platformRuntime' is files in the runtime
-- directory: Core's foreign functions, and whatever else a program needs.
data Platform =
    Platform { platformName         :: !String
             , platformTarget       :: !Target
             , platformAssembly     :: !(Program Reg -> Either ByteString BL.ByteString)
             , platformRuntime      :: ![FilePath]
             , platformSymbolPrefix :: !ByteString
             , platformAssembler    :: ![String]
             , platformCompiler     :: ![String]
             , platformLinker       :: ![String]
             , platformLibcLinker   :: ![String]
             }

-- | Work for a tool, and where its result goes.
data Job =
    Job { jobResult  :: !FilePath
        , jobSource  :: !(Maybe BL.ByteString)
          -- ^ assembly, to put in a file for the tool
        , jobCommand :: FilePath -> FilePath -> [String]
          -- ^ given where that is, and where to put the result
        }

-- | The object for this assembly, which has the hash of the assembly, so what
-- comes to the same is only assembled once. The job is to make it, if it's
-- not there already.
assemble :: Store -> Platform -> BL.ByteString -> IO (Fingerprint, [Job])
assemble store platform asm = do
    exists <- doesFileExist object
    pure (key, [ Job object (Just asm) (\source out -> platformAssembler platform <> ["-o", out, source]) | not exists ])
    where
    key    = keyFor store "object" (platformAssembler platform, asm)
    object = objectFile store key

objectFile :: Store -> Fingerprint -> FilePath
objectFile store key = stored store "object" key "o"

-- | As many at once as there are processors. Each result is renamed into
-- place, so another compiler never sees half of one.
runJobs :: [Job] -> ExceptT ByteString IO ()
runJobs jobs = do
    n <- liftIO getNumProcessors
    mapM_ wave (chunks n (M.elems (M.fromList [ (jobResult j, j) | j <- jobs ])))
    where
    wave js = do
        results <- liftIO $ do
            running <- traverse start js
            traverse finish running
        except (sequence_ results)

    -- Each has files of its own, as another compiler could be doing the same.
    start j = do
        temporary <- temporaryFor j "o" (const (pure ()))
        source    <- traverse (temporaryFor j "s" . flip BL.hPut) (jobSource j)
        let command = jobCommand j (fromMaybe "" source) temporary
        (_, _, _, process) <- createProcess (proc (concat (take 1 command)) (drop 1 command)) { delegate_ctlc = True }
        pure (j, temporary, source, command, process)

    finish (j, temporary, source, command, process) = do
        code <- waitForProcess process
        mapM_ removeFile source
        case code of
            ExitSuccess   -> Right () <$ renameFile temporary (jobResult j)
            ExitFailure _ -> failed command <$ removeFile temporary

    temporaryFor j ext write = do
        (file, h) <- openBinaryTempFile (takeDirectory (jobResult j)) (takeFileName (jobResult j) <.> ext)
        file <$ (write h >> hClose h)

    chunks n xs = case splitAt n xs of
        ([], _)    -> []
        (c, rest)  -> c : chunks n rest

-- | Foreign functions are implemented by C, assembly, objects or archives:
-- these, and the platform's own. Given any, or libraries, libc is linked too.
-- The program is these objects, from 'assemble', and what makes those that
-- aren't there yet. The temporary files are numbered so as not to overwrite
-- the files given: one.l3's could well be in one.s.
buildExecutable :: Store
                -> Platform
                -> [FilePath]
                -> [String]
                -> FilePath
                -> [Fingerprint]
                -> [Job]
                -> [HostFunction]
                -> ([HostFunction] -> [HostFunction])
                -> IO (Either ByteString ())
buildExecutable store platform files libraries out objects jobs hosts usedOf =
    runExceptT build `finally` (filterM doesFileExist temporaries >>= mapM_ removeFile)
    where
    numbered    = zip [ [i|#{out}.#{n}.o|] | n <- [1 :: Int ..] ] files
    temporaries = [ o | (o, f) <- numbered, not (linkable f) ]

    build = do
        lib <- liftIO runtimeDir
        runtime <- liftIO (traverse (runtimeObject lib) (platformRuntime platform))
        runJobs (jobs <> concatMap snd runtime <> [ Job o Nothing (const (compiled lib f)) | (o, f) <- numbered, not (linkable f) ])
        let given = [ if linkable f then f else o | (o, f) <- numbered ]
        ours   <- traverse (runtimeSymbols . fst) runtime
        theirs <- traverse definedSymbols given
        let defined = S.unions (ours <> theirs)
            missing = [ h | h <- hosts, (platformSymbolPrefix platform <> hostSymbol h) `S.notMember` defined ]
        case if null missing then [] else usedOf missing of
            []    -> tool (linker <> ["-o", out] <> map (objectFile store) (objects <> map fst runtime) <> given <> libraries)
            f : _ -> throwE [i|foreign function #{hostName f} has no implementation for #{platformName platform}: nothing defines #{hostSymbol f}|]

    linker
        | null files && null libraries = platformLinker platform
        | otherwise                    = platformLibcLinker platform

    compiled lib f o
        | takeExtension f == ".s" = platformAssembler platform <> ["-o", o, f]
        | otherwise               = platformCompiler platform <> ["-I", lib, "-o", o, f]

    -- lang3.h is the only file of ours these include.
    runtimeObject lib file = do
        sources <- traverse (BS.readFile . (lib </>)) [file, "lang3.h"]
        let key = keyFor store "runtime" (compiled "" file "", sources)
        exists <- doesFileExist (objectFile store key)
        pure (key, [ Job (objectFile store key) Nothing (const (compiled lib (lib </> file))) | not exists ])

    runtimeSymbols key = liftIO (recall store "symbols" key) >>= \case
        Just symbols -> pure symbols
        Nothing      -> do
            symbols <- definedSymbols (objectFile store key)
            symbols <$ liftIO (remember store "symbols" key symbols)

    linkable f = takeExtension f `elem` [".o", ".a"]

-- | Not every nm can leave out the undefined ones itself.
definedSymbols :: FilePath -> ExceptT ByteString IO (Set ByteString)
definedSymbols f =
    liftIO (readProcessWithExitCode "nm" ["-g", "-P", f] "") >>= \case
        (ExitSuccess, out, _) -> pure (S.fromList [ s | s : t : _ <- map C8.words (C8.lines (C8.pack out)), t `notElem` ["U", "w", "v"] ])
        (_, _, err)           -> throwE (C8.pack err)

tool :: [String] -> ExceptT ByteString IO ()
tool command =
    liftIO (rawSystem (concat (take 1 command)) (drop 1 command)) >>= \case
        ExitSuccess   -> pure ()
        ExitFailure _ -> except (failed command)

failed :: [String] -> Either ByteString a
failed command = Left [i|failed: #{unwords command}|]

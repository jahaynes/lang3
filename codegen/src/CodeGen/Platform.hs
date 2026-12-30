module CodeGen.Platform ( Platform (..)
                        , buildExecutable
                        ) where

import CodeGen.Arena                           (definitions)
import CodeGen.Mode                            (Mode (..))
import CodeGen.PortableHostInterface          (HostFunction (..), hostSymbol)
import CodeGen.RegisterMachine.InstructionSet (Program, Reg, hostFunctions)
import CodeGen.RegisterMachine.Target         (Target)
import Loader                                 (runtimeDir)

import           Control.Exception          (finally)
import           Control.Monad              (filterM)
import           Control.Monad.IO.Class     (liftIO)
import           Control.Monad.Trans.Except (ExceptT (..), except, runExceptT, throwE)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import           Data.Set                   (Set)
import qualified Data.Set as S
import           Data.String.Interpolate    (i)
import           System.Directory           (doesFileExist, removeFile)
import           System.Exit                (ExitCode (..))
import           System.FilePath            ((</>), takeExtension)
import           System.Process             (rawSystem, readProcessWithExitCode)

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
             , platformDefine       :: !(String -> Int -> [String])
               -- ^ what tells the assembler to define a symbol as this, for the runtime's assembly
             , platformCompiler     :: ![String]
             , platformLinker       :: ![String]
             , platformLibcLinker   :: ![String]
             }

-- | Foreign functions are implemented by C, assembly, objects or archives:
-- these, and the platform's own. Given any, or libraries, libc is linked too.
-- The temporary files are numbered so as not to overwrite these: one.l3's
-- could well be in one.s.
buildExecutable :: Mode -> Platform -> [FilePath] -> [String] -> FilePath -> Program Reg -> IO (Either ByteString ())
buildExecutable mode platform files libraries out prog = do
    lib <- runtimeDir
    let sources     = map (lib </>) (platformRuntime platform) <> files
        numbered    = zip [ [i|#{out}.#{n}.o|] | n <- [1 :: Int ..] ] sources
        temporaries = asmFile : objFile : [ o | (o, f) <- numbered, not (linkable f) ]
    runExceptT (build lib numbered) `finally` (filterM doesFileExist temporaries >>= mapM_ removeFile)
    where
    asmFile = out <> ".0.s"
    objFile = out <> ".0.o"

    build lib numbered = do
        asm <- except (platformAssembly platform prog)
        liftIO (BL.writeFile asmFile asm)
        tool (platformAssembler platform) (concat [ platformDefine platform "L3_DEBUG" 1 | mode == Debug ] <> ["-o", objFile, asmFile])
        objects <- traverse (object lib) numbered
        defined <- S.unions <$> traverse definedSymbols objects
        case [ f | f <- hostFunctions prog, (platformSymbolPrefix platform <> hostSymbol f) `S.notMember` defined ] of
            []    -> tool linker (["-o", out, objFile] <> objects <> libraries)
            f : _ -> throwE [i|foreign function #{hostName f} has no implementation for #{platformName platform}: nothing defines #{hostSymbol f}|]

    linker
        | null files && null libraries = platformLinker platform
        | otherwise                    = platformLibcLinker platform

    object lib (o, f)
        | linkable f              = pure f
        | takeExtension f == ".s" = o <$ tool (platformAssembler platform) (concat [ platformDefine platform s n | (s, n) <- [ ("L3_DEBUG", 1) | mode == Debug ] <> definitions ] <> ["-o", o, f])
        | otherwise               = o <$ tool (platformCompiler platform) (["-DL3_DEBUG" | mode == Debug] <> ["-I", lib, "-o", o, f])

    linkable f = takeExtension f `elem` [".o", ".a"]

-- | Not every nm can leave out the undefined ones itself.
definedSymbols :: FilePath -> ExceptT ByteString IO (Set ByteString)
definedSymbols f =
    liftIO (readProcessWithExitCode "nm" ["-g", "-P", f] "") >>= \case
        (ExitSuccess, out, _) -> pure (S.fromList [ s | s : t : _ <- map C8.words (C8.lines (C8.pack out)), t `notElem` ["U", "w", "v"] ])
        (_, _, err)           -> throwE (C8.pack err)

tool :: [String] -> [String] -> ExceptT ByteString IO ()
tool command rest =
    case command <> rest of
        []          -> throwE "Internal error: a tool with no command"
        name : args -> liftIO (rawSystem name args) >>= \case
            ExitSuccess   -> pure ()
            ExitFailure _ -> throwE [i|failed: #{unwords (name : args)}|]

module CodeGen.PortableHostInterface.LinuxX86_64 ( buildExecutable
                                                 ) where

import CodeGen.PortableHostInterface          (HostFunction (..), hostSymbol)
import CodeGen.RegisterMachine.InstructionSet (Program, Reg, hostFunctions)
import CodeGen.X86_64.Emit                    (emitAssembly)
import Loader                                 (libraryDir)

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

-- | Foreign functions are implemented by C, assembly, objects or archives:
-- these, and Core's own. Given any, or libraries, cc links them with libc;
-- otherwise a program needs nothing but itself. The temporary files are numbered so as not to
-- overwrite these: one.l3's could well be in one.s.
buildExecutable :: [FilePath] -> [String] -> FilePath -> Program Reg -> IO (Either ByteString ())
buildExecutable files libraries out prog = do
    lib <- libraryDir
    let sources     = (lib </> "Core.linux-x86_64.s") : files
        numbered    = zip [ [i|#{out}.#{n}.o|] | n <- [1 :: Int ..] ] sources
        temporaries = asmFile : objFile : [ o | (o, f) <- numbered, not (linkable f) ]
    runExceptT (build lib numbered) `finally` (filterM doesFileExist temporaries >>= mapM_ removeFile)
    where
    asmFile = out <> ".0.s"
    objFile = out <> ".0.o"

    build lib numbered = do
        asm <- except (emitAssembly prog)
        liftIO (BL.writeFile asmFile asm)
        tool "as" ["-o", objFile, asmFile]
        objects <- traverse (object lib) numbered
        defined <- S.unions <$> traverse definedSymbols objects
        case [ f | f <- hostFunctions prog, hostSymbol f `S.notMember` defined ] of
            []    -> link (["-o", out, objFile] <> objects)
            f : _ -> throwE [i|foreign function #{hostName f} has no implementation for Linux x86-64: nothing defines #{hostSymbol f}|]

    link args
        | null files && null libraries = tool "ld" args
        | otherwise                    = tool "cc" ("-no-pie" : args <> libraries)

    object lib (o, f)
        | linkable f               = pure f
        | takeExtension f == ".s"  = o <$ tool "as" ["-o", o, f]
        | otherwise                = o <$ tool "cc" ["-c", "-O2", "-I", lib, "-o", o, f]

    linkable f = takeExtension f `elem` [".o", ".a"]

definedSymbols :: FilePath -> ExceptT ByteString IO (Set ByteString)
definedSymbols f =
    liftIO (readProcessWithExitCode "nm" ["-g", "-P", "--defined-only", f] "") >>= \case
        (ExitSuccess, out, _) -> pure (S.fromList [ s | s : _ <- map C8.words (C8.lines (C8.pack out)) ])
        (_, _, err)           -> throwE (C8.pack err)

tool :: String -> [String] -> ExceptT ByteString IO ()
tool name args =
    liftIO (rawSystem name args) >>= \case
        ExitSuccess   -> pure ()
        ExitFailure _ -> throwE [i|failed: #{unwords (name : args)}|]

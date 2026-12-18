module CodeGen.Wasm ( buildWasm
                    ) where

import CodeGen.AbstractMachine.InstructionSet (Function, Label, Unit)
import CodeGen.Wasm.Emit                      (emitWasm)
import Core.Module                            (renderModuleName)
import Loader                                 (runtimeDir)

import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import           Data.ByteString      (ByteString)
import           Data.List            (intercalate)
import           Data.Map.Strict      (Map)
import           System.Directory     (copyFile, createDirectoryIfMissing)
import           System.FilePath      ((<.>), (</>))

-- | A directory with the runtime, a .wasm for each module, lang3.mjs to load
-- them, and main.mjs, which a JS program can import, and node can run.
buildWasm :: FilePath -> (Map Label (Function Label), [Unit Label]) -> IO (Either ByteString ())
buildWasm dir (runtime, units) =
    case emitWasm runtime units of
        Left err -> pure (Left err)
        Right (rt, mods) -> do
            lib <- runtimeDir
            createDirectoryIfMissing True dir
            BL.writeFile (dir </> "runtime.wasm") rt
            mapM_ (\(m, wasm) -> BL.writeFile (dir </> file m) wasm) mods
            copyFile (lib </> "lang3.mjs") (dir </> "lang3.mjs")
            writeFile (dir </> "main.mjs") (mainModule [ file m | (m, _) <- mods ])
            pure (Right ())
    where
    file m = C8.unpack (renderModuleName m) <.> "wasm"

-- | The modules, each after those it imports.
mainModule :: [FilePath] -> String
mainModule files = unlines
    [ "import { load, runIfMain } from \"./lang3.mjs\""
    , ""
    , "const program = ["
    , intercalate ",\n" (map url ("runtime.wasm" : files))
    , "]"
    , ""
    , "export async function main(host) {"
    , "    return (await load(program, host)).main()"
    , "}"
    , ""
    , "await runIfMain(import.meta.url, program)"
    ]
    where
    url f = "    new URL(" <> show f <> ", import.meta.url)"

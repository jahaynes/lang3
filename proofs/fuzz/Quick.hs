{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- | checkProgram, with the library checked just once.
module Quick (Lib, prepare, quick) where
import Core.Module
import Core.Position
import Loader
import Parse.LexAndParse (runModuleWithHeader)
import Rename (renameModule, writtenNames)
import TypeSystem.CheckProgram
import TypeSystem.Interface
import TypeSystem.Signatures
import Data.Bifunctor (first)
import Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import Data.List (nub)

data Lib = Lib [(ModuleName, (LoadedModule, Interface, Signatures, CheckedModule))]

prepare :: ByteString -> IO Lib
prepare src = loadSource [] src >>= \case
    Left e -> error (show e)
    Right ms -> either (error . show) (pure . Lib) (go [] [ m | m <- ms, lmName m /= mainModuleName ])
    where
    go acc [] = Right acc
    go acc (m : ms) = do { (i, s, c) <- one acc m; go (acc <> [(lmName m, (m, i, s, c))]) ms }

one :: [(ModuleName, (LoadedModule, Interface, Signatures, CheckedModule))] -> LoadedModule -> Either ByteString (Interface, Signatures, CheckedModule)
one lib m = do
    ((iface, sigs), c) <- checkModule [ (i, s) | n <- lmImports m, Just (_, i, s, _) <- [lookup n lib] ] m
    pure (iface, sigs, c)

quick :: Lib -> ByteString -> Either ByteString [CheckedModule]
quick (Lib lib) src = do
    (Header imps exps, md) <- first renderLocated (runModuleWithHeader src)
    let imports = unlocated (wholeModule preludeName) : map unlocated imps
        name (Located _ i) = importModule i
        scope = [ (i, ex (name i)) | i <- imports ]
        ex n = maybe (error "import") (\(m, _, _, _) -> lmExports m) (lookup n lib)
    (exports, md') <- first renderLocated (renameModule mainModuleName scope exps md)
    (_, _, c) <- one lib (LoadedModule mainModuleName (nub (map name imports)) exports md' (writtenNames mainModuleName scope md))
    pure ([ c' | (_, (_, _, _, c')) <- lib ] <> [c])

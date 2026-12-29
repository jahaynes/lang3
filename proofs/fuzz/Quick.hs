{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- | checkProgram, with the library checked just once.
module Quick (Lib, prepare, quick) where
import Core.Module
import Core.Position
import Loader
import Parse.LexAndParse (runModuleWithHeader)
import Rename (renameModule)
import Transform.Arenas
import TypeSystem.CheckProgram
import TypeSystem.InferModule (inferModuleWith)
import TypeSystem.Interface
import TypeSystem.Linear
import TypeSystem.Marks
import TypeSystem.Reach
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
one lib (LoadedModule name imports exports md) = do
    let named = [ x | n <- imports, Just x <- [lookup n lib] ]
        deps = [ i | (_, i, _, _) <- named ]
        known = foldMap (\(_, _, s, _) -> s) named
        named' :: Either (Located ByteString) a -> Either ByteString a
        named' = first renderLocated
    named' (checkMarks md)
    inferred <- named' (inferModuleWith (imported deps) md)
    let sigs = signaturesOf known md inferred <> known
    reached <- named' (checkReach sigs md inferred)
    (once, sigs') <- named' (checkLinear sigs inferred reached)
    let typed = withoutArenas once inferred
    iface <- interfaceOf name exports deps typed
    pure (iface, sigs', CheckedModule name imports deps iface typed)

quick :: Lib -> ByteString -> Either ByteString [CheckedModule]
quick (Lib lib) src = do
    (Header imps exps, md) <- first renderLocated (runModuleWithHeader src)
    let imports = unlocated (wholeModule preludeName) : map unlocated imps
        name (Located _ i) = importModule i
        ex n = maybe (error "import") (\(m, _, _, _) -> lmExports m) (lookup n lib)
    (exports, md') <- first renderLocated (renameModule mainModuleName [ (i, ex (name i)) | i <- imports ] exps md)
    (_, _, c) <- one lib (LoadedModule mainModuleName (nub (map name imports)) exports md')
    pure ([ c' | (_, (_, _, _, c')) <- lib ] <> [c])

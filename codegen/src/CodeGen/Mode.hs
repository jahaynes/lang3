module CodeGen.Mode ( Mode (..)
                    , arenasByHand
                    , countsUsed
                    ) where

import Core.Expression         (Expr (..), Term (..), patternVars)
import Core.FreeVars           (freeVars)
import Core.Module             (Fun (..), Module (..), arenaAt, arenaNew, moduleLabel, unqualifyOwn)
import Core.Position           (Declared (..), Located (..), Pos, renderLocated)
import Loader                  (LoadedModule (..))
import TypeSystem.CheckProgram (CheckedModule (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String.Interpolate (i)

-- | A debug build lets a program work arenas by hand: see arenasByHand. It
-- also counts what each arena gives out and gets back, for bytesThrough and
-- bytesPeak. That takes time at each free, so a release build doesn't, and they
-- give -1.
data Mode = Release | Debug
    deriving (Bounded, Enum, Eq, Show)

-- | The functions that need those counts.
counted :: [ByteString]
counted = ["Core.Allocator.bytesThrough", "Core.Allocator.bytesPeak"]

-- | A message for each use of them in a program, given why they don't work.
countsUsed :: ByteString -> [CheckedModule] -> [ByteString]
countsUsed why checked =
    [ let at = M.lookup (Function f) (getPositions (cmTyped c))
          message = [i|#{f} uses #{C8.takeWhileEnd (/= '.') g}, which gives -1 #{why}|]
      in [i|In #{moduleLabel (cmName c)}: #{unqualifyOwn (cmName c) (renderLocated (Located at message))}|]
    | c <- checked, Fun f e <- getFunDefns (cmTyped c), g <- counted, g `S.member` freeVars e ]

-- | An error for each use of what the syntax for arenas is made of, other than by
-- that syntax. To the checks they're only functions of an Int, so what's in an
-- arena that's freed by hand could still be used.
arenasByHand :: [LoadedModule] -> [ByteString]
arenasByHand mods =
    [ [i|In #{moduleLabel (lmName m)}: #{renderLocated (Located (Just at) message)}|]
    | m <- mods, Fun _ e <- getFunDefns (lmModule m), (at, f) <- byHand mempty e
    , let message = [i|#{C8.takeWhileEnd (/= '.') f} isn't checked, so it needs --debug. @tmp, on a line of its own, makes an allocator that is|] :: ByteString ]

-- | Given the arenas in scope that the syntax made.
byHand :: Set ByteString -> Expr Pos ByteString -> [(Pos, ByteString)]
byHand arenas = \case
    App _ (Term (Var _ f)) [Term (Var _ tmp), g] | f == arena arenaAt, tmp `S.member` arenas -> byHand arenas g
    Let [(_, tmp, App _ (Term (Var _ f)) xs)] body | f == arena arenaNew ->
        foldMap (byHand arenas) xs <> byHand (S.insert tmp arenas) body

    Term (Var at f) | f `elem` map arena [arenaNew, arenaAt, "arenaEnter", "arenaLeave", "arenaFree"] -> [(at, f)]
    Term _         -> []
    App _ f xs     -> foldMap (byHand arenas) (f : xs)
    Lam _ vs b     -> under vs b
    Let bs b       -> let vs = [ v | (_, v, _) <- bs ] in foldMap (under vs) ([ x | (_, _, x) <- bs ] <> [b])
    DataCon _ _ xs -> foldMap (byHand arenas) xs
    Case _ s alts  -> byHand arenas s <> foldMap (\(p, b) -> under (patternVars p) b) alts
    BinOp _ _ a b  -> byHand arenas a <> byHand arenas b
    where
    arena f = "Core.Allocator." <> f
    under vs = byHand (arenas S.\\ S.fromList vs)

module Transform.Opens ( settleOpens ) where

import Core.Expression
import Core.Module            (Fun (..), Module (..))
import TypeSystem.CheckProgram (CheckedModule (..))
import TypeSystem.Class       (TypeOf (..))
import TypeSystem.Common      (Subst (..), substituteType)
import TypeSystem.Holds       (holdsOf, isLinear)
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import qualified Data.Set as S

-- | An open only frees what's linear. A function that opens a List (once a) is
-- checked as if that's linear, but whether it is depends on what a is, which is
-- known once it's specialised. If it isn't, as with a List Int, others could have
-- the same cells, so it only looks.
settleOpens :: [CheckedModule] -> Module (Expr (MType ByteString) ByteString) ByteString -> Module (Expr (MType ByteString) ByteString) ByteString
settleOpens checked md = md { getFunDefns = [ Fun f (go e) | Fun f e <- getFunDefns md ] }
    where
    datas = [ d | c <- checked, d <- getDataDefns (cmTyped c) ]
    holds = holdsOf (S.fromList (concatMap (getLinear . cmTyped) checked))
                    (M.fromList [ (t, (vs, concat [ fs | DCon _ fs <- dcs ])) | DataDefn t vs dcs <- datas ])
    cons  = M.fromList [ (c, (vs, fs)) | DataDefn _ vs dcs <- datas, DCon c fs <- dcs ]

    go = \case
        Term t         -> Term t
        App n f xs     -> App n (go f) (map go xs)
        Lam n vs b     -> Lam n vs (go b)
        Let bs b       -> Let [ (n, v, go x) | (n, v, x) <- bs ] (go b)
        DataCon n c xs -> DataCon n c (map go xs)
        Case n s alts  -> Case n (go s) [ (settled (asType (typeOf s)) p, go b) | (p, b) <- alts ]
        BinOp n op a b -> BinOp n op (go a) (go b)

    settled t = \case
        POpen c ps | isLinear holds S.empty t -> POpen c (fields t c ps)
                   | otherwise                -> PDataCon c (fields t c ps)
        PDataCon c ps                         -> PDataCon c (fields t c ps)
        p                                     -> p

    fields t c ps = case (M.lookup c cons, splitTyCon t) of
        (Just (vs, fs), Just (_, args)) -> zipWith settled (map (substituteType (Subst (M.fromList (zip vs args)))) fs) ps
        _                               -> ps

    asType = \case
        MTyCon c    -> TyCon c
        MTyArr ps r -> TyArr (map asType ps) mempty (asType r)
        MTyApp f x  -> TyApp (asType f) (asType x)

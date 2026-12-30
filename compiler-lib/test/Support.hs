module Support ( checkMain
               , positioned
               , unpositioned
               ) where

import Core.Expression         (Expr (..), Term (..), traversePatternCons)
import Core.Module             (Fun (..), Module (..), TypeSig (..), mainModuleName, mapBodies, qualify)
import Core.Position           (Pos (..))
import Loader                  (fromDisk, libraryDir, loadModule)
import TypeSystem.CheckProgram (CheckedModule (..), checkProgram)
import TypeSystem.Common       (mapExprType)
import TypeSystem.Types        (DCon (..), DataDefn (..), Type (..))

import           Data.ByteString        (ByteString)
import qualified Data.ByteString as BS
import           Data.Functor.Identity  (runIdentity)
import qualified Data.Map.Strict as M

-- | Type-checks a module as Main, in a program with the prelude, and gives
-- Main's typed module with its own names unqualified.
checkMain :: Module (Expr () ByteString) ByteString
          -> IO (Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString))
checkMain md = do
    lib    <- libraryDir
    loaded <- loadModule (fromDisk [lib]) [] (positioned md)
    pure $ do
        checked <- checkProgram =<< loaded
        case [ cmTyped c | c <- checked, cmName c == mainModuleName ] of
            typed : _ -> Right (unqualifyMain typed)
            []        -> Left "no Main module"

positioned :: Module (Expr t s) s -> Module (Expr Pos s) s
positioned = mapBodies (mapExprType (const (Pos 1 1)))

unpositioned :: Module (Expr t s) s -> Module (Expr () s) s
unpositioned = mapBodies (mapExprType (const ()))

unqualifyMain :: Module (Expr (Type ByteString) ByteString) ByteString
              -> Module (Expr (Type ByteString) ByteString) ByteString
unqualifyMain md =
    md { getDataDefns = [ DataDefn (u t) vs [ DCon (u c) (map ty fs) | DCon c fs <- dcs ]
                        | DataDefn t vs dcs <- getDataDefns md ]
       , getTypeSigs  = [ TypeSig (u f) ctx (ty t) | TypeSig f ctx t <- getTypeSigs md ]
       , getFunDefns  = [ Fun (u f) (expr e) | Fun f e <- getFunDefns md ]
       , getContexts  = M.mapKeys u (getContexts md) }
    where
    prefix = qualify mainModuleName ""

    u n = maybe n id (BS.stripPrefix prefix n)

    ty = \case
        TyVar v      -> TyVar (u v)
        TyCon c      -> TyCon (u c)
        TyArr ps e r -> TyArr (map ty ps) e (ty r)
        TyApp f x    -> TyApp (ty f) (ty x)
        TyEff e      -> TyEff e
        TyNoSlot t   -> TyNoSlot (ty t)
        TyMark m t   -> TyMark m (ty t)
        TyKind k t   -> TyKind (ty k) (u t)

    expr = \case
        Term tm        -> Term (term tm)
        App t f xs     -> App (ty t) (expr f) (map expr xs)
        Lam t vs body  -> Lam (ty t) vs (expr body)
        Let bs body    -> Let [ (ty t, n, expr e) | (t, n, e) <- bs ] (expr body)
        DataCon t c xs -> DataCon (ty t) (u c) (map expr xs)
        Case t s alts  -> Case (ty t) (expr s) [ (runIdentity (traversePatternCons (pure . u) p), expr e) | (p, e) <- alts ]
        BinOp t op a b -> BinOp (ty t) op (expr a) (expr b)

    term = \case
        Var t v     -> Var (ty t) (u v)
        LitInt n    -> LitInt n
        LitWord n   -> LitWord n
        LitString s -> LitString s

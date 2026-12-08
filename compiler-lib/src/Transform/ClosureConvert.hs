module Transform.ClosureConvert ( CCExpr (..)
                                , closureConvert
                                ) where

import Core.Expression (Expr (..), Op, Pattern, Term (..), patternVars)
import Core.FreeVars   (FVExpr (..), FVNode (..), annotate)
import Core.Module     (Fun (..), Module (..))
import Transform.Class
import TypeSystem.Class (TypeOf (..))

import           Control.Monad.Trans.Reader (ReaderT, ask, local, runReaderT)
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict as M
import           Data.Set                   (Set, (\\))
import qualified Data.Set as S

data Binding
    = Global
    | Lifted
    | Local
        deriving (Eq, Show)

newtype Scope s
    = Scope (Map s Binding)

data CCExpr t s
    = CCTerm !(Term t s)
    | CCApp !t !(CCExpr t s) ![CCExpr t s]
    | CCClosure !t !(Set s) ![s] !(CCExpr t s)
    | CCLet ![(t, s, CCExpr t s)] !(CCExpr t s)
    | CCDataCon !t !s ![CCExpr t s]
    | CCCase !t !(CCExpr t s) ![(Pattern s, CCExpr t s)]
    | CCBinOp !t !Op !(CCExpr t s) !(CCExpr t s)
        deriving (Eq, Show)

closureConvert :: (ClosureConvert a, Monad m, Ord s)
               => Module (Expr t s) s
               -> m (Module (a t s) s)
closureConvert md = do

    let funDefs  = getFunDefns md
        funNames = map (\(Fun n _) -> n) funDefs
        scope    = Scope (M.fromList (zip funNames (repeat Global)))

    funDefs' <- runReaderT (traverse ccFun funDefs) scope

    pure md { getFunDefns = funDefs' }

ccFun :: (ClosureConvert a, Monad m, Ord s)
      => Fun (Expr t s) s
      -> ReaderT (Scope s) m (Fun (a t s) s)
ccFun (Fun n e) = Fun n <$> ccExpr (annotate e)

ccExpr :: (ClosureConvert a, Monad m, Ord s)
       => FVExpr t s
       -> ReaderT (Scope s) m (a t s)
ccExpr (FVExpr fvs expr) =

    case expr of

        FVTerm t ->
            pure $ term t

        FVApp ty f xs ->
            app ty <$> ccExpr f
                   <*> traverse ccExpr xs

        FVLam ty ps b -> do
            scope <- ask
            let env = captures scope fvs
            closure ty env ps <$> binding Local ps (ccExpr b)

        FVLet bs body -> do
            scope <- ask
            let names   = map bindName bs
                rhsFree = foldMap (exprFreeVars . bindExpr) bs \\ S.fromList names
                bd | all (isLam . bindExpr) bs
                   , S.null (captures scope rhsFree) = Lifted
                   | otherwise                       = Local
            binding bd names $
                lett <$> traverse (\(t, n, e) -> (\e' -> (t, n, e')) <$> ccExpr e) bs
                     <*> ccExpr body

        FVDataCon ty c xs ->
            dataCon ty c <$> traverse ccExpr xs

        FVCase ty scrut alts ->
            caseOf ty <$> ccExpr scrut
                      <*> traverse ccAlt alts

        FVBinOp ty op a b ->
            binOp ty op <$> ccExpr a
                        <*> ccExpr b

    where
    ccAlt (pat, body) =
        (,) pat <$> binding Local (patternVars pat) (ccExpr body)

    isLam :: FVExpr t s -> Bool
    isLam (FVExpr _ FVLam{}) = True
    isLam _                  = False

    captures :: Ord s => Scope s -> Set s -> Set s
    captures (Scope scope) = S.filter (\v -> M.lookup v scope == Just Local)

binding :: (Monad m, Ord s)
        => Binding
        -> [s]
        -> ReaderT (Scope s) m r
        -> ReaderT (Scope s) m r
binding bd ns = local f
    where
    f (Scope scope) = Scope (foldr (\n -> M.insert n bd) scope ns)

bindName :: (t, s, e) -> s
bindName (_, n, _) = n

bindExpr :: (t, s, e) -> e
bindExpr (_, _, e) = e

class (App a, BinOp a, Case a, Closure a, CTerm a, DataCon a, Let a)
    => ClosureConvert a

instance ClosureConvert CCExpr

instance TypeOf CCExpr where
    typeOf = \case
        CCTerm a          -> typeOf a
        CCApp t _ _       -> t
        CCClosure t _ _ _ -> t
        CCLet _ body      -> typeOf body
        CCDataCon t _ _   -> t
        CCCase t _ _      -> t
        CCBinOp t _ _ _   -> t

instance App CCExpr where
    app = CCApp

instance BinOp CCExpr where
    binOp = CCBinOp

instance Case CCExpr where
    caseOf = CCCase

instance Closure CCExpr where
    closure = CCClosure

instance CTerm CCExpr where
    term = CCTerm

instance DataCon CCExpr where
    dataCon = CCDataCon

instance Let CCExpr where
    lett = CCLet

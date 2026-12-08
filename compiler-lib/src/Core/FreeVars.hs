module Core.FreeVars ( FVExpr (..)
                     , FVNode (..)
                     , annotate
                     , freeVars
                     ) where

import Core.Expression (Expr (..), Op, Pattern, Term (..), patternVars)

import           Data.Set (Set, (\\))
import qualified Data.Set as S

freeVars :: Ord s => Expr t s -> Set s
freeVars = exprFreeVars . annotate

data FVExpr t s
    = FVExpr { exprFreeVars :: !(Set s)
             , _fvNode      :: !(FVNode t s)
             }

data FVNode t s
    = FVTerm !(Term t s)
    | FVApp !t !(FVExpr t s) ![FVExpr t s]
    | FVLam !t ![s] !(FVExpr t s)
    | FVLet ![(t, s, FVExpr t s)] !(FVExpr t s)
    | FVDataCon !t !s ![FVExpr t s]
    | FVCase !t !(FVExpr t s) ![(Pattern s, FVExpr t s)]
    | FVBinOp !t !Op !(FVExpr t s) !(FVExpr t s)

annotate :: Ord s => Expr t s -> FVExpr t s
annotate = \case

    Term t ->
        FVExpr (termVars t) (FVTerm t)

    App ty f xs ->
        let f'  = annotate f
            xs' = map annotate xs
        in FVExpr (S.unions (exprFreeVars f' : map exprFreeVars xs'))
                  (FVApp ty f' xs')

    Lam ty ps b ->
        let b' = annotate b
        in FVExpr (exprFreeVars b' \\ S.fromList ps)
                  (FVLam ty ps b')

    Let bs body ->
        let bs'   = [ (t, n, annotate e) | (t, n, e) <- bs ]
            body' = annotate body
        in FVExpr ((exprFreeVars body' <> foldMap (\(_, _, e) -> exprFreeVars e) bs')
                       \\ S.fromList [ n | (_, n, _) <- bs' ])
                  (FVLet bs' body')

    DataCon ty c xs ->
        let xs' = map annotate xs
        in FVExpr (S.unions (map exprFreeVars xs'))
                  (FVDataCon ty c xs')

    Case ty scrut alts ->
        let scrut' = annotate scrut
            alts'  = map (\(p, b) -> (p, annotate b)) alts
        in FVExpr (S.unions (exprFreeVars scrut'
                                : [ exprFreeVars b \\ S.fromList (patternVars p)
                                  | (p, b) <- alts' ]))
                  (FVCase ty scrut' alts')

    BinOp ty op a b ->
        let a' = annotate a
            b' = annotate b
        in FVExpr (exprFreeVars a' <> exprFreeVars b')
                  (FVBinOp ty op a' b')

    where
    termVars (Var _ s) = S.singleton s
    termVars _         = S.empty

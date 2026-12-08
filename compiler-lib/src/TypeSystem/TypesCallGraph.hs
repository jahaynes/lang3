module TypeSystem.TypesCallGraph ( buildModuleGraph ) where

import Core.Expression     (Expr)
import Core.FreeVars       (freeVars)
import Core.Module         (Fun (..), Module (..))
import TypeSystem.CallGraph

import qualified Data.Map.Strict as M
import qualified Data.Set as S

-- | Which top-level functions each top-level function refers to (not
-- counting itself). References to anything else -- locals, or names that
-- aren't bound at all -- are left out: those are inference's business.
buildModuleGraph :: Ord s => Module (Expr t s) s -> CallGraph s
buildModuleGraph md =
    CallGraph $ M.fromList [ (n, S.delete n (freeVars e) `S.intersection` globals)
                           | Fun n e <- funs ]
    where
    funs    = getFunDefns md
    globals = S.fromList [ n | Fun n _ <- funs ]

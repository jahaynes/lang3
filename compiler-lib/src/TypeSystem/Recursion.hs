module TypeSystem.Recursion ( checkRecursion ) where

import Core.Expression             (Expr, Term (..), traverseScoped)
import Core.Module                 (Fun (..), Module (..))
import TypeSystem.CallGraph        (createPlan)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Common           (matchInstantiation)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.Types            (Type (..), renderName, renderType)
import TypeSystem.TypesCallGraph   (buildModuleGraph)

import           Data.Functor.Const      (Const (..))
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

-- | Rejects polymorphic recursion, which Specialise can't finish on. Within
-- a cycle of the call graph, every call to a function in the cycle may only
-- instantiate the callee's type variables with the caller's own type
-- variables or with closed types, never with a type built around a type
-- variable, like List a.
checkRecursion :: (IsString s, Ord s, Show s) => Module (Expr (Type s) s) s -> Either s ()
checkRecursion md =
    sequence_ [ checkCall caller callee t
              | grp <- createPlan (buildModuleGraph md)
              , caller <- S.toList grp
              , (callee, t) <- uses (funs M.! caller)
              , callee `S.member` grp ]

    where
    funs = M.fromList [ (n, e) | Fun n e <- getFunDefns md ]

    checkCall caller callee t = do
        let generalised = typeOf (funs M.! callee)
        images <- matchInstantiation (freeInType generalised) generalised t
        case filter grows (M.elems images) of
            [] -> pure ()
            _  -> Left $ fromString [iii|
                      #{renderName caller} calls #{describe caller callee} at type
                      #{renderType t}, which is larger than #{renderType generalised}:
                      polymorphic recursion is not supported
                  |]

    grows = \case
        TyVar _ -> False
        image   -> not (S.null (freeInType image))

    describe caller callee
        | caller == callee = "itself"
        | otherwise        = renderName callee

uses :: Ord s => Expr t s -> [(s, t)]
uses = getConst . traverseScoped var (const (Const [])) S.empty
    where
    var bound = \case
        Var t x | x `S.notMember` bound -> Const [(x, t)]
        _                               -> Const []

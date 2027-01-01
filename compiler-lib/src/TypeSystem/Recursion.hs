module TypeSystem.Recursion ( checkRecursion ) where

import Core.Expression             (Expr, Term (..), traverseScoped)
import Core.Module                 (Fun (..), InstanceDefn (..), Module (..))
import Core.Position               (Declared (..), Located, locateDeclared, unlocated)
import TypeSystem.CallGraph        (CallGraph (..), createPlan)
import TypeSystem.Class            (TypeOf (..))
import TypeSystem.Classes          (ClassEnv (..), ClassInfo (..), InstanceInfo (..), findMethod, withoutMemory,
                                    reduceTracing, renderPred, substitutePred, withSupers)
import TypeSystem.Common           (Subst (..), matchInstantiation)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.InferExpression  (Env)
import TypeSystem.Types            (Polytype (..), Pred (..), Type (..), renderName, renderType, splitTyCon)

import           Data.Bifunctor          (first)
import           Data.Functor.Const      (Const (..))
import           Data.List               (stripPrefix)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

-- | A call, and the types it instantiates the callee's type variables with.
data Call s =
    Call { callee   :: !s
         , images   :: ![Type s]
         , describe :: s -> String  -- ^ the error, given the caller
         }

-- | Rejects polymorphic recursion, which Specialise can't finish on. Within
-- a cycle of the call graph, every call to a function in the cycle may only
-- instantiate the callee's type variables with the caller's own type
-- variables or with closed types, never with a type built around a type
-- variable, like List a.
--
-- A use of a method, or of a function with a context, also calls every
-- instance its class constraints reduce through, with the instance's type
-- variables instantiated by the head's arguments there. A definition only
-- reaches another module's instances through the constraints on its own
-- type variables, so a cycle through one, back into this module, shows up
-- here as a constraint reduced through it. A method's type variables other
-- than its class's are instantiated by the use itself.
checkRecursion :: (IsString s, Ord s, Show s) => ClassEnv s -> Env s -> Module (Expr (Type s) s) s -> Either (Located s) ()
checkRecursion ce env md = do

    calls <- M.fromList <$> traverse (\(Fun n e) -> at n ((,) n . concat <$> traverse use (uses e))) (getFunDefns md)

    let graph = CallGraph (M.map (S.fromList . map callee) calls)

    sequence_ [ at caller (check caller c)
              | grp <- createPlan graph
              , caller <- S.toList grp
              , c <- calls M.! caller
              , callee c `S.member` grp ]

    where
    at = locateDeclared (getPositions md) . Function

    check caller c =
        case filter grows (images c) of
            [] -> pure ()
            _  -> Left $ fromString [iii|#{describe c caller}: polymorphic recursion is not supported|]

    grows = \case
        TyVar _ -> False
        image   -> not (S.null (freeInType image))

    use (x, t) =
        case (findMethod ce x, M.lookup x env) of
            (Just (c, ci, mt), _) -> do
                is <- first unlocated (matchInstantiation (freeInType mt) mt t)
                let arg    = M.findWithDefault (TyVar (ciVar ci)) (ciVar ci) is
                    direct = [ Call f (M.elems (M.delete (ciVar ci) is)) $ \caller -> [iii|
                                   #{describeFun caller} calls #{renderName x} at type
                                   #{renderType t}, which is larger than its own
                               |]
                             | Just (k, _) <- [splitTyCon arg]
                             , Just ii     <- [M.lookup (c, k) (ceInstances ce)]
                             , Just f      <- [M.lookup x (iiMethods ii)] ]
                (direct <>) <$> viaInstances [Pred c arg]
            (_, Just (Forall vs ps gt)) -> do
                is <- first unlocated (matchInstantiation (S.fromList vs) gt t)
                let ownType = maybe gt typeOf (M.lookup x funs)
                    direct  = Call x (M.elems is) $ \caller -> [iii|
                                  #{describeFun caller} calls #{callName caller x} at type
                                  #{renderType t}, which is larger than #{renderType ownType}
                              |]
                (direct :) <$> viaInstances (map (substitutePred (Subst is)) (withoutMemory ps))
            _ -> pure []

    viaInstances ps = do
        traces <- first unlocated (traverse (fmap snd . reduceTracing ce) (withSupers ce ps))
        pure [ Call f args $ \caller -> case M.lookup caller instanceOf of
                 -- The compiler wrote that one, so it's the type that has to be changed.
                 Just (Pred "Copy" t) -> [iii|
                   #{renderType (ofEitherKind t)} has #{renderType (ofEitherKind (applied k args))} inside it,
                   and so itself at ever larger types
                 |]
                 _ -> [iii|
                   #{describeFun caller} needs #{renderPred (Pred c (applied k args))}, so
                   instance #{renderPred (Pred c (applied k (map TyVar (iiVars ii))))} is used
                   at a larger type
               |]
             | ((c, k), args) <- concat traces
             , Just ii <- [M.lookup (c, k) (ceInstances ce)]
             , f <- M.elems (iiMethods ii) ]

    ofEitherKind = \case
        TyKind _ c -> TyCon c
        TyCon c    -> TyCon (maybe c fromString (stripPrefix "linear " (renderName c)))
        TyApp f x  -> TyApp (ofEitherKind f) (ofEitherKind x)
        t          -> t

    applied k = foldl TyApp (TyCon k)

    funs = M.fromList [ (n, e) | Fun n e <- getFunDefns md ]

    instanceOf = M.fromList [ (f, Pred c t) | InstanceDefn _ c t ms <- getInstances md, (_, f) <- ms ]

    describeFun f = maybe (renderName f) (\p -> "instance " ++ renderPred p) (M.lookup f instanceOf)

    callName caller x
        | caller == x = "itself"
        | otherwise   = describeFun x

uses :: Ord s => Expr t s -> [(s, t)]
uses = getConst . traverseScoped var (\_ _ -> Const []) S.empty
    where
    var bound = \case
        Var t x | x `S.notMember` bound -> Const [(x, t)]
        _                               -> Const []

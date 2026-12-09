module TypeSystem.Classes ( ClassEnv (..)
                          , ClassInfo (..)
                          , InstanceInfo (..)
                          , classEnvOf
                          , findMethod
                          , methodScheme
                          , reduce
                          , reduceAll
                          , reduceTracing
                          , renderPred
                          , resolveMethod
                          , substitutePred
                          ) where

import Core.Module                 (ClassDefn (..), InstanceDefn (..), Module (..))
import TypeSystem.Common           (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.Types            (ArrowStyle (..), Polytype (..), Pred (..), Type (..), layoutTypeAt,
                                    renderName, splitTyCon)

import           Data.Containers.ListUtils (nubOrd)
import           Data.Map.Strict           (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                (listToMaybe)
import           Data.String               (IsString, fromString)
import           Data.String.Interpolate   (iii)

-- | A class's type variable, and its methods' types, which mention it.
data ClassInfo s =
    ClassInfo { ciVar     :: !s
              , ciMethods :: !(Map s (Type s))
              } deriving (Eq, Show)

-- | An instance's head's type variables, its context, and the function
-- defining each method.
data InstanceInfo s =
    InstanceInfo { iiVars    :: ![s]
                 , iiContext :: ![Pred s]
                 , iiMethods :: !(Map s s)
                 } deriving (Eq, Show)

-- | The classes, and the instances by class and head constructor.
data ClassEnv s =
    ClassEnv { ceClasses   :: !(Map s (ClassInfo s))
             , ceInstances :: !(Map (s, s) (InstanceInfo s))
             } deriving (Eq, Show)

instance Ord s => Semigroup (ClassEnv s) where
    ClassEnv c i <> ClassEnv c' i' = ClassEnv (c <> c') (i <> i')

instance Ord s => Monoid (ClassEnv s) where
    mempty = ClassEnv mempty mempty

-- | A module's own classes and instances, whose heads have been checked.
classEnvOf :: Ord s => Module a s -> ClassEnv s
classEnvOf md =
    ClassEnv (M.fromList [ (c, ClassInfo v (M.fromList ms)) | ClassDefn c v ms <- getClasses md ])
             (M.fromList [ ((c, k), InstanceInfo [ v | TyVar v <- args ] ctx (M.fromList ms))
                         | InstanceDefn ctx c t ms <- getInstances md
                         , Just (k, args) <- [splitTyCon t] ])

methodScheme :: Ord s => s -> ClassInfo s -> Type s -> Polytype s
methodScheme c ci t = Forall (typeVarsInOrder t) [Pred c (TyVar (ciVar ci))] t

-- | A method's class, that class, and the method's type.
findMethod :: Ord s => ClassEnv s -> s -> Maybe (s, ClassInfo s, Type s)
findMethod ce m =
    listToMaybe [ (c, ci, t) | (c, ci) <- M.toList (ceClasses ce), Just t <- [M.lookup m (ciMethods ci)] ]

-- | The function a method use resolves to, at a type whose class argument
-- has a constructor head. Nothing if the name isn't a method.
resolveMethod :: (IsString s, Ord s, Show s) => ClassEnv s -> s -> Type s -> Maybe (Either s s)
resolveMethod ce m t = do
    (c, ci, mt) <- findMethod ce m
    pure $ do
        images <- matchInstantiation (freeInType mt) mt t
        let arg = M.findWithDefault (TyVar (ciVar ci)) (ciVar ci) images
        case splitTyCon arg >>= \(k, _) -> M.lookup (c, k) (ceInstances ce) of
            Just ii | Just f <- M.lookup m (iiMethods ii) -> Right f
            _ -> Left $ fromString [iii|no instance for #{renderPred (Pred c arg)}, using #{renderName m}|]

-- | Reduce a predicate through the instances until only predicates on type
-- variables are left. Also returns each instance used, with the types its
-- head's variables were given.
reduceTracing :: (IsString s, Ord s, Show s) => ClassEnv s -> Pred s -> Either s ([Pred s], [((s, s), [Type s])])
reduceTracing ce = go
    where
    go p@(Pred c t) = case t of
        TyVar _ -> pure ([p], [])
        _ | Just (k, args) <- splitTyCon t
          , Just ii        <- M.lookup (c, k) (ceInstances ce) -> do
                let su = Subst (M.fromList (zip (iiVars ii) args))
                rs <- traverse (go . substitutePred su) (iiContext ii)
                pure (concatMap fst rs, ((c, k), args) : concatMap snd rs)
          | otherwise ->
                Left $ fromString [iii|no instance for #{renderPred p}|]

reduce :: (IsString s, Ord s, Show s) => ClassEnv s -> Pred s -> Either s [Pred s]
reduce ce = fmap fst . reduceTracing ce

reduceAll :: (IsString s, Ord s, Show s) => ClassEnv s -> [Pred s] -> Either s [Pred s]
reduceAll ce = fmap (nubOrd . concat) . traverse (reduce ce)

substitutePred :: Ord s => Subst s -> Pred s -> Pred s
substitutePred su (Pred c t) = Pred c (substituteType su t)

-- | As in an error message: Show (List a).
renderPred :: Show s => Pred s -> String
renderPred (Pred c t) = renderName c ++ " " ++ layoutTypeAt Tupled 2 renderName t

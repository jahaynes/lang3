module TypeSystem.Classes ( ClassEnv (..)
                          , ClassInfo (..)
                          , InstanceInfo (..)
                          , classEnvOf
                          , findMethod
                          , headVars
                          , methodScheme
                          , methodsOf
                          , reduce
                          , reduceOrMissing
                          , reduceTracing
                          , renderPred
                          , resolveMethod
                          , substitutePred
                          , withoutMemory
                          , superclassesOf
                          , withSupers
                          ) where

import Core.Module                 (ClassDefn (..), InstanceDefn (..), Module (..), TypeSig (..))
import TypeSystem.Common           (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.Types            (Effect (..), Polytype (..), Pred (..), Type (..), isMemoryClass, layoutTypeAt,
                                    renderName, splitTyCon)

import           Data.Containers.ListUtils (nubOrd)
import           Data.Map.Strict           (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                (listToMaybe)
import qualified Data.Set as S
import           Data.String               (IsString, fromString)
import           Data.String.Interpolate   (iii)

-- | A class's superclasses, its type variable, and its methods' types,
-- which mention it, with what each asks of its other variables.
data ClassInfo s =
    ClassInfo { ciSupers  :: ![s]
              , ciVar     :: !s
              , ciMethods :: !(Map s ([Pred s], Type s))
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
classEnvOf :: (IsString s, Ord s, Show s) => Module a s -> ClassEnv s
classEnvOf md =
    ClassEnv (M.fromList [ (c, ClassInfo [ s | Pred s _ <- withoutMemory ctx ] v (methodsOf ms))
                         | ClassDefn ctx c v ms <- getClasses md ])
             (M.fromList [ ((c, k), InstanceInfo (headVars args) (withoutMemory ctx) (M.fromList ms))
                         | InstanceDefn ctx c t ms <- getInstances md
                         , Just (k, args) <- [splitTyCon t] ])

-- | Without Any and Drop, which have no instances: see 'isMemoryClass'.
withoutMemory :: (IsString s, Eq s) => [Pred s] -> [Pred s]
withoutMemory ps = [ p | p@(Pred c _) <- ps, not (isMemoryClass c) ]

-- | The variables an instance's head applies its type to, in order, so that
-- they line up with a use's arguments.
headVars :: [Type s] -> [s]
headVars = concatMap $ \case
    TyVar v -> [v]
    TyEff e -> S.toList (effectVars e)
    _       -> []

methodsOf :: Ord s => [TypeSig s] -> Map s ([Pred s], Type s)
methodsOf ms = M.fromList [ (m, (ctx, t)) | TypeSig m ctx t <- ms ]

methodScheme :: Ord s => s -> ClassInfo s -> ([Pred s], Type s) -> Polytype s
methodScheme c ci (ctx, t) = Forall (typeVarsInOrder t) (Pred c (TyVar (ciVar ci)) : ctx) t

-- | A method's class, that class, and the method's type.
findMethod :: Ord s => ClassEnv s -> s -> Maybe (s, ClassInfo s, Type s)
findMethod ce m =
    listToMaybe [ (c, ci, t) | (c, ci) <- M.toList (ceClasses ce), Just (_, t) <- [M.lookup m (ciMethods ci)] ]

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

-- | A class's superclasses, and theirs, and so on.
superclassesOf :: Ord s => ClassEnv s -> s -> [s]
superclassesOf ce = go []
    where
    go seen c = foldl visit seen (maybe [] ciSupers (M.lookup c (ceClasses ce)))
    visit seen s
        | s `elem` seen = seen
        | otherwise     = go (seen <> [s]) s

-- | Predicates, and every predicate their superclasses imply.
withSupers :: Ord s => ClassEnv s -> [Pred s] -> [Pred s]
withSupers ce ps = nubOrd (ps <> [ Pred s t | Pred c t <- ps, s <- superclassesOf ce c ])

-- | Reduce a predicate through the instances until only predicates on type
-- variables are left. Also returns each instance used, with the types its
-- head's variables were given. A use of an instance can use its context's
-- superclasses' instances too, so those are traced as well.
reduceTracing :: (IsString s, Ord s, Show s) => ClassEnv s -> Pred s -> Either s ([Pred s], [((s, s), [Type s])])
reduceTracing ce = reduceWith ce (withSupers ce)

reduce :: (IsString s, Ord s, Show s) => ClassEnv s -> Pred s -> Either s [Pred s]
reduce ce = fmap fst . reduceWith ce id

-- | Reduce, or give the predicate there's no instance for.
reduceOrMissing :: (IsString s, Ord s, Show s) => ClassEnv s -> Pred s -> Either (Pred s) [Pred s]
reduceOrMissing ce = fmap fst . reduceFrom ce id

reduceWith :: (IsString s, Ord s, Show s) => ClassEnv s
                                          -> ([Pred s] -> [Pred s])
                                          -> Pred s
                                          -> Either s ([Pred s], [((s, s), [Type s])])
reduceWith ce expand = either (\p -> Left (fromString [iii|no instance for #{renderPred p}|])) Right
                     . reduceFrom ce expand

reduceFrom :: (IsString s, Ord s, Show s) => ClassEnv s
                    -> ([Pred s] -> [Pred s])
                    -> Pred s
                    -> Either (Pred s) ([Pred s], [((s, s), [Type s])])
reduceFrom ce expand = go
    where
    go p@(Pred c t) = case t of
        TyVar _ -> pure ([p], [])
        _ | Just (k, args) <- splitTyCon t
          , Just ii        <- M.lookup (c, k) (ceInstances ce) -> do
                let su = Subst (M.fromList (zip (iiVars ii) args))
                rs <- traverse go (expand (map (substitutePred su) (iiContext ii)))
                pure (concatMap fst rs, ((c, k), args) : concatMap snd rs)
          | otherwise -> Left p

substitutePred :: Ord s => Subst s -> Pred s -> Pred s
substitutePred su (Pred c t) = Pred c (substituteType su t)

-- | As in an error message: Show (List a).
renderPred :: Show s => Pred s -> String
renderPred (Pred c t) = renderName c ++ " " ++ layoutTypeAt 2 renderName t

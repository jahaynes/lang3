module TypeSystem.ConstraintSolver ( Constraint (..)
                                   , compose
                                   , freeInType
                                   , ordinary
                                   , settleKinds
                                   , solveGroup
                                   , unifies
                                   ) where

import Core.Position      (Located (..))
import TypeSystem.Common  (Subst (..), substituteEffect, substituteType)
import TypeSystem.Effects (Within (..))
import TypeSystem.Types

import           Control.Monad           (foldM)
import           Data.Bifunctor          (first)
import           Data.Map                (Map)
import qualified Data.Map as M
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

data Constraint s
    = Equal (Type s) (Type s)
      -- | A call whose head's arity may not be known yet: a description of
      -- the head (for errors), the head's type, the arguments' types, the
      -- effects allowed where the call is, and the call's own type. See
      -- 'solveGroup'.
    | AppC String (Type s) [Type s] (Effect s) (Type s)
    | Allow (Within s)
      -- | A type arithmetic is done on: Word, or otherwise Int.
    | Arithmetic (Type s)
      -- | A class constraint, and the variable whose use needs it, solved
      -- after the group's types are: see 'TypeSystem.InferModule'.
    | Has s (Pred s)
      -- | What's used, and the type its scheme has there: the effects it says
      -- are kept in a type have to be ones it can keep. See 'TypeSystem.Slots'.
    | Keeps s (Type s)
      -- | A hole, and what's in scope there, reported once the group's types
      -- are solved.
    | Hole (Map s (Polytype s)) (Type s)
        deriving (Eq, Show)

-- | Solve a binding group's constraints.
--
-- Arity is never guessed: a call can only be typed once its head's arity
-- is known, since with n arguments to a head of arity m it's a partial
-- application (n < m: the call's type is an arrow over the rest), a full
-- one (n == m), or an error (n > m: over-application, rejected even if the
-- head's result is itself a function). So all the equalities are unified
-- first, and then each call whose head is now known to be an arrow is
-- resolved, its own equalities unified in turn -- which can fix another
-- call's head -- until nothing changes. A call whose head is still a
-- metavariable then is ambiguous, and rejected: nothing says how many
-- arguments it takes.
--
-- Arithmetic is on Ints unless something says it's on Words, which is only
-- known once the calls are resolved.
--
-- Resolving a call only removes it and never adds one, so this terminates,
-- and the answer doesn't depend on the order of the calls.
--
-- Every arrow here has one effect variable for its effect, as has every
-- effect that's a type's argument, so unifying two only makes their
-- variables the same. What the variables stand for
-- is left to 'TypeSystem.Effects.solveEffects', which needs the constraints
-- returned: a full call's effect must be allowed where the call is.
solveGroup :: (IsString s, Show s, Ord s) => [Located (Constraint s)] -> Either (Located s) (Subst s, [Located (Within s)])
solveGroup cs = do
    su <- unifyAll (Subst mempty) [ Located pos (a, b) | Located pos (Equal a b) <- cs ]
    (su1, done, stuck) <- loop su [] [ (pos, o, h, as, e, r) | Located pos (AppC o h as e r) <- cs ]
    su2                <- foldM defaultToInt su1 [ Located pos t | Located pos (Arithmetic t) <- cs ]
    (su3, calls, left) <- loop su2 done stuck
    mapM_ ambiguous (take 1 left)
    pure ( su3
         , [ Located pos (Within why (substituteEffect su3 e) (substituteEffect su3 limit))
           | Located pos (Within why e limit) <- [ Located pos w | Located pos (Allow w) <- cs ] <> calls ] )

    where
    loop su done pending = do
        (su', stuck, calls) <- resolveAll su pending
        let done' = calls <> done
        if length stuck < length pending
            then loop su' done' stuck
            else pure (su', done', stuck)

    ambiguous (pos, o, _, as, _, _) = Left . Located pos $ fromString [iii|
        ambiguous arity: cannot determine how many parameters #{o :: String}
        takes (it is applied to #{plural (length as) "argument"},
        but nothing fixes it to a function type)
    |]

    defaultToInt su (Located pos t)
        | substituteType su t == typeWord = pure su
        | otherwise                       = unifyAll su [Located pos (typeInt, t)]

    -- One pass over the pending calls, resolving all it can, in order.
    resolveAll su [] = pure (su, [], [])
    resolveAll su (c@(pos, o, h, as, allowed, r) : rest) =
        case substituteType su h of
            TyVar _ -> do
                (su', stuck, calls) <- resolveAll su rest
                pure (su', c : stuck, calls)
            TyArr ps e res
                | n > m -> Left . Located pos $ fromString [iii|
                      over-application: #{o :: String} has type #{renderShape (TyArr ps e res)},
                      so takes #{plural m "parameter"}, but is given
                      #{plural n "argument"}; to call the function it returns,
                      nest the applications
                  |]
                | otherwise -> do
                      let (result, call) | n < m     = (TyArr (drop n ps) e res, [])
                                         | otherwise = (res, [Located pos (Within "" e allowed)])
                      su'                 <- unifyAll su (map (Located pos) ((r, result) : zip ps as))
                      (su'', stuck, calls) <- resolveAll su' rest
                      pure (su'', stuck, call <> calls)
                where n = length as
                      m = length ps
            other -> Left . Located pos $ fromString [iii|
                not a function: #{o :: String} has type #{renderShape other},
                but is applied to #{plural (length as) "argument"}
            |]

-- | Unify each pair, under (and extending) a substitution.
unifyAll :: (IsString s, Show s, Ord s) => Subst s -> [Located (Type s, Type s)] -> Either (Located s) (Subst s)
unifyAll = go
    where
    go su [] = pure su
    go su (Located pos (a, b) : rest) = do
        su1 <- first (Located pos) (unifies (substituteType su a) (substituteType su b))
        go (su1 `compose` su) rest

compose :: Ord s => Subst s -> Subst s -> Subst s
(Subst s1) `compose` (Subst s2) = Subst $ M.map (substituteType (Subst s1)) s2 `M.union` s1

unifyMany :: (IsString s, Show s, Ord s) => [Type s] -> [Type s] -> Either s (Subst s)
unifyMany [] [] = pure $ Subst mempty
unifyMany (t1 : ts1) (t2 : ts2) =
  do su1 <- unifies t1 t2
     su2 <- unifyMany (map (substituteType su1) ts1)
                      (map (substituteType su1) ts2)
     return (su2 `compose` su1)
unifyMany _ _ = Left "unification mismatch"

unifies :: (IsString s, Ord s, Show s) => Type s -> Type s -> Either s (Subst s)
unifies t1 t2 | t1 == t2 = pure (Subst mempty)
unifies (TyVar v) t = v `bind` t
unifies t (TyVar v) = v `bind` t
unifies t1@(TyArr ps e r) t2@(TyArr qs e' t)
    | length ps /= length qs =
        Left $ fromString [iii|
            arity mismatch: #{renderShape t1} (#{plural (length ps) "parameter"})
            vs #{renderShape t2} (#{plural (length qs) "parameter"})
        |]
    | otherwise =
        unifyMany (effectVar e <> (r : ps)) (effectVar e' <> (t : qs))

unifies (TyEff e) (TyEff e') = unifyMany (effectVar e) (effectVar e')

unifies (TyNoSlot t1) (TyNoSlot t2) = unifies t1 t2

-- One whose kind isn't known yet is whichever the other is.
unifies (TyKind k c) (TyKind k' c') | c == c' = unifies k k'
unifies (TyKind k@(TyVar _) c) (TyCon c') | c == c' = unifies k ordinary
unifies (TyCon c') (TyKind k@(TyVar _) c) | c == c' = unifies k ordinary
unifies (TyKind (TyCon k) c) (TyCon c') | c == c', TyCon k == ordinary = pure (Subst mempty)
unifies (TyCon c') (TyKind (TyCon k) c) | c == c', TyCon k == ordinary = pure (Subst mempty)

-- f{e} at a type with no slot. That e is {} is for whoever has the f's type
-- scheme to say: see 'Keeps'.
unifies (TyApp (TyVar f) (TyEff _)) t | not (givenEffect t) = f `bind` TyNoSlot t
unifies t (TyApp (TyVar f) (TyEff _)) | not (givenEffect t) = f `bind` TyNoSlot t

unifies (TyApp f1 x1) (TyApp f2 x2) = unifyMany [f1, x1] [f2, x2]

unifies t1 t2 = Left $ fromString [iii|Unification fail: #{renderShape t1} <-> #{renderShape t2}|]

ordinary :: IsString s => Type s
ordinary = TyCon "ordinary"

-- | What's settled as ordinary, and what nothing says the kind of, is. The first is
-- whether a type variable is one that a signature has, for either kind.
settleKinds :: (IsString s, Eq s) => (s -> Bool) -> Type s -> Type s
settleKinds given = go
    where
    go = \case
        TyKind k c | k == linear        -> TyKind k c
        TyKind (TyVar v) c | given v    -> TyKind (TyVar v) c
        TyKind _ c                      -> TyCon c
        TyArr ps e r                    -> TyArr (map go ps) e (go r)
        TyApp f x                       -> TyApp (go f) (go x)
        TyNoSlot t                      -> TyNoSlot (go t)
        TyView t                      -> TyView (go t)
        t                               -> t

givenEffect :: Type s -> Bool
givenEffect = \case
    TyApp _ (TyEff _) -> True
    _                 -> False

effectVar :: Effect s -> [Type s]
effectVar = map TyVar . S.toList . effectVars

bind :: (IsString s, Ord s, Show s) => s -> Type s -> Either s (Subst s)
bind a t | t == TyVar a    = pure (Subst mempty)
         | occursCheck a t = Left $ fromString [iii|Infinite type: #{renderShape (TyVar a)} ~ #{renderShape t}|]
         | otherwise       = pure (Subst $ M.singleton a t)

occursCheck :: Ord a => a -> Type a -> Bool
occursCheck a t = a `S.member` freeInType t

-- | A type's type variables, without its effect variables.
freeInType :: Ord s => Type s -> Set s
freeInType TyCon{}         = S.empty
freeInType (TyVar a)       = S.singleton a
freeInType (TyArr ps _ r)  = foldMap freeInType ps `S.union` freeInType r
freeInType (t1 `TyApp` t2) = freeInType t1 `S.union` freeInType t2
freeInType TyEff{}         = S.empty
freeInType (TyNoSlot t)      = freeInType t
freeInType (TyView t)      = freeInType t
freeInType (TyKind k _)      = freeInType k

-- | While solving, an arrow's effect variable doesn't yet say anything.
renderShape :: (Ord s, Show s) => Type s -> String
renderShape = renderType . eraseEffects

plural :: Int -> String -> String
plural 1 noun = [iii|1 #{noun}|]
plural n noun = [iii|#{n} #{noun}s|]

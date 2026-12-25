module TypeSystem.Effects ( Polarity (..)
                          , Within (..)
                          , inputEffects
                          , knownEffects
                          , opposite
                          , solveEffects
                          ) where

import Core.Position    (Located (..))
import TypeSystem.Types

import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.Set                (Set, (\\))
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

-- | IO is every effect there is, so far.
knownEffects :: (IsString s, Ord s) => Set s
knownEffects = S.singleton "IO"

-- | The first effect must be within the second, and where that comes from,
-- for an error: "effect IO isn't allowed ...".
data Within s =
    Within String (Effect s) (Effect s)
        deriving (Eq, Show)

-- | Whether a type's arrows could be given more effects (a function's
-- result), fewer (its parameters), or neither (a type's arguments).
data Polarity = Covariant | Contravariant | Invariant
    deriving (Eq, Show)

opposite :: Polarity -> Polarity
opposite = \case
    Covariant     -> Contravariant
    Contravariant -> Covariant
    Invariant     -> Invariant

-- | The effect variables of functions a type takes, or has as a type's
-- argument, which are up to whoever uses it.
inputEffects :: Ord s => Type s -> Set s
inputEffects = go Covariant
    where
    go p = \case
        TyArr ps e r -> foldMap (go (opposite p)) ps <> (if p == Covariant then mempty else effectVars e) <> go p r
        TyApp f x    -> go p f <> go Invariant x
        TyEff e      -> if p == Covariant then mempty else effectVars e
        TyNoSlot t   -> go p t
        _            -> mempty

-- | Find the effects each effect variable stands for: the fewest that
-- satisfy the constraints, except that an input stays a variable, or if
-- the constraints limit it, is as many as they allow. Rigid variables only
-- stand for themselves, and are given with their names in the signature.
solveEffects :: (IsString s, Ord s, Show s)
             => String
             -> Map s s
             -> Set s
             -> [Located (Within s)]
             -> Either (Located s) (Effect s -> Effect s)
solveEffects who rigidNames inputs constraints =

    case [ (pos, why, e) | (pos, why, e, _) <- excess solution, e /= mempty ] of
        []                -> Right (valueOf solution)
        (pos, why, e) : _ -> Left . Located pos $ fromString [iii|#{who}: effect #{renderEffect (declared e)} isn't allowed #{why}|]

    where
    rigid = M.keysSet rigidNames

    declared (Effect ns vs) = Effect ns (S.map (\v -> M.findWithDefault v v rigidNames) vs)

    free = M.fromSet (Effect mempty . S.singleton) inputs

    limits = M.fromListWith common [ (v, limit) | (_, _, e, limit) <- excess (grow free)
                                                , v <- S.toList (effectVars e `S.intersection` inputs) ]

    solution = grow (limits `M.union` free)

    grow values
        | values' == values = values
        | otherwise         = grow values'
        where
        values' = foldl raise values constraints

    raise values (Located _ (Within _ e limit)) =
        case S.lookupMin (effectVars limit \\ rigid) of
            Just v  -> M.insertWith (<>) v (valueOf values e `without` valueOf values limit) values
            Nothing -> values

    excess values = [ (pos, why, valueOf values e `without` limit, limit)
                    | Located pos (Within why e limit) <- constraints, effectVars limit `S.isSubsetOf` rigid ]

    valueOf values (Effect ns vs) = Effect ns mempty <> foldMap value vs
        where
        value v | v `S.member` rigid = Effect mempty (S.singleton v)
                | otherwise          = M.findWithDefault mempty v values

    without (Effect ns vs) (Effect ns' vs') = Effect (ns \\ ns') (vs \\ vs')
    common  (Effect ns vs) (Effect ns' vs') = Effect (ns `S.intersection` ns') (vs `S.intersection` vs')

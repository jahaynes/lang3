module TypeSystem.Slots ( Slots
                        , TypeSlots (..)
                        , keeps
                        , slotsOf
                        ) where

import TypeSystem.Common (Subst (..), substituteEffect, substituteRaw, varsInOrder)
import TypeSystem.Types

import           Codec.Serialise (Serialise)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Set        (Set)
import qualified Data.Set as S
import           GHC.Generics    (Generic)

-- | What a data type keeps in the types it's given: in
--
--     Wrap f e a = Wrap (f{e} a)
--
-- it's e, in f. So a Wrap List e can only be one whose e is {}, as a List has
-- nowhere to keep an effect, although nothing about a Wrap says so.
data TypeSlots s =
    TypeSlots { tsParams :: ![s]
              , tsKept   :: !(Set (Type s, Effect s))
              } deriving (Eq, Show, Generic)

instance (Ord s, Serialise s) => Serialise (TypeSlots s)

type Slots s = Map s (TypeSlots s)

-- | The effects a type keeps in a type variable, or in a type with no slot for
-- one: a 'TyNoSlot', which can only be given none. The type's own substitution
-- has to have been a 'substituteRaw', which leaves those there to be seen.
--
-- Code that's generic in f can only use an f{e} its own type mentions. It's
-- where that type is used that f is known, so there's nowhere else to find out
-- that it's a List, and that e has to be {}.
keeps :: Ord s => Slots s -> Type s -> Set (Type s, Effect s)
keeps slots = go
    where
    go t = case spine t [] of
        (TyArr ps _ r, _) -> foldMap go ps <> go r
        (TyNoSlot k, args)  -> S.fromList [ (TyNoSlot k, e) | TyEff e : _ <- [args] ] <> go (foldl TyApp k (drop 1 args))
        (TyCon c, args)   -> foldMap (inside args) (M.lookup c slots) <> foldMap go args
        (h, args)         -> applied h args <> foldMap go args

    -- Of a variable that takes types too, each effect is kept in what's before it.
    applied h = \case
        []           -> mempty
        x : args     -> S.fromList [ (h, e) | TyEff e <- [x] ] <> applied (TyApp h x) args

    inside args (TypeSlots ps kept) =
        foldMap (\(f, e) -> go (TyApp (substituteRaw su f) (TyEff (substituteEffect su e))))
                (S.filter (\(f, e) -> all (`M.member` given) (varsInOrder [f, TyEff e])) kept)
        where
        given = M.fromList (zip ps args)
        su    = Subst given

    spine (TyApp f x) args = spine f (x : args)
    spine t           args = (t, args)

-- | Those of a module's own types, whose definitions can be recursive, given
-- those of the types it uses. Nothing if there's no end to them, which takes a
-- type that uses itself at ever larger types.
slotsOf :: Ord s => Slots s -> [DataDefn s] -> Maybe (Slots s)
slotsOf imported defns = grow (100 :: Int) (M.fromList [ (t, TypeSlots ps mempty) | DataDefn t ps _ <- defns ])
    where
    grow n own
        | own' == own = Just own
        | n == 0      = Nothing
        | otherwise   = grow (n - 1) own'
        where
        own' = M.fromList [ (t, TypeSlots ps (foldMap (keeps (own `M.union` imported)) (concat [ fs | DCon _ fs <- dcs ])))
                          | DataDefn t ps dcs <- defns ]

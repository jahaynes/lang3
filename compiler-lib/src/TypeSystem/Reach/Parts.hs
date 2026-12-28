module TypeSystem.Reach.Parts ( Parts (..)
                              , everything
                              , keepsAs
                              , mayKeep
                              , mentioned
                              , partsOf
                              , unkept
                              ) where

import TypeSystem.Common     (Subst (..), substituteType)
import TypeSystem.Signatures (Signatures (..), Ty, arrowOf, hasMarks, isVar, plain)
import TypeSystem.Types

import qualified Data.Map.Strict as M
import           Data.Set        (Set)
import qualified Data.Set as S
import           Data.String     (fromString)

-- What a value of a type can hold, going by the type alone, and how much of
-- that a mark on a parameter says the result doesn't keep.

-- | The types of the objects that a value of a type may have in it.
data Parts =
    Parts { direct :: !(Set Ty)
            -- ^ those that can be got at by matching. A type variable is one.
          , given  :: !(Set Ty)
            -- ^ those that its functions could give
          , shown  :: !(Set Ty)
            -- ^ those that its functions only let others look at
          , fresh  :: !(Set Ty)
            -- ^ those that its sealed functions could give. They don't have any
            -- to give, so these are new, in whichever allocator is in use
          , arrows :: !(Set Ty)
            -- ^ the functions, with their marks
          , opaque :: !Bool
            -- ^ whether it has functions, which can hold anything
          }

instance Semigroup Parts where
    Parts a b c d e f <> Parts a' b' c' d' e' f' = Parts (a <> a') (b <> b') (c <> c') (d <> d') (e <> e') (f || f')

instance Monoid Parts where
    mempty = Parts mempty mempty mempty mempty mempty False

everything :: Parts -> Set Ty
everything p = direct p <> given p <> shown p

partsOf :: Signatures -> Ty -> Parts
partsOf sigs = go S.empty . plain
    where
    go seen t
        | t `S.member` seen   = mempty
        -- A type whose own fields are at ever larger types.
        | S.size seen > 60    = mempty { direct = S.singleton (withoutMarks t), opaque = True }
        | otherwise = case t of
            TyMark Sealed f | Just _ <- arrowOf f -> object <> (functions True f) { opaque = True }
            TyMark _ t'  -> go seen t'
            TyVar _      -> object
            TyEff _      -> mempty
            TyArr _ _ _  -> object <> (functions False t) { opaque = True }
            _ -> case splitTyCon t of
                Just (c, args)
                    | c `elem` ["Int", "Word"] -> mempty
                    | Just (vs, cons) <- M.lookup c (sgTypes sigs) ->
                        if all null cons then mempty else
                            let su = Subst (M.fromList (zip vs args))
                            in object <> foldMap (go inside . plain . substituteType su) (concat cons)
                    | otherwise -> object
                -- A type variable that takes types could be of functions.
                Nothing -> object { opaque = True } <> foldMap (go inside) (arguments t)
        where
        object = mempty { direct = S.singleton (withoutMarks t) }
        inside = S.insert t seen

        functions sealed = \case
            TyMark Sealed f -> functions True f
            TyMark _ f      -> functions sealed f
            f@(TyArr ps _ r) -> (gives sealed (go inside r)) { arrows = S.insert f (arrows (go inside r)) }
                               <> foldMap (handed sealed (direct (go inside r))) ps
            _               -> mempty

        gives sealed r = mempty { given = if sealed then mempty else everything r, fresh = (if sealed then everything r else mempty) <> fresh r, arrows = arrows r }

        handed sealed results = \case
            TyMark _ p    -> handed sealed results p
            TyArr ps _ r  -> foldMap (passed sealed (results `S.intersection` direct (go inside r))) ps
            _             -> mempty

        -- What a sealed function has of its own can't be passed to a function
        -- that could give it back, for it to be the result.
        passed sealed back = \case
            TyMark Sealed p    -> passed sealed back p
            TyMark _ p         -> mempty { shown = everything (go inside p), fresh = fresh (go inside p), arrows = arrows (go inside p) }
            p | sealed         -> mempty { shown = everything (go inside p) `S.difference` back, fresh = fresh (go inside p), arrows = arrows (go inside p) }
              | otherwise      -> mempty { given = everything (go inside p), fresh = fresh (go inside p), arrows = arrows (go inside p) }

    arguments = \case
        TyApp f x -> x : arguments f
        _         -> []

-- | The types that a function's type is about, other than itself, with those of
-- the functions that it's given.
mentioned :: Signatures -> Ty -> Set Ty
mentioned sigs t = everything (partsOf sigs t) <> case arrowOf t of
    Just (ps, r) -> foldMap (mentioned sigs) (r : ps)
    Nothing      -> mempty

-- * What a mark lets a result keep

-- | What a mark on a parameter says that the result doesn't keep: a type's own
-- objects, and those of any type variable marked inside it. Nothing is
-- everything.
unkept :: Signatures -> Ty -> Maybe (Set Ty)
unkept sigs = \case
    TyMark ViewAll _ -> Nothing
    TyMark View t    -> (shell t <>) <$> inner t
    TyMark Sealed t  -> unkept sigs t
    t                -> inner t
    where
    -- Those that aren't its arguments' : a List a's cells.
    shell t = case splitTyCon (withoutMarks t) of
        Just (c, args) ->
            let vs = [ fromString ("view$" <> show n) | n <- [1 .. length args] ]
                su = Subst (M.fromList (zip vs args))
            in S.map (plain . substituteType su) (S.filter (not . isVar) (direct (partsOf sigs (foldl TyApp (TyCon c) [ asEffect a (TyVar v) | (a, v) <- zip args vs ]))))
        Nothing -> S.singleton (plain (withoutMarks t))

    asEffect a v = case a of
        TyEff _ -> a
        _       -> v

    inner = \case
        TyApp f x            -> (<>) <$> inner f <*> inner' x
        TyMark _ t           -> inner t
        _                    -> Just mempty

    inner' = \case
        TyMark ViewAll t -> Just (direct (partsOf sigs t))
        t                -> inner t

-- | The types of what a marked parameter's result may still keep, though they
-- could be a type's own objects too: a T a that has a Bytes as well is all that
-- a view T Bytes says it is.
mayKeep :: Signatures -> Ty -> Set Ty
mayKeep sigs = \case
    TyMark ViewAll _ -> mempty
    TyMark View t    -> foldMap argument (given' t)
    TyMark Sealed t  -> mayKeep sigs t
    t | hasMarks t   -> everything (partsOf sigs (whole t)) <> foldMap argument (given' t)
      | otherwise    -> everything (partsOf sigs t)
    where
    argument = \case
        TyMark ViewAll _ -> mempty
        t                -> everything (partsOf sigs t)

    given' = maybe [] snd . splitTyCon . withoutTop

    -- Without the arguments that are viewed.
    whole t = case splitTyCon t of
        Just (c, args) -> foldl TyApp (TyCon c) [ case a of { TyMark ViewAll _ -> typeUnit; _ -> a } | a <- args ]
        Nothing        -> t

    withoutTop = \case
        TyMark _ t -> withoutTop t
        t          -> t

-- | Whether keeping one mark's promise keeps another's, for a parameter.
keepsAs :: Signatures -> Ty -> Ty -> Bool
keepsAs sigs needed actual = case (unkept sigs needed, unkept sigs actual) of
    (_, Nothing)      -> True
    (Nothing, Just _) -> False
    (Just ts, Just _) | S.null ts -> True
    (Just ts, Just us) -> withoutMarks needed == withoutMarks actual && ts `S.isSubsetOf` (us S.\\ mayKeep sigs actual)

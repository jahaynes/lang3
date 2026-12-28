module TypeSystem.Reach.Value ( Callable (..)
                              , Held (..)
                              , Root (..)
                              , Value (..)
                              , enclosed
                              , gives
                              , held
                              , nothing
                              , only
                              , selecting
                              , signature
                              , turning
                              ) where

import TypeSystem.Common     (substituteType)
import TypeSystem.Signatures (Name, Ty, arrowOf, matching, plain)
import TypeSystem.Types

import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe      (isJust)
import           Data.Set        (Set)
import qualified Data.Set as S

-- What a value may hold when the program runs: the objects, and where each one
-- is.

-- | Where an object is: in an arena, by the number of its let; in what a
-- function was given, by its lambda's number and the parameter's; or in
-- whichever allocator a function was called with.
data Root
    = Arena !Int
    | Param !Int !Int
    | Caller !Int
        deriving (Eq, Ord, Show)

data Held =
    Held { heldType :: !(Maybe Ty)
           -- ^ Nothing if a function has it, which could be of any type
         , heldRoot :: !Root
         , heldAs   :: !(Maybe Ty)
           -- ^ its type there, which is another if a function that isn't known
           -- was given it, and could have given it back
         , heldVia  :: !(Set Root)
           -- ^ the functions, themselves given, that may have given it back
         , heldIn   :: !Bool
           -- ^ whether it's a function that has it, and so its type says
           -- nothing of the types that it can be got at through
         } deriving (Eq, Ord, Show)

held :: Maybe Ty -> Root -> Held
held t r = Held t r t mempty False

-- | What a function holds, once it's what has these.
enclosed :: Set Held -> Set Held
enclosed = S.map (\h -> h { heldIn = True })

data Value =
    Value { holds :: !(Set Held)
          , calls :: !(Maybe Callable)
          } deriving Eq

-- | How a function can be called, if there's more to say than its type does.
data Callable
    = Known ![(Name, Root)] !Root !Value
      -- ^ a lambda: its parameters, its caller's allocator, and its result
    | Global ![Pred Name] !Ty !Ty
      -- ^ a top level: its context, its type, and the type it's used at
    | Typed !Ty
    | Uncalled
      -- ^ a recursive one, that's yet to be looked at: it gives nothing so far
        deriving Eq

nothing :: Value
nothing = Value mempty Nothing

instance Semigroup Value where
    Value a f <> Value b g = Value (a <> b) (both f g)
        where
        both x y
            | x == y = x
        both (Just Uncalled) y = y
        both x (Just Uncalled) = x
        both (Just (Known ps c r)) (Just (Known ps' c' r')) | length ps == length ps' =
            Just (Known ps c (r <> replaceRoots (M.fromList ((c', c) : zip (map snd ps') (map snd ps))) r'))
        both x Nothing | S.null b = x
        both Nothing y | S.null a = y
        both x y = case (signature =<< x, signature =<< y) of
            (Just t, Just t')  -> Just (Typed (either' t t'))
            (Just t, Nothing)  -> Just (Typed (either' t (withoutMarks t)))
            (Nothing, Just t') -> Just (Typed (either' t' (withoutMarks t')))
            _                  -> Nothing

instance Monoid Value where
    mempty = nothing

-- | A callable's type, as it's used, with its marks.
signature :: Callable -> Maybe Ty
signature = \case
    Global _ d u -> Just (plain (substituteType (matching d u) d))
    Typed d      -> Just (plain d)
    _            -> Nothing

-- | The type of what could be either of two functions: it only promises what
-- both do, and needs what either does of the functions that it's given.
either' :: Ty -> Ty -> Ty
either' = go False
    where
    go strict a b = case (a, b) of
        (TyMark m x, TyMark m' y) | m == m' -> TyMark m (go strict x y)
                                  | strict  -> TyMark (if Sealed `elem` [m, m'] then Sealed else ViewAll) (go strict x y)
        (TyMark m x, y) | strict    -> TyMark m (go strict x y)
                        | otherwise -> go strict x y
        (x, TyMark m y) | strict    -> TyMark m (go strict x y)
                        | otherwise -> go strict x y
        (TyArr ps e r, TyArr ps' _ r') | length ps == length ps' -> TyArr (zipWith param ps ps') e (go strict r r')
        (TyApp f x, TyApp f' x')    -> TyApp (go strict f f') (go strict x x')
        _                           -> a
        where
        param p p' = go (if isJust (arrowOf p) then not strict else strict) p p'

replaceRoots :: Map Root Root -> Value -> Value
replaceRoots m (Value hs f) = Value (S.map replaced hs) (fmap callable f)
    where
    replaced h = h { heldRoot = one (heldRoot h), heldVia = S.map one (heldVia h) }
    one r = M.findWithDefault r r m
    callable = \case
        Known ps c r -> Known ps c (replaceRoots m r)
        g            -> g

-- | What can be got from a value by using it.
gives :: Root -> Value -> Set Held
gives cur (Value hs f) = hs <> case f of
    Just (Known ps c r) -> S.fromList [ h { heldRoot = if heldRoot h == c then cur else heldRoot h }
                                      | h <- S.toList (holds r), heldRoot h `notElem` map snd ps ]
    _                   -> mempty

-- * Choosing by type

-- | Whether objects of two types could be the same, where a type variable
-- could stand for any type: a List a could be a b, or a List Int, but not a
-- List (List a). What's of type a is everything that's in an a, and that can be a
-- List a, if a data type has a List of itself. An f of something could have
-- anything else in it.
couldBe :: Ty -> Ty -> Bool
couldBe t t' = hides t || hides t' || isJust (go [(t, t')] M.empty)
    where
    hides = \case
        TyVar _    -> True
        TyMark _ a -> hides a
        TyNoSlot a -> hides a
        TyApp f _  -> headed f
        _          -> False

    headed = \case
        TyVar _    -> True
        TyMark _ a -> headed a
        TyNoSlot a -> headed a
        TyApp f _  -> headed f
        _          -> False

    go todo su = case todo of
        []            -> Just su
        (a, b) : rest -> case (resolve su a, resolve su b) of
            (x, y) | x == y            -> go rest su
            (TyVar v, y)               -> if occurs su v y then Nothing else go rest (M.insert v y su)
            (x, TyVar v)               -> go ((TyVar v, x) : rest) su
            (TyApp f x, TyApp g y)     -> go ((f, g) : (x, y) : rest) su
            (TyArr ps _ r, TyArr qs _ r')
                | length ps == length qs -> go (zip (r : ps) (r' : qs) <> rest) su
            -- Effects don't matter here.
            (x, y) | effect x || effect y -> go rest su
            _                          -> Nothing

    resolve su = \case
        TyMark _ a                        -> resolve su a
        TyNoSlot a                        -> resolve su a
        TyVar v | Just a <- M.lookup v su -> resolve su a
        a                                 -> a

    occurs su v a = case resolve su a of
        TyVar u     -> u == v
        TyApp f x   -> occurs su v f || occurs su v x
        TyArr ps _ r -> any (occurs su v) (r : ps)
        _           -> False

    effect = \case
        TyEff _ -> True
        _       -> False

-- | Of what's held, what's of these types.
only :: Set Ty -> Set Held -> Set Held
only = selecting (==)

-- | What could turn out to be of these types, when it's come through a function
-- that isn't known: that could be given an a, and give it back as a b, if they
-- stand for the same type.
turning :: Set Ty -> Set Held -> Set Held
turning = selecting couldBe

selecting :: (Ty -> Ty -> Bool) -> Set Ty -> Set Held -> Set Held
selecting same ts hs = S.fromList [ h { heldType = Just t } | h <- S.toList hs, t <- S.toList ts, maybe True (same t) (heldType h) ]

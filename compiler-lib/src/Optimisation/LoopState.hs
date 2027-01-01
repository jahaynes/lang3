module Optimisation.LoopState ( withoutLoopState ) where

import Core.Expression     (Expr (..), Pattern (..), Term (..))
import Core.FreeVars       (freeVars)
import Core.Module         (Fun (..), Module (..))
import Optimisation.Inline (E, M, callsTo, children, copy, fresh, isAtom, linearType, occurs, rewrite, runNames, simplified,
                            size)
import TypeSystem.Class    (TypeOf (..))
import TypeSystem.Types    (MType (..))

import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (get, put, runStateT)
import           Data.List       (nub)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe      (isJust, mapMaybe)
import           Data.Set        (Set)
import qualified Data.Set as S
import           Data.String     (IsString)

-- | A loop that's given a constructor each time round, and takes it apart, is given its
-- fields instead:
--
--     let go st x = case st of           ~>   let go' k r x = ... go' (k - 1) (r + x) (x + 1)
--             Counting k r -> ...             in go' 9 0 1
--                 go (Counting (k - 1) (r + x)) (x + 1)
--     in go (Counting 9 0) 1
--
-- It's done again for a field that's a constructor, and so on. If the loop is also called with
-- something else, the first loop is kept for that, and goes on to the second.
--
-- The new loop starts by making what the old one was given, and that goes when it's
-- simplified. If something else is done with it than taking it apart, what's linear is still
-- made, once, as it was before. What's ordinary could be too: it would be in the call's own
-- arena, which is safe, and proved in proofs/core/Moved.lean. But a loop that's given the
-- same thing each time round would make it each time, so such a loop is left alone.
--
-- Each function is done on its own, so that every copy of one is the same: see
-- 'Optimisation.Inline'.
withoutLoopState :: (IsString s, Ord s, Show s) => Module (E s) s -> Module (E s) s
withoutLoopState md = md { getFunDefns = map fun (getFunDefns md) }

fun :: (IsString s, Ord s, Show s) => Fun (E s) s -> Fun (E s) s
fun (Fun n e)
    | hasLoop n e = Fun n (runNames (freeVars e) (local >>= self))
    | otherwise   = Fun n e
    where
    local = simplified e >>= \e' -> improved e' >>= maybe (pure e) (again rounds)

    -- One that calls itself, as a loop inside it.
    self e' = case e' of
        Lam t@(MTyArr ts r) ps b | n `S.member` freeVars b, isJust (callsTo n b) -> do
            go    <- fresh
            outer <- traverse (const fresh) ps
            l     <- copy (Lam t ps (renamed go b))
            made  <- simplified (Lam t outer (Let [(t, go, l)] (App r (Term (Var t go)) (zipWith (\ty p -> Term (Var ty p)) ts outer))))
            improved made >>= maybe (pure e') (again rounds)
        _ -> pure e'

    renamed go = rewrite $ \case
        Term (Var t v) | v == n -> Just (Term (Var t go))
        _                       -> Nothing

    again :: (IsString s, Ord s, Show s) => Int -> E s -> M s (E s)
    again k e' = do
        e'' <- simplified e'
        if k <= 0 then pure e'' else improved e'' >>= maybe (pure e'') (again (k - 1))

-- * Limits

-- | How many constructors are taken from a function's loops, how large a loop can be, and
-- how many arguments one can be given, with what it uses from around it.
rounds, largest, mostParameters :: Int
rounds         = 8
largest        = 400
mostParameters = 8

hasLoop :: Ord s => s -> E s -> Bool
hasLoop n e = n `S.member` freeVars e || go e
    where
    go = \case
        Let bs b | any (\(_, f, r) -> f `S.member` freeVars r) bs -> True
                 | otherwise -> any (\(_, _, r) -> go r) bs || go b
        x -> any go (children x)

-- | What each variable that's bound to a constructor is.
type Made s = Map s (E s)

makes :: Ord s => E s -> Made s
makes = \case
    Let bs b -> M.fromList [ (n, r) | (_, n, r@(DataCon _ _ xs)) <- bs, all isAtom xs ] <> foldMap (\(_, _, r) -> makes r) bs <> makes b
    e        -> foldMap makes (children e)

-- | With one loop given fields instead of a constructor, if there's one that can be. Every name
-- has to be bound once.
improved :: (IsString s, Ord s, Show s) => E s -> M s (Maybe (E s))
improved e0 = do
    (e, found) <- runStateT (go e0) False
    pure (if found then Just e else Nothing)
    where
    made = makes e0

    -- Only the first one is changed.
    go e = get >>= \case
        True  -> pure e
        False -> case e of
            Let [b@(_, f, l@Lam {})] body | f `S.member` freeVars l -> lift (split (freeVars e0) made b body) >>= \case
                Just e' -> e' <$ put True
                Nothing -> inside e
            _ -> inside e

    inside = \case
        Term tm        -> pure (Term tm)
        App t f xs     -> App t <$> go f <*> traverse go xs
        Lam t ps b     -> Lam t ps <$> go b
        Let bs b       -> Let <$> traverse (\(t, n, r) -> (,,) t n <$> go r) bs <*> go b
        DataCon t c xs -> DataCon t c <$> traverse go xs
        Case t s alts  -> Case t <$> go s <*> traverse (traverse go) alts
        BinOp t op a b -> BinOp t op <$> go a <*> go b

-- | Which of a loop's arguments are constructors, and of what types: the constructor's own, its
-- name, and its fields'.
type Shape s = Map Int (MType s, s, [MType s])

split :: (IsString s, Ord s, Show s) => Set s -> Made s -> (MType s, s, E s) -> E s -> M s (Maybe (E s))
split tops made (t, f, l) body = case l of
    Lam lt@(MTyArr ts r) ps b
        -- What it's first given might be known where what it gives itself isn't yet, as that
        -- can be the same again.
        | Just calls <- callsTo f b, Just starts <- callsTo f body, size b <= largest -> tryAll (nub (mapMaybe (shape ps b) (calls <> starts)))
        where
        tryAll = \case
            []     -> pure Nothing
            s : ss -> try s >>= maybe (tryAll ss) (pure . Just)

        try s = do
            copied <- copy (Lam lt ps b)
            let (ps', b') = case copied of
                    Lam _ qs c -> (qs, c)
                    _          -> (ps, b)
            fields <- traverse (\(_, _, fts) -> traverse (\ft -> (,) ft <$> fresh) fts) s
            let params = concat [ M.findWithDefault [(ty, p)] k fields | (k, ty, p) <- zip3 [0 ..] ts ps' ]
                start  = [ (ct, ps' !! k, DataCon ct c [ Term (Var ft v) | (ft, v) <- fields M.! k ]) | (k, (ct, c, _)) <- M.toList s ]
                ft'    = MTyArr (map fst params) r
            l' <- simplified (Lam ft' (map snd params) (foldr (\d -> Let [d]) b' start))
            f' <- fresh
            let made'    = makes l'
                split'   = redirect made' s f ft' f' l'
                -- What isn't a constructor there any more, or is one that's always inside
                -- another, like a stack that's pushed to, would go round for ever.
                deeper   = or [ c `elem` inner made' x | xs <- concat (callsTo f l'), (k, (_, c, _)) <- M.toList s, Just (DataCon _ _ ys) <- [constructor made' (xs !! k)], x <- ys ]
                -- See above for what's ordinary. What's only given to the next time round has
                -- gone from split', where that's given the fields.
                whole    = or [ not (linearType ct) && occurs p split' > 0 | (ct, p, _) <- start ]
            pure $ if occurs f split' > 0 || deeper || whole
                then Nothing
                else Just (Let [(ft', f', split')] (Let [(t, f, redirect made s f ft' f' l)] (redirect made s f ft' f' body)))

    _ -> pure Nothing
    where
    inner m = \case
        DataCon _ c xs -> c : concatMap (inner m) xs
        Term (Var _ v) | Just (DataCon _ c _) <- M.lookup v m -> [c]
        _              -> []

    shape ps b xs
        | M.null s || any ((MTyCon "?" `elem`) . fieldTypes) s || length params + captured > mostParameters = Nothing
        | otherwise = Just s
        where
        s = M.fromList [ (k, (ct, c, map typeOf ys)) | (k, p, x) <- zip3 [0 ..] ps xs, Just (DataCon ct c ys@(_ : _)) <- [constructor made x], takenApart k p ct b ]
        params     = concat [ maybe [()] (map (const ()) . fieldTypes) (M.lookup k s) | k <- [0 .. length ps - 1] ]
        captured   = S.size (freeVars b S.\\ (tops <> S.fromList (f : ps)))
        fieldTypes (_, _, fts) = fts

    -- What's ordinary can only be taken apart, or be given to the next time round as it is.
    takenApart k p ct b = matched b > 0 && (linearType ct || matched b + passed b == occurs p b)
        where
        matched e = (case e of
            Case _ (Term (Var _ v)) alts | v == p, not (any (isVar . fst) alts) -> 1 :: Int
            _ -> 0) + sum (map matched (children e))

        passed e = (case e of
            App _ (Term (Var _ g)) xs | g == f, Term (Var _ v) <- xs !! k, v == p -> 1 :: Int
            _ -> 0) + sum (map passed (children e))

    isVar = \case
        PVar _ -> True
        _      -> False

-- | The constructor that an argument is.
--
-- One that's linear has to be written there. Then the call is all that would have used it, so
-- when the call is given its fields, it isn't made, and the new loop makes it if it needs to.
-- One that was made before, and named, is still made for whatever else views it:
--
--     let st = Counting k r in let n = peek st in go st n
--
-- and only the call uses it up. Given its fields instead, nothing would ever free it. What's
-- ordinary isn't freed by its use, so it doesn't matter where that was made.
constructor :: (Ord s, Show s) => Made s -> E s -> Maybe (E s)
constructor made = \case
    e@DataCon {}   -> Just e
    Term (Var _ v) | Just e@(DataCon t _ _) <- M.lookup v made, not (linearType t) -> Just e
    _              -> Nothing

-- | Calls the new loop, wherever the old one's arguments are of its shape.
redirect :: (Ord s, Show s) => Made s -> Shape s -> s -> MType s -> s -> E s -> E s
redirect made s f ft' f' = go
    where
    go = rewrite $ \case
        App r (Term (Var _ g)) xs | g == f, Just args <- traverse given (zip [0 ..] xs) -> Just (App r (Term (Var ft' f')) (map go (concat args)))
        _ -> Nothing

    given (k, x) = case M.lookup k s of
        Nothing        -> Just [x]
        Just (_, c, _) -> case constructor made x of
            Just (DataCon _ d ys) | c == d -> Just ys
            _                              -> Nothing

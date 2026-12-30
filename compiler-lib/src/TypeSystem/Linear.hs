module TypeSystem.Linear ( checkLinear ) where

import Core.Expression
import Core.FreeVars         (freeVars)
import Core.Module           (Fun (..))
import Core.Position         (Located (..), Pos)
import TypeSystem.Common     (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.Reach      (Node (..), Reached (..), arenaMark, firstPos, typeAt)
import TypeSystem.Signatures (Name, Scheme (..), Signatures (..), Ty, arrowOf, overlay, tidy)
import TypeSystem.Types

import           Control.Applicative              ((<|>))
import           Control.Monad                    (forM, forM_, unless, when, zipWithM_)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (StateT, evalStateT, get, gets, modify', put)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (listToMaybe)
import qualified Data.Set as S
import           Data.String                      (fromString)
import           Data.String.Interpolate          (iii)

-- Whether everything linear is used up, once on each way through, so that open can
-- free it. The rules are those of proofs/core, whose Check.lean this follows.
--
-- Using something gives it to something else: a call, a constructor, a result, or
-- open. A view only looks: a match by view, or a parameter that's marked with it. What's
-- viewed can't be used, and whoever owns it can't use it up until that's over. What's
-- ordinary can be used any number of times, and only holds what's ordinary.
--
-- It refuses more than the proof does, for now: a function can't have anything linear in
-- it, even a view, a type variable is only for what's ordinary, and there's no Drop.

data Slot
    = Own !Ty    -- ^ to be used up, if it's linear
    | Viewed !Ty -- ^ someone else's
    | Gone

type M a = StateT (Map Name Slot) (Either (Located Name)) a

-- | How a pattern takes its scrutinee.
data How = Owning | Viewing
    deriving Eq

checkLinear :: Signatures -> Reached -> Either (Located Name) ()
checkLinear sigs reached = forM_ (reachedFunctions reached) $ \(Fun f e) -> do
    let t = maybe (typeAt e) (\(Scheme _ s) -> s) (M.lookup f (sgFunctions sigs))
    unless (isOrdinary t) $ Left (Located (firstPos e) (fromString [iii|
        #{renderName f} is linear, but a top-level value is kept for any number of uses: it has to be a function|]))
    evalStateT (use sigs (tidy t) e) mempty

-- | Whether it can be used any number of times. A type variable can only stand for
-- something that can, and so can a function, whatever it takes.
isOrdinary :: Ty -> Bool
isOrdinary = \case
    TyKind _ _  -> False
    TyApp f x   -> isOrdinary f && isOrdinary x
    TyNoSlot t  -> isOrdinary t
    TyMark _ t  -> isOrdinary t
    _           -> True

headIsLinear :: Ty -> Bool
headIsLinear = \case
    TyKind _ _ -> True
    TyApp f _  -> headIsLinear f
    TyNoSlot t -> headIsLinear t
    TyMark _ t -> headIsLinear t
    _          -> False

isView :: Ty -> Bool
isView = \case
    TyMark m t -> m /= Sealed || isView t
    TyNoSlot t -> isView t
    _          -> False

-- | Whether two types, which are the same but for their marks, say view for the same
-- parameters. It only matters for what's linear.
agree :: Ty -> Ty -> Bool
agree a b = case (a, b) of
    (TyMark _ t, _)                -> agree t b
    (_, TyMark _ t)                -> agree a t
    (TyNoSlot t, _)                -> agree t b
    (_, TyNoSlot t)                -> agree a t
    (TyArr ps _ r, TyArr ps' _ r') -> and (zipWith parameter ps ps') && agree r r'
    (TyApp f x, TyApp f' x')       -> agree f f' && agree x x'
    _                              -> True
    where
    parameter p p' = (isOrdinary p || isView p == isView p') && agree p p'

refuse :: Maybe Pos -> String -> M a
refuse pos = lift . Left . Located pos . fromString

-- | What a call never comes back from.
endsProgram :: Name -> Bool
endsProgram = (`elem` ["Core.Error.error", "Core.Error.undefined"])

-- | Check an expression whose value is used, given its type, with the marks that it's to
-- have. Gives whether it never gets to its end, in which case nothing need be used up.
use :: Signatures -> Ty -> Expr Node Name -> M Bool
use sigs = go
    where
    go :: Ty -> Expr Node Name -> M Bool
    go expected expr = case expr of

        _ | Just f <- arenaMark expr -> go expected f

        Term (Var n v) -> do
            gets (M.lookup v) >>= \case
                Just (Own t) | not (isOrdinary t) -> modify' (M.insert v Gone)
                Just (Viewed t) | not (isOrdinary t) ->
                    refuse (nodePos n) [iii|#{renderName v} is only viewed here, so it can't be used up|]
                Just Gone -> usedUp n v
                Just _    -> pure ()
                Nothing   -> unless (endsProgram v) (instantiated n v)
            agrees expected expr
            pure (v == "Core.Error.undefined")

        Term _ -> pure False

        App _ f [] -> go expected f

        App _ f xs -> do
            t <- marked f
            _ <- go t f
            arguments (groups t xs)
            agrees expected expr
            pure (diverges f)

        Lam n vs b -> do
            slots <- get
            forM_ (S.toList (freeVars expr)) $ \v -> when (maybe False holdsLinear (M.lookup v slots)) $
                refuse (firstPos b <|> nodePos n) [iii|#{renderName v} is linear, so a function can't have it: it could be called more than once|]
            let (ps, r) = case (arrowOf expected, arrowOf (tidy (nodeType n))) of
                    (Just a@(ps', _), _) | length ps' == length vs -> a
                    (_, Just a)                                    -> a
                    _                                              -> ([], expected)
            _ <- scoped (nodePos n) [ (v, if isView p then Viewed p else Own p) | (v, p) <- zip vs ps ] (go r b)
            put slots
            pure False

        Let bs body
            | recursive -> do
                forM_ bs $ \(n, v, e) -> unless (isOrdinary (typeAt e)) $
                    refuse (nodePos n) [iii|#{renderName v} is linear, so it can't refer to itself|]
                scoped Nothing [ (v, Own (tidy (typeAt e))) | (_, v, e) <- bs ] $ do
                    forM_ bs $ \(_, _, e) -> go (tidy (typeAt e)) e
                    go expected body
            | otherwise -> do
                slots <- forM bs $ \(_, v, e) -> do
                    t <- marked e
                    _ <- go t e
                    pure (v, Own t)
                scoped (listToMaybe [ p | (n, _, _) <- bs, Just p <- [nodePos n] ]) slots (go expected body)
            where
            recursive = any (\(_, _, e) -> not (S.disjoint names (freeVars e))) bs
            names     = S.fromList [ v | (_, v, _) <- bs ]

        DataCon n c xs -> do
            let whole  = finalResult (tidy (nodeType n))
                fields = fieldsOf c whole
            if length xs < length fields
                then forM_ xs $ \x -> unless (isOrdinary (typeAt x)) $ partial x
                else unless (headIsLinear whole) $ forM_ xs $ \x -> unless (isOrdinary (typeAt x)) $
                    refuse (firstPos x <|> nodePos n) [iii|this is linear, so what it's put in has to be too: #{shown (typeAt x)}|]
            zipWithM_ go fields xs
            agrees expected expr
            pure False

        Case n s alts -> do
            let t       = tidy (typeAt s)
                viewing = any (isPView . fst) alts && not (isOrdinary t)
            if viewing
                then case s of
                    Term (Var m v) -> gets (M.lookup v) >>= \case
                        Just (Own t') -> do
                            modify' (M.insert v (Viewed t'))
                            before <- get
                            dead   <- alternatives n expected Viewing t' alts
                            if dead then put before else pure ()
                            modify' (M.insert v (Own t'))
                            pure dead
                        Just (Viewed t') -> alternatives n expected Viewing t' alts
                        _                -> usedUp m v
                    _ -> unnamed s
                else do
                    t' <- marked s
                    _  <- go t' s
                    alternatives n expected Owning t' alts

        BinOp n op a b -> do
            forM_ [a, b] $ \x -> unless (isOrdinary (typeAt x)) $
                refuse (firstPos x <|> nodePos n) [iii|an operator can't take something linear: #{shown (typeAt x)}|]
            _ <- go (tidy (typeAt a)) a
            before <- get
            _ <- go (tidy (typeAt b)) b
            end <- get
            when (op `elem` [And, Or]) $ forM_ (differ before end) $ \v ->
                refuse (firstPos b <|> nodePos n) [iii|#{renderName v} is used up here, which might not be evaluated|]
            pure False

    -- Each way through has to use up the same things, but for one that ends in an error.
    alternatives n expected how t alts = do
        start <- get
        ends  <- forM alts $ \(p, e) -> do
            put start
            slots <- patternSlots (firstPos e <|> nodePos n) how t p
            dead  <- scoped (firstPos e <|> nodePos n) slots (go expected e)
            left  <- get
            pure (firstPos e <|> nodePos n, dead, left)
        case [ (pos, left) | (pos, False, left) <- ends ] of
            []             -> pure True
            (_, left) : es -> do
                forM_ es $ \(pos, left') -> forM_ (differ left left') $ \v ->
                    refuse pos [iii|#{renderName v} is used up on one way through this, but not on another|]
                put left
                pure False

    -- What's owned is given away first, as what's viewed has to be there for the call.
    arguments (full, rest) = do
        forM_ rest $ \(_, x) -> unless (isOrdinary (typeAt x)) $ partial x
        forM_ (full <> rest) $ \(p, x) -> unless (looks p x) $ () <$ go p x
        forM_ full $ \(p, x) -> when (looks p x) $ case x of
            Term (Var n v) -> gets (M.lookup v) >>= \case
                Just Gone -> refuse (nodePos n) [iii|#{renderName v} is viewed by this call, but by then it's been used up|]
                _         -> pure ()
            _ -> unnamed x
        where
        looks p x = isView p && not (isOrdinary (typeAt x))

    -- A call's arguments, with the parameters that they're for, and those of a call that
    -- doesn't have all of its arguments yet.
    groups t = \case
        [] -> ([], [])
        xs -> case arrowOf t of
            Just (ps, r) | not (null ps), length xs >= length ps ->
                let (now, later) = splitAt (length ps) xs
                    (full, rest) = groups r later
                in (zip ps now <> full, rest)
            Just (ps, _) -> ([], zip ps xs)
            Nothing      -> ([], [ (tidy (typeAt x), x) | x <- xs ])

    partial x = refuse (firstPos x) [iii|a function that's given only some of its arguments can't hold something linear: #{shown (typeAt x)}|]

    unnamed x = refuse (firstPos x) [iii|this is only viewed, so nothing would use it up. It needs a name: #{shown (typeAt x)}|]

    usedUp n v = refuse (nodePos n) [iii|#{renderName v} has already been used up|]

    shown = renderType . withoutMarks

    diverges f = case f of
        _ | Just g <- arenaMark f -> diverges g
        Term (Var _ v)            -> endsProgram v
        _                         -> False

    isPView = \case
        PView _ _ -> True
        _         -> False

    holdsLinear = \case
        Own t    -> not (isOrdinary t)
        Viewed t -> not (isOrdinary t)
        Gone     -> True

    scoped pos vs check = do
        outer <- get
        put (M.fromList vs <> outer)
        dead  <- check
        ends  <- get
        unless dead $ forM_ vs $ \(v, _) -> case M.lookup v ends of
            Just (Own t) | not (isOrdinary t) -> refuse pos [iii|#{renderName v} isn't used up, and it's linear: #{shown t}|]
            _ -> pure ()
        let names = S.fromList (map fst vs)
        put (M.withoutKeys ends names <> M.restrictKeys outer names)
        pure dead

    differ a b = [ v | (v, (x, y)) <- M.toList (M.intersectionWith (,) a b), isGone x /= isGone y ]

    isGone = \case
        Gone -> True
        _    -> False

    patternSlots pos how t = \case
        PVar v       -> pure [(v, if how == Owning then Own t else Viewed t)]
        PWild        -> do
            unless (how == Viewing || isOrdinary t) $
                refuse pos [iii|_ can't be for something linear, as nothing would use it up: #{shown t}|]
            pure []
        PDataCon c ps -> parts c ps
        PView c ps    -> parts c ps
        POpen c ps    -> parts c ps
        PLitInt _     -> pure []
        PLitWord _    -> pure []
        where
        parts c ps = concat <$> sequence (zipWith (patternSlots pos how) (fieldsOf c t) ps)

    -- The types of a constructor's fields, given that of the whole. In something linear,
    -- what has the type itself in it is linear too.
    fieldsOf c t = case M.lookup c (sgFunctions sigs) of
        Just (Scheme _ s) | (fs, r) <- maybe ([], tidy s) id (arrowOf (tidy s)), (TyCon self, vs) <- spine r ->
            let raised = if headIsLinear t then withItself linear self else id
                su     = Subst (M.fromList (zip [ v | v <- map name vs ] (snd (spine t))))
            in map (tidy . substituteType su . raised) fs
        _ -> []
        where
        name = \case
            TyVar v -> v
            _       -> ""

    spine = flip along []
        where
        along t xs = case t of
            TyApp f x  -> along f (x : xs)
            TyNoSlot f -> along f xs
            TyMark _ f -> along f xs
            _          -> (t, xs)

    finalResult t = maybe t (finalResult . snd) (arrowOf t)

    -- A type variable is only for what's ordinary.
    instantiated n v = case M.lookup v (sgFunctions sigs) of
        Just (Scheme _ s) | hasLinear t -> do
            let g = withoutMarks (tidy s)
            case matchInstantiation (S.fromList (typeVarsInOrder g)) g t of
                Right su -> forM_ (listToMaybe [ (a, x) | (a, x) <- M.toList su, not (isOrdinary x) ]) $ \(a, x) ->
                    refuse (nodePos n) [iii|#{renderName v}'s type variable #{renderName a} is only for what's ordinary, and this is linear: #{shown x}|]
                Left _ -> refuse (nodePos n) [iii|can't tell what #{renderName v} does with what's linear in #{shown t}|]
        _ -> pure ()
        where
        t = tidy (withoutMarks (nodeType n))

    hasLinear = \case
        TyKind _ _   -> True
        TyArr ps _ r -> any hasLinear (r : ps)
        TyApp f x    -> hasLinear f || hasLinear x
        TyNoSlot t   -> hasLinear t
        TyMark _ t   -> hasLinear t
        _            -> False

    agrees expected e = do
        t <- marked e
        unless (agree expected t) $ refuse (firstPos e)
            "this function has to say view for just the same linear parameters as the type that's wanted here"

    -- An expression's type, with the marks that are known of it. Anything else has none.
    marked :: Expr Node Name -> M Ty
    marked e = case e of
        _ | Just f <- arenaMark e -> marked f
        Term (Var n v) -> gets (M.lookup v) >>= \slot -> pure $ case slot of
            Just (Own t)    -> t
            Just (Viewed t) -> t
            _ -> case M.lookup v (sgFunctions sigs) of
                Just (Scheme _ s) -> overlay (tidy s) (tidy (nodeType n))
                Nothing           -> tidy (nodeType n)
        App _ f xs     -> after (length xs) <$> marked f
        DataCon n c xs ->
            let whole = finalResult (tidy (nodeType n))
                rest  = drop (length xs) (fieldsOf c whole)
            in pure (if null rest then whole else TyArr rest mempty whole)
        _ -> pure (tidy (typeAt e))

    after k t = case arrowOf t of
        Just (ps, r) | k == 0         -> t
                     | k < length ps  -> TyArr (drop k ps) mempty r
                     | otherwise      -> after (k - length ps) r
        Nothing -> t

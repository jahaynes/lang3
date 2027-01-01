module TypeSystem.Linear ( checkLinear ) where

import Core.Expression
import Core.FreeVars         (freeVars)
import Core.Module           (Fun (..), InstanceDefn (..), Module (..), declaredInstance, dropFunction)
import Core.Position         (Located (..), Pos)
import TypeSystem.Common     (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.Reach      (Node (..), Reached (..), arenaMark, firstPos, typeAt)
import TypeSystem.Signatures (Name, Scheme (..), Signatures (..), Ty, arrowOf, fieldsOf, kindOf, overlay, tidy, writtenViews)
import TypeSystem.Types

import           Control.Applicative              ((<|>))
import           Control.Monad                    (forM, forM_, unless, when, zipWithM_)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (StateT, evalStateT, get, gets, modify', put)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe, isJust, listToMaybe)
import           Data.Set                         (Set)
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
-- A type variable is only for what's ordinary, unless its signature says Any a. Then it's
-- treated as linear, and it takes Drop a to drop it.
--
-- A function has nothing linear in it, so it can be called any number of times, or never.
-- One that's for a parameter that's a view (a -> b) can have views, and so all that can be
-- done with it there is to call it, or to give it to another such parameter.

data Slot
    = Own !Ty    -- ^ to be used up, if it's linear
    | Viewed !(Maybe Name) !Ty
      -- ^ someone else's, or this function's own, but for as long as a let view that's named
      -- here can use it
    | Gone

type M a = StateT (Map Name Slot) (Either (Located Name)) a

-- | How a pattern takes its scrutinee.
data How = Owning | Viewing
    deriving Eq

-- | Check a module, given it as it was written, for where things are, and as it was inferred.
checkLinear :: Signatures -> Module a Name -> Module b Name -> Reached -> Either (Located Name) ()
checkLinear sigs written typed reached = do
  forM_ (getInstances typed) $ \ins -> maybe (Right ()) (Left . Located (M.lookup (declaredInstance ins) (getPositions written)) . fromString) (wrongInstance sigs ins)
  forM_ [ d | d@(Fun f _) <- reachedFunctions reached, f /= dropFunction ] $ \(Fun f e) -> do
    let Scheme ctx t = fromMaybe (Scheme [] (writtenViews e (typeAt e))) (M.lookup f (sgFunctions sigs))
    unless (isOrdinary (anyIn sigs ctx) t) $ Left (Located (firstPos e) (fromString [iii|
        #{renderName f} is linear, but a top-level value is kept for any number of uses: it has to be a function|]))
    evalStateT (use sigs ctx (tidy t) e) mempty

-- | The type variables that might be linear. One that has a class that's only for ordinary
-- types isn't, whatever else is said of it.
anyIn :: Signatures -> [Pred Name] -> Set Name
anyIn sigs ctx = S.fromList [ v | Pred "Any" (TyVar v) <- ctx, not (or [ needsOrdinary c | Pred c (TyVar v') <- ctx, v' == v ]) ]
    where
    needsOrdinary c = or [ "Any" `notElem` asks | asks <- extended sigs c ]

-- | What a class extends, with Any and Drop, and what each of those does.
extended :: Signatures -> Name -> [[Name]]
extended sigs = go S.empty
    where
    go seen c = case M.lookup c (sgClasses sigs) of
        Just (supers, _, _) | c `S.notMember` seen -> supers : concatMap (go (S.insert c seen)) supers
        _                                          -> []

-- | Whether it can be used any number of times, given the variables that might not be. A
-- function can, whatever it takes.
isOrdinary :: Set Name -> Ty -> Bool
isOrdinary anys = go
    where
    go = \case
        TyVar v     -> v `S.notMember` anys
        TyKind _ _  -> False
        TyApp f x   -> go f && go x
        TyView t    -> not (isFunction t) && go t
        _           -> True

isFunction :: Ty -> Bool
isFunction = isJust . arrowOf

-- | Whether a parameter's type is view (a -> b), whose function can have views in it.
isLocal :: Ty -> Bool
isLocal t = isView t && isFunction t

-- | Whether it can be dropped. What's declared linear can't be, or anything with that in it.
canDrop :: Signatures -> [Pred Name] -> Ty -> Bool
canDrop sigs ctx = go S.empty
    where
    anys = anyIn sigs ctx

    go seen = \case
        TyVar v    -> v `S.notMember` anys || or [ c == "Drop" || any ("Drop" `elem`) (extended sigs c) | Pred c (TyVar v') <- ctx, v == v' ]
        TyKind k c
            | k /= linear                 -> False
            | c `S.member` sgLinears sigs -> False
            | c `S.member` seen           -> True
            | otherwise                   -> maybe False (\(vs, dcs) -> all (field seen c vs) (concat dcs)) (M.lookup c (sgTypes sigs))
        -- What's ordinary has nothing linear in it, and nothing would free that if it did.
        t@(TyApp f x)
            | headIsOrdinary f -> isOrdinary anys t
            | otherwise        -> go seen f && go seen x
        TyView t -> go seen t
        _          -> True

    headIsOrdinary = \case
        TyApp f _ -> headIsOrdinary f
        TyCon c   -> c /= "Int"   -- which stands for a variable: see field
        _         -> False

    -- What its own variables stand for is asked of the types that it's given.
    field seen c vs = go (S.insert c seen) . substituteType (Subst (M.fromList [ (v, typeInt) | v <- vs ])) . withItself linear c . tidy . withoutMarks

-- | Whether a type has a class, given that inference has found it an instance: that
-- everything the instance is given is as ordinary as it asks.
provides :: Signatures -> [Pred Name] -> Name -> Ty -> Bool
provides sigs ctx = go
    where
    anys = anyIn sigs ctx

    go c t
        | c == "Any"        = True
        | c == "Drop"       = canDrop sigs ctx t
        | isOrdinary anys t = True
        | Just (k, args) <- splitTyCon t = case M.lookup (c, k) (sgInstances sigs) of
            Nothing          -> False
            Just (vs, asked) -> and [ (isOrdinary anys x || v `S.member` anyIn sigs asked) && and [ go c' x | Pred c' (TyVar v') <- asked, v' == v ]
                                    | (v, x) <- zip vs args ]
        | otherwise         = True

-- | What's wrong with an instance: a class is only for ordinary types unless it says Any,
-- and the type has to have all that the class extends.
wrongInstance :: Signatures -> InstanceDefn Name -> Maybe String
wrongInstance sigs (InstanceDefn ctx c t _)
    | "Any" `notElem` supers, not (isOrdinary (anyIn sigs ctx) t') = Just [iii|
        #{described} can't have an instance, as it's linear, or might be: #{renderName c} is only for ordinary
        types, unless it's declared with class Any a => #{renderName c} a|]
    | s : _ <- [ s | s <- supers, not (provides sigs ctx s t') ] = Just [iii|
        the instance of #{renderName c} for #{described} needs #{renderName s} for just as many types, as #{renderName c} extends it|]
    | otherwise = Nothing
    where
    t'        = tidy t
    described = renderType t'
    supers    = maybe [] (\(ss, _, _) -> ss) (M.lookup c (sgClasses sigs))

headIsLinear :: Ty -> Bool
headIsLinear = (== Just linear) . kindOf

isView :: Ty -> Bool
isView = \case
    TyView _   -> True
    _          -> False

-- | Whether two types, which are the same but for their marks, say view for the same
-- parameters. It only matters for what's linear.
agree :: Set Name -> Ty -> Ty -> Bool
agree anys = go
    where
    go a b = case (a, b) of
        (TyView t, _)                -> go t b
        (_, TyView t)                -> go a t
        (TyArr ps _ r, TyArr ps' _ r') -> and (zipWith parameter ps ps') && go r r'
        (TyApp f x, TyApp f' x')       -> go f f' && go x x'
        _                              -> True

    parameter p p' = ((isOrdinary anys p && isOrdinary anys p') || isView p == isView p') && go p p'

refuse :: Maybe Pos -> String -> M a
refuse pos = lift . Left . Located pos . fromString

-- | What a call never comes back from.
endsProgram :: Name -> Bool
endsProgram = (`elem` ["Core.Error.error", "Core.Error.undefined"])

-- | Check an expression whose value is used, given its type, with the marks that it's to
-- have. Gives whether it never gets to its end, in which case nothing need be used up.
use :: Signatures -> [Pred Name] -> Ty -> Expr Node Name -> M Bool
use sigs ctx = go
    where
    anys     = anyIn sigs ctx
    ordinary = isOrdinary anys

    go :: Ty -> Expr Node Name -> M Bool
    go expected expr = case expr of

        _ | Just f <- arenaMark expr -> go expected f

        Term (Var n v) -> do
            gets (M.lookup v) >>= \case
                Just (Own t) | not (ordinary t) -> modify' (M.insert v Gone)
                Just (Viewed by t) | not (ordinary t) -> refuse (nodePos n) $ case by of
                    Just f | not (isLocal t) -> [iii|
                        #{renderName v} is only viewed here, so it can't be used up: #{renderName f} views it,
                        until the end of the block that has let view #{renderName f}
                    |]
                    _ -> [iii|#{renderName v} is only viewed here, so it can't be used up|]
                Just Gone -> usedUp n v
                Just _    -> pure ()
                Nothing   -> unless (endsProgram v) (instantiated n v)
            agrees expected expr
            pure (v == "Core.Error.undefined")

        Term _ -> pure False

        App _ f [] -> go expected f

        -- With @a on it, a constructor is applied as a function is.
        App n f xs | Just (DataCon _ c ys) <- arenaMark f -> go expected (DataCon n c (ys <> xs))

        App _ f xs -> do
            t     <- marked f
            local <- localFunction f
            let args = groups t xs
            case local of
                Just v | not (null (snd args)) || arity t > length xs -> refuse (firstPos f) [iii|#{renderName v} is only viewed here, so it has to be given all of its arguments|]
                       | otherwise                                     -> pure ()
                Nothing                                                -> () <$ go t f
            arguments args
            agrees expected expr
            pure (diverges f)

        Lam n vs b -> do
            slots <- get
            forM_ (S.toList (freeVars expr)) $ \v -> forM_ (M.lookup v slots) $ \slot -> when (holdsLinear slot) $ case slot of
                Gone | isLocal expected -> usedUp n v
                _    | isLocal expected -> modify' (M.adjust onlyViewed v)
                _ -> refuse (firstPos b <|> nodePos n) $ if maybe False isLocal (slotType slot)
                        then [iii|#{renderName v} is only viewed here, so a function can't have it, unless it's for a parameter that's a view (a -> b), or it's named by a let view|]
                        else [iii|#{renderName v} is linear, so a function can't have it: it could be called more than once. If it only views it, let view can name it|]
            let (ps, r) = case (arrowOf expected, arrowOf (tidy (nodeType n))) of
                    (Just a@(ps', _), _) | length ps' == length vs -> a
                    (_, Just a)                                    -> a
                    _                                              -> ([], expected)
            forM_ (zip3 (viewedParams vs b) vs ps) $ \(written, v, p) -> when (written && not (isView p) && not (ordinary p && ordinary (TyView p))) $
                refuse (nodePos n) [iii|#{renderName v} is only viewed by this function, but what's wanted here is one that uses it up|]
            _ <- scoped (nodePos n) [ (v, if isView p then Viewed Nothing p else Own p) | (v, p) <- zip vs ps ] (go r b)
            put slots
            pure False

        -- What the function has in it is only viewed until it's out of scope: the proof's lend.
        Let [(n, v, e)] (Case _ (Term (Var _ v')) [(PViewed, body)]) | v == v' -> do
            slots <- get
            let lent = M.filterWithKey (\x slot -> x /= v && owned slot) (M.restrictKeys slots (freeVars e))
                t    = TyView (written e)
            modify' (M.map (viewedBy v) lent `M.union`)
            dead <- scoped (nodePos n) [(v, Viewed Nothing t)] (go t e *> go expected body)
            modify' (lent `M.union`)
            pure dead

        Let bs body
            | recursive -> do
                forM_ bs $ \(n, v, e) -> unless (ordinary (typeAt e)) $
                    refuse (nodePos n) [iii|#{renderName v} is linear, so it can't refer to itself|]
                scoped Nothing [ (v, Own (written e)) | (_, v, e) <- bs ] $ do
                    forM_ bs $ \(_, _, e) -> go (written e) e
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
                fields = fieldsOf sigs c whole
            case kindOf whole of
                Just k | k /= linear -> refuse (nodePos n) "this would have to be of the same kind as something that's only viewed, which could be ordinary or linear"
                _                    -> pure ()
            if length xs < length fields
                then forM_ xs $ \x -> unless (ordinary (typeAt x)) $ partial x
                else pure ()
            -- Those that it hasn't been given yet too, as when it's a function's argument.
            unless (headIsLinear whole) $ do
                forM_ xs $ \x -> unless (ordinary (typeAt x)) $ held (firstPos x <|> nodePos n) (typeAt x)
                forM_ (drop (length xs) fields) $ \t -> unless (ordinary t) $ held (nodePos n) t
            zipWithM_ go fields xs
            agrees expected expr
            pure False

        Case _ _ [(PViewed, e)] -> go expected e

        Case n s alts -> do
            let t       = tidy (typeAt s)
                viewing = any (isPView . fst) alts && not (ordinary t)
            if viewing
                then case s of
                    Term (Var m v) -> gets (M.lookup v) >>= \case
                        Just (Own t') -> do
                            modify' (M.insert v (Viewed Nothing t'))
                            before <- get
                            dead   <- alternatives n expected Viewing t' alts
                            if dead then put before else pure ()
                            modify' (M.insert v (Own t'))
                            pure dead
                        Just (Viewed _ t') -> alternatives n expected Viewing t' alts
                        _                -> usedUp m v
                    _ -> unnamed s
                else do
                    t' <- marked s
                    _  <- go t' s
                    alternatives n expected Owning t' alts

        -- Comparing Bytes only looks at them.
        BinOp _ op a b | op `elem` [Equals, LtEq], tidy (typeAt a) == typeLinearBytes -> do
            forM_ [a, b] $ \case
                Term (Var n v) -> gets (M.lookup v) >>= \case
                    Just Gone -> usedUp n v
                    _         -> pure ()
                x -> unnamed x
            pure False

        BinOp n op a b -> do
            forM_ [a, b] $ \x -> unless (ordinary (typeAt x)) $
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
        forM_ rest $ \(p, x) -> do
            unless (ordinary (typeAt x)) $ partial x
            () <$ go (kept p) x
        forM_ full $ \(p, x) -> unless (looks p x) $ () <$ go p x
        forM_ full $ \(p, x) -> when (looks p x) $ case x of
            Lam {} -> () <$ go p x
            Term (Var n v) -> gets (M.lookup v) >>= \case
                Just Gone                                 -> refuse (nodePos n) [iii|#{renderName v} is viewed by this call, but by then it's been used up|]
                Just (Viewed _ t) | isLocal t               -> agrees p x
                _               | isLocal p               -> () <$ go p x
                                | otherwise               -> pure ()
            _ -> unnamed x
        where
        looks p x = case x of
            Lam {}        -> isLocal p
            Term (Var {}) -> isView p && (isLocal p || not (ordinary (typeAt x)))
            _             -> isView p && not (ordinary (typeAt x))

        -- What isn't called yet is kept until it is, so it can't have views in it.
        kept p = if isLocal p then withoutMark p else p

        withoutMark = \case
            TyView t -> withoutMark t
            t          -> t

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

    held pos t = refuse pos [iii|this is linear, so what it's put in has to be too: #{shown t}|]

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

    -- A function that can have views in it, which is only ever a variable.
    localFunction = \case
        f | Just g <- arenaMark f -> localFunction g
        Term (Var _ v) -> gets (M.lookup v) >>= \case
            Just (Viewed _ t) | isLocal t -> pure (Just v)
            _                           -> pure Nothing
        _ -> pure Nothing

    owned = \case
        Own t -> not (ordinary t)
        _     -> False

    viewedBy f = \case
        Own t -> Viewed (Just f) t
        slot  -> slot

    onlyViewed = \case
        Own t -> Viewed Nothing t
        slot  -> slot

    slotType = \case
        Own t    -> Just t
        Viewed _ t -> Just t
        Gone     -> Nothing

    holdsLinear = \case
        Own t    -> not (ordinary t)
        Viewed _ t -> not (ordinary t)
        Gone     -> True

    scoped pos vs check = do
        outer <- get
        put (M.fromList vs <> outer)
        dead  <- check
        ends  <- get
        unless dead $ forM_ vs $ \(v, _) -> case M.lookup v ends of
            Just (Own t) | not (ordinary t) -> refuse pos [iii|#{renderName v} isn't used up, and it's linear: #{shown t}|]
            _ -> pure ()
        let names = S.fromList (map fst vs)
        put (M.withoutKeys ends names <> M.restrictKeys outer names)
        pure dead

    differ a b = [ v | (v, (x, y)) <- M.toList (M.intersectionWith (,) a b), isGone x /= isGone y ]

    isGone = \case
        Gone -> True
        _    -> False

    patternSlots pos how t = \case
        PVar v       -> pure [(v, if how == Owning then Own t else Viewed Nothing t)]
        PViewed      -> pure []
        PWild        -> do
            unless (how == Viewing || ordinary t) $
                refuse pos [iii|_ can't be for something linear, as nothing would use it up: #{shown t}|]
            pure []
        PDataCon c ps -> parts c ps
        PView c ps    -> parts c ps
        POpen c ps    -> parts c ps
        PLitInt _     -> pure []
        PLitWord _    -> pure []
        where
        parts c ps = concat <$> sequence (zipWith (patternSlots pos how) (fieldsOf sigs c t) ps)

    finalResult t = maybe t (finalResult . snd) (arrowOf t)

    -- A type variable is only for what's ordinary, unless its signature says Any.
    instantiated n v = case M.lookup v (sgFunctions sigs) of
        Just (Scheme says s) | hasLinear t -> do
            let g = withoutMarks (tidy s)
            case matchInstantiation (S.fromList (typeVarsInOrder g)) g t of
                Right su -> do
                    let container = [ c | Just (_, cv, _) <- [M.lookup v (sgMethods sigs)], Just c <- [M.lookup cv su] ]
                        asked     = foldr elementsOf says container
                    forM_ [ (c, x) | c <- container, Pred e (TyVar a) <- says, e == anyElement, Pred "Any" (TyVar a) `notElem` asked
                                   , Just x <- [M.lookup a su], not (ordinary x) ] $ \(c, x) ->
                        refuse (nodePos n) $ if isJust (splitTyCon c)
                            then [iii|#{renderName v} is used on #{shown c} here, which is ordinary, so it can't have anything linear in it: #{shown x}. A linear one can|]
                            else [iii|#{renderName v} is used on #{shown c} here, which could be ordinary, so it can't have in it what is linear, or might be: #{shown x}|]
                    forM_ [ (a, x) | (a, x) <- M.toList su, a `S.notMember` anyIn sigs asked, not (ordinary x) ] $ \(a, x) ->
                        refuse (nodePos n) [iii|#{renderName v}'s type variable #{renderName a} is only for what's ordinary, and this is linear, or might be: #{shown x}|]
                    forM_ [ (c, x) | Pred c (TyVar a) <- asked, Just x <- [M.lookup a su], not (provides sigs ctx c x) ] $ \(c, x) ->
                        refuse (nodePos n) $ if c == "Drop"
                            then [iii|#{renderName v} needs Drop, and this can't be dropped, so it has to be used up: #{shown x}|]
                            else [iii|#{renderName v} needs #{renderName c}, and this has an instance only for what's ordinary: #{shown x}|]
                Left _ -> refuse (nodePos n) [iii|can't tell what #{renderName v} does with what's linear in #{shown t}|]
        _ -> pure ()
        where
        t = tidy (withoutMarks (nodeType n))

    hasLinear = \case
        TyKind _ _   -> True
        TyVar v      -> v `S.member` anys
        TyArr ps _ r -> any hasLinear (r : ps)
        TyApp f x    -> hasLinear f || hasLinear x
        TyView t   -> hasLinear t
        _            -> False

    agrees expected e = do
        t <- marked e
        unless (agree anys expected t) $ refuse (firstPos e)
            "this function has to say view for just the same linear parameters as the type that's wanted here"

    -- An expression's type, with the marks that are known of it. Anything else has none.
    marked :: Expr Node Name -> M Ty
    marked e = case e of
        _ | Just f <- arenaMark e -> marked f
        Term (Var n v) -> gets (M.lookup v) >>= \slot -> pure $ case slot of
            Just (Own t)    -> t
            Just (Viewed _ t) -> t
            _ -> case M.lookup v (sgFunctions sigs) of
                Just (Scheme says s) -> overlay (plainly (anyIn sigs says) (tidy s)) (tidy (nodeType n))
                Nothing           -> tidy (nodeType n)
        App _ f xs     -> after (length xs) <$> marked f
        DataCon n c xs ->
            let whole = finalResult (tidy (nodeType n))
                rest  = drop (length xs) (fieldsOf sigs c whole)
            in pure (if null rest then whole else TyArr rest mempty whole)
        _ -> pure (written e)

    -- What's of a plain a can be kept, even from a view a, so a function there can't have views
    -- in it. With the view left on, it would be a view (b -> c), which can:
    --
    --     back : view a -> a
    --     let view g = \n. look file + n
    --     back g
    plainly any' = \case
        TyView (TyVar a) | a `S.notMember` any' -> TyVar a
        TyView t      -> TyView (plainly any' t)
        TyArr ps e t  -> TyArr (map (plainly any') ps) e (plainly any' t)
        TyApp f x     -> TyApp (plainly any' f) (plainly any' x)
        t             -> t

    -- With the views that are written on it, if it's a lambda.
    written e = writtenViews e (tidy (typeAt e))

    after k t = case arrowOf t of
        Just (ps, r) | k == 0         -> t
                     | k < length ps  -> TyArr (drop k ps) mempty r
                     | otherwise      -> after (k - length ps) r
        Nothing -> t

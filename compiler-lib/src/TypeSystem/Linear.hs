module TypeSystem.Linear ( checkLinear ) where

import Core.Expression
import Core.FreeVars          (freeVars)
import Core.Module            (Fun (..), InstanceDefn (..), Module (..), declaredInstance, instanceHead)
import Core.Position          (Located (..), Pos)
import TypeSystem.Classes     (renderPred)
import TypeSystem.Common      (Subst (..), substituteType, typeVarsInOrder)
import TypeSystem.Holds       (Holds, holdsOf, isLinear)
import TypeSystem.Reach       (Node (..), Reached (..), at, firstPos, new, typeAt)
import TypeSystem.Reach.Calls (keptBy)
import TypeSystem.Reach.Parts (Parts (direct, opaque), partsOf)
import TypeSystem.Signatures  (InstanceOf (..), Name, Scheme (..), Signatures (..), Ty, arrowOf, isVar, matching, methodOf, plain)
import TypeSystem.Types

import           Control.Monad                    (forM_, unless, when, zipWithM)
import           Control.Monad.Trans.State.Strict (State, execState, get, gets, modify')
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe, isJust)
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (fromString)
import           Data.String.Interpolate          (iii)

-- Whether each linear value is used up once, so that open can free its node.
--
-- A linear value has one holder. Using it anywhere uses it up, by giving it to
-- something else to hold: a call, a constructor, a result, or open. Viewing it
-- doesn't, whether that's by view, or as an argument that a function's type says
-- it only views. Then nothing it's viewed by can keep it, as 'TypeSystem.Reach'
-- has checked, but for a function: a lambda can view what it captures, and so
-- can't be used once that's been used up.
--
-- What has something linear in it is linear too: see 'TypeSystem.Holds'. A type
-- variable could stand for something linear if it's marked once, and then the
-- function treats what's of its type as linear, and a List of that.

data Holding
    = Owned     -- ^ linear, to be used up
    | Viewed    -- ^ linear, but someone else's
    | Ordinary
        deriving (Eq, Show)

data Local =
    Local { ident   :: !Int
          , holding :: !Holding
          , localTy :: !Ty
          , reaches :: !(Set Int)
            -- ^ the linear values that it could still view, if it's a function,
            -- or has one, or is part of one
          , within  :: !(Set Int)
            -- ^ those of them that what's in it could view, whatever it's part of:
            -- all of them, but for what it's part of
          , depth   :: !Int
          }

data Env =
    Env { locals :: !(Map Name Local)
        , level  :: !Int  -- ^ how many lambdas this is in
        , sigs   :: !Signatures
        , once   :: !(Set Name)
        , holds  :: !(Holds Name)
        , trying :: !Bool
          -- ^ whether this is to see if it can be used with something linear. Then
          -- what it gives can view that still, as whoever uses it knows from its type.
        , mayKeepOwn :: ![Bool]
          -- ^ which of the parameters of the top-level function that this is, if it's
          -- one, its result can still view, as its type says so to whoever calls it
        }

data Checking =
    Checking { next   :: !Int
             , gone   :: !(Set Int)  -- ^ those that have been used up
             , called :: !(Map Int Name)
             , errors :: ![Located Name]
             }

type M a = State Checking a

data Want = Keep | Look
    deriving Eq

complain :: Maybe Pos -> String -> M ()
complain pos why = modify' (\c -> c { errors = Located pos (fromString why) : errors c })

-- | Check a module. What's opened is then only nodes of linear types. The signatures
-- are then also of what its functions can view.
checkLinear :: Signatures -> Module a Name -> Reached -> Either (Located Name) (Reached, Signatures)
checkLinear given typed reached
    | S.null (sgLinear known), M.null (sgOnce known), all (S.null . marks) instances, not (any (\(Fun f e) -> opens e || not (S.null (views known f))) funs) = Right (reached, known)
    | e : _ <- concatMap superclasses instances ++ concatMap check funs = Left e
    | otherwise = Right (reached { reachedFunctions = [ Fun f (settle known kinds (M.findWithDefault mempty f (sgOnce known) <> M.findWithDefault mempty f headOnce) e) | Fun f e <- funs ] }, known)
    where
    known     = viewing given funs
    funs      = reachedFunctions reached
    instances = getInstances typed

    kinds = holdsIn known

    -- Whatever uses an instance's method goes by the class's type for it.
    check fun@(Fun f _) = errorsOf False (f `S.notMember` ofInstances) known kinds (M.findWithDefault mempty f headOnce <> M.findWithDefault mempty f promised) fun

    ofInstances = S.fromList [ f | InstanceDefn _ _ _ ms <- instances, (_, f) <- ms ]

    -- Whatever uses a method doesn't know which instance's it is, so they all have to
    -- only view what the class says that they do.
    promised = M.fromList [ (f, methodViews c t m f) | InstanceDefn _ c t ms <- instances, (m, f) <- ms ]

    methodViews c t m f = fromMaybe mempty $ do
        (m', (_, v, _)) <- methodOf (sgMethods known) c m
        Scheme _ s      <- M.lookup m' (sgFunctions known)
        Scheme _ has    <- M.lookup f (sgFunctions known)
        let own      = [ x | x <- S.toList (views known m'), x /= v ]
            apart    = substituteType (Subst (M.fromList [ (x, TyVar ("own$" <> x)) | x <- typeVarsInOrder s, x /= v ])) s
            Subst su = matching (plain (substituteType (Subst (M.singleton v t)) apart)) (plain has)
        pure (S.fromList [ x' | x <- own, Just (TyVar x') <- [M.lookup ("own$" <> x) su] ])

    -- An instance's methods have to use what's marked once in its head just once.
    headOnce = M.fromList [ (f, headVars c t (marks ins) m f) | ins@(InstanceDefn _ c t ms) <- instances, (m, f) <- ms ]

    marks (InstanceDefn _ c t _) = maybe mempty inOnce (M.lookup (c, instanceHead t) (sgInstances known))

    -- Whatever can use an instance can use its superclasses' too.
    superclasses ins@(InstanceDefn _ c t _) =
        [ Located (M.lookup (declaredInstance ins) (getPositions typed)) $ fromString [iii|
              instance #{renderPred (Pred c t)} has #{renderName v} marked once,
              so its superclass's instance #{renderPred (Pred s t)} has to as well
          |]
        | (supers, _, _) <- maybe [] pure (M.lookup c (sgClasses known)), s <- supers
        , Just own   <- [M.lookup (c, instanceHead t) (sgInstances known)]
        , Just super <- [M.lookup (s, instanceHead t) (sgInstances known)]
        , (TyVar v, theirs) <- zip (inHead own) (map Just (inHead super) <> repeat Nothing)
        , v `S.member` inOnce own, not (maybe False (markedIn super) theirs) ]

    headVars c t marked m f = fromMaybe mempty $ do
        (m', (_, v, _)) <- methodOf (sgMethods known) c m
        Scheme _ s      <- M.lookup m' (sgFunctions known)
        Scheme _ has    <- M.lookup f (sgFunctions known)
        let apart   = substituteType (Subst (M.fromList [ (x, TyVar ("head$" <> x)) | x <- S.toList marked ])) t
            Subst su = matching (plain (substituteType (Subst (M.singleton v apart)) s)) (plain has)
        pure (S.fromList [ x' | (x, TyVar x') <- M.toList su, "head$" `C8.isPrefixOf` x ])

markedIn :: InstanceOf -> Ty -> Bool
markedIn ins = \case
    TyVar v -> v `S.member` inOnce ins
    _       -> False

errorsOf :: Bool -> Bool -> Signatures -> Holds Name -> Set Name -> Fun (Expr Node Name) Name -> [Located Name]
errorsOf try byItsType known kinds extra (Fun f e)
    | f == "Core.Allocator.leave" = []
    | otherwise = reverse (errors (execState check (Checking 0 mempty mempty [])))
    where
    t   = maybe (typeAt e) (\(Scheme _ s) -> plain s) (M.lookup f (sgFunctions known))
    env = Env mempty 0 known (M.findWithDefault mempty f (sgOnce known) <> extra) kinds try []
    told = if byItsType then keptBy known (M.lookup f (sgFunctions known)) t t else []

    check = case e of
        Lam {} -> () <$ expr env { mayKeepOwn = told } Keep (Just t) e
        _ | linear env t, not (shareable mempty e) ->
              complain (firstPos e) "a top-level value can be used any number of times, so it can't be linear, unless it's a constructor with no fields"
          | otherwise -> () <$ expr env Keep (Just t) e

-- | A constructor with no fields has nothing to free, and nor has a top-level
-- value that's linear, as that's all it can be.
shareable :: Map Name Local -> Expr Node Name -> Bool
shareable here = \case
    DataCon _ _ []  -> True
    Term (Var _ v)  -> v `M.notMember` here
    _               -> False

linear :: Env -> Ty -> Bool
linear env = isLinear (holds env) (once env)

holdsIn :: Signatures -> Holds Name
holdsIn known = holdsOf (sgLinear known) (M.map (fmap concat) (sgTypes known))

-- | Whether a type is linear, or is given one that is.
involves :: Env -> Ty -> Bool
involves env t = linear env t || case t of
    TyApp f x    -> involves env f || involves env x
    TyMark _ x   -> involves env x
    TyNoSlot x   -> involves env x
    TyArr ps _ r -> any (involves env) (r : ps)
    _            -> False

-- | Whether a value of a type could have a function in it, as anything of a type
-- variable's type could.
functional :: Env -> Ty -> Bool
functional env t = opaque parts || any isVar (S.toList (direct parts))
    where
    parts = partsOf (sigs env) t

viewed :: Ty -> Bool
viewed = \case
    TyMark View _    -> True
    TyMark ViewAll _ -> True
    TyMark _ t       -> viewed t
    _                -> False

-- | An expression's type, with the marks of whatever function it is. A Case's or a
-- Let's has none, so what those give has to be checked against this: see 'sameMarks'.
markedType :: Env -> Expr Node Name -> Ty
markedType env e = case e of
    Term (Var n v)
        | Just l <- M.lookup v (locals env)                   -> localTy l
        | Just (Scheme _ d) <- M.lookup v (sgFunctions (sigs env)) -> declared d n
    DataCon n c [] | Just (Scheme _ d) <- M.lookup c (sgFunctions (sigs env)) -> declared d n
    App _ (Term (Var _ a)) [_, f] | a == at -> markedType env f
    App n f xs -> case arrowOf (markedType env f) of
        Just (ps, r) | length xs < length ps -> TyArr (drop (length xs) ps) mempty r
                     | otherwise             -> r
        Nothing -> plain (nodeType n)
    _ -> plain (typeAt e)
    where
    declared d n = plain (substituteType (matching d (nodeType n)) d)

name :: Int -> M String
name k = gets (maybe "it" printed . M.lookup k . called)
    where
    printed v | any (`elem` ("$_" :: String)) (renderName v) = "an argument"
            | otherwise                                    = renderName v

-- | What an expression gives could still view these, and they mustn't have been
-- used up by now.
still :: Maybe Pos -> Set Int -> M ()
still pos ks = do
    used <- gets gone
    forM_ (take 1 (S.toList (ks `S.intersection` used))) $ \k -> do
        v <- name k
        complain pos [iii|#{v} is still needed here, but it's been used up|]

-- | Check an expression, and give the linear values that what it gives could
-- still view.
expr :: Env -> Want -> Maybe Ty -> Expr Node Name -> M (Set Int)
expr env want expected e = do
    sameMarks
    case e of

        Term (Var n v) | Just l <- M.lookup v (locals env) -> local n v l
                       | otherwise -> mempty <$ instantiated n v

        Term _ -> pure mempty

        App _ f [] -> expr env want expected f

        App _ (Term (Var _ a)) [_, f] | a == at -> expr env Keep Nothing f

        App n f xs -> do
            let ps      = maybe [] fst (arrowOf (markedType env f))
                partial = length xs < maybe (length xs) (length . fst) (arrowOf (typeAt f))
            forgotten n
            tf <- expr env Keep (Just (markedType env (marked f))) (marked f)
            ts <- zipWithM (argument n partial) (map Just ps <> repeat Nothing) xs
            still (nodePos n) (tf <> S.unions ts)
            let kept = tf <> S.unions [ t | (t, True) <- zip (zipWith contents xs ts) (if partial then repeat True else keeping (marked f)) ]
            pure (if partial || functional env (nodeType n) then kept else mempty)

        Lam n vs b -> do
            let t       = fromMaybe (plain (nodeType n)) expected
                (ps, r) = case arrowOf t of
                              Just (ps', r') | length ps' == length vs -> (ps', Just r')
                              _ -> maybe ([], Nothing) (fmap Just) (arrowOf (plain (nodeType n)))
                inner   = env { level = level env + 1, mayKeepOwn = [] }
            ls <- zipWithM (\v p -> (,) v <$> if linear env p then linearLocal inner (if viewed p then Viewed else Owned) p v mempty mempty
                                                              else ordinary inner p mempty) vs ps
            result <- expr inner { locals = M.fromList ls <> locals env } Keep r b
            mapM_ (usedUp (nodePos n)) ls
            let own = S.fromList [ ident l | (_, l) <- ls ]
            forM_ (take 1 [ v | ((v, l), told) <- zip ls (mayKeepOwn env <> repeat False), not (trying env || told), holding l == Viewed, ident l `S.member` result ]) $ \v ->
                complain (nodePos n) [iii|#{renderName v} is only viewed here, but what this gives could still need it|]
            still (nodePos n) result
            pure ((captured (freeVars e)) S.\\ own)

        Let [(_, tmp, App _ (Term (Var _ f)) _)] body | f == new -> do
            l <- ordinary env typeInt mempty
            expr env { locals = M.insert tmp l (locals env) } want expected body

        Let bs body
            | any (`S.member` foldMap (\(_, _, x) -> freeVars x) bs) [ v | (_, v, _) <- bs ] -> do
                let held = captured (foldMap (\(_, _, x) -> freeVars x) bs)
                ls <- traverse (\(n, v, x) -> do
                          when (linear env (nodeType n)) $ complain (nodePos n) [iii|#{renderName v} is linear, so it can't refer to itself|]
                          (,) v <$> ordinary env (plain (typeAt x)) held) bs
                let env' = env { locals = M.fromList ls <> locals env }
                mapM_ (\(_, _, x) -> expr env' Keep (Just (plain (typeAt x))) x) bs
                expr env' want expected body
            | otherwise -> scoped bs env
            where
            scoped [] env' = expr env' want expected body
            scoped ((n, v, x) : rest) env' = do
                t <- expr env' Keep (Just (markedType env' x)) x
                l <- if linear env (typeAt x) then linearLocal env' Owned (plain (typeAt x)) v t t
                                              else ordinary env' (markedType env' x) t
                result <- scoped rest env' { locals = M.insert v l (locals env') }
                usedUp (nodePos n) (v, l)
                still (nodePos n) (S.filter (== ident l) result)
                pure result

        DataCon n c xs -> do
            let Scheme _ ct     = fromMaybe (Scheme [] (TyCon c)) (M.lookup c (sgFunctions (sigs env)))
                (fields, whole) = fromMaybe ([], ct) (arrowOf (plain ct))
                resultType      = case plain (nodeType n) of
                                      TyArr _ _ r | length xs < length fields -> r
                                      r                                       -> r
                fields'         = map (plain . substituteType (matching whole resultType)) fields
            unless (null xs) (forgotten n)
            ts <- zipWithM (argument n (length xs < length fields)) (map Just fields') xs
            still (nodePos n) (S.unions ts)
            pure (S.unions ts)

        Case n s alts -> do
            let opening = any (isOpen . fst) alts
                t       = plain (typeAt s)
                isLin   = linear env t
            when (opening && not isLin) $ complain (nodePos n) [iii|only something linear can be opened, and this is of type #{renderType t}|]
            ts <- expr env (if isLin && not opening then Look else Keep) (Just t) s
            start <- get
            ways  <- mapM (\(p, b) -> do
                         modify' (\c -> c { gone = gone start })
                         ls <- bindings (nodePos n) (if opening then Owned else Viewed) t ts (maybe ts within (localOf s)) p env
                         r  <- expr env { locals = M.fromList ls <> locals env } want expected b
                         mapM_ (usedUp (nodePos n)) ls
                         used <- gets gone
                         pure (r, S.filter (< next start) used, stops b)) alts
            let ends = [ used | (_, used, False) <- ways ]
                some = S.unions ends
            forM_ (take 1 (S.toList (S.unions [ some S.\\ used | used <- ends ]))) $ \k -> do
                v <- name k
                complain (nodePos n) [iii|#{v} is used up by some of these alternatives, but not by others|]
            modify' (\c -> c { gone = if null ends then S.unions [ used | (_, used, _) <- ways ] else some })
            pure (S.unions [ r | (r, _, _) <- ways ])

        BinOp n op a b -> do
            _     <- expr env Keep Nothing a
            start <- gets gone
            _     <- expr env Keep Nothing b
            end   <- gets gone
            when (op `elem` [And, Or] && end /= start) $
                complain (nodePos n) "this may not be evaluated, so it can't use up anything linear"
            pure mempty

    where
    isOpen = \case
        POpen _ _ -> True
        _         -> False

    marked = \case
        App _ (Term (Var _ a)) [_, f] | a == at -> f
        f                                       -> f

    -- Only viewing something new would lose it.
    forgotten n = when (want == Look && linear env (nodeType n)) $
        complain (nodePos n) "this is linear, but it's only viewed, so nothing would use it up: name it with let, to use it up afterwards"

    local n v l = do
        still (nodePos n) (S.delete (ident l) (reaches l))
        used <- gets (S.member (ident l) . gone)
        case holding l of
            Ordinary -> pure (reaches l)
            _ | used -> mempty <$ complain (nodePos n) [iii|#{renderName v} has already been used up|]
            Viewed | want == Look -> pure (S.insert (ident l) (reaches l))
                   | otherwise    -> mempty <$ complain (nodePos n) [iii|#{renderName v} is only viewed here, so it can't be used up|]
            Owned | want == Look         -> pure (S.insert (ident l) (reaches l))
                  | depth l /= level env -> mempty <$ complain (nodePos n) [iii|a function can only view #{renderName v}, as it could be called more than once|]
                  | otherwise            -> reaches l <$ modify' (\c -> c { gone = S.insert (ident l) (gone c) })

    captured vs = S.unions [ if holding l == Ordinary then reaches l else S.insert (ident l) (reaches l)
                           | l <- M.elems (M.restrictKeys (locals env) vs) ]

    -- What the argument views.
    argument n partial p x = do
        let isLin = linear env (typeAt x)
            looks = maybe False viewed p
        when (partial && isLin && not looks && not (shareable (locals env) x)) $
            complain (nodePos n) "a function can't hold something linear, as it could be called more than once: give it all its arguments"
        expr env (if isLin && looks then Look else Keep) p x

    -- What anything kept of an argument could view. What's in something linear is
    -- still there without it, unless that's linear too.
    contents x t = case localOf x of
        Just l | holding l /= Ordinary, not (any (involves env) (maybe [] snd (splitTyCon (withoutMarks (localTy l))))) -> within l
        _ -> t

    localOf = \case
        Term (Var _ v) -> M.lookup v (locals env)
        App _ x []     -> localOf x
        _              -> Nothing

    -- Which arguments a call's result could still need something from.
    keeping f = keptBy (sigs env) known (case f of { Term (Var n _) -> nodeType n; _ -> typeAt f }) (markedType env f)
        where
        known = case f of
            Term (Var _ v) | v `M.notMember` locals env -> M.lookup v (sgFunctions (sigs env))
            _                                           -> Nothing

    -- A function has to view, or use up, the linear things that it's going to
    -- be given to.
    sameMarks = case (expected, e) of
        (_, Lam {})  -> pure ()
        (_, Let {})  -> pure ()
        (_, Case {}) -> pure ()
        (Just t, _) | isJust (arrowOf t), not (agree t (markedType env e)) ->
            complain (firstPos e) "this function doesn't treat its linear arguments as it needs to here: one of them views what the other uses up"
        _ -> pure ()

    agree t t' = case (arrowOf t, arrowOf t') of
        (Just (ps, r), Just (ps', r')) | length ps == length ps' ->
            and [ (not (linear env p) || viewed p == viewed p') && agree p p' | (p, p') <- zip ps ps' ] && agree r r'
        _ -> True

    -- A variable that could be linear can only stand for something linear if the
    -- function treats it as if it were.
    instantiated n v = case M.lookup v (sgFunctions (sigs env)) of
        Nothing             -> pure ()
        Just (Scheme ctx d) -> do
            let Subst m = matching d (nodeType n)
                method  = (\(_, x, _) -> x) <$> M.lookup v (sgMethods (sigs env))
                allowed = M.findWithDefault mempty v (sgOnce (sigs env)) <> views (sigs env) v
            forM_ (M.toList m) $ \(x, t) -> do
                when (linear env t && x `S.notMember` allowed && Just x /= method) $
                    complain (nodePos n) $ if onlyViewed x (plain d)
                        then [iii|
                            #{renderName v} can't be used with something linear, #{renderType (plain t)}: its type says that it only views it,
                            but it gives it to something that could use it up
                        |]
                        else [iii|
                            #{renderName v} is used here with something linear, #{renderType (plain t)}, but its type doesn't say that it's used just once:
                            that's a type variable marked once
                        |]
                forM_ (take 1 [ r | Pred c (TyVar x') <- ctx, x' == x, r <- refusing c t ]) $ \(c, t') ->
                    complain (nodePos n) [iii|
                        the instance of #{renderName c} for #{renderType (plain t')} can't be used with something linear in it,
                        as that isn't marked once where the instance is written
                    |]

    -- The instances that this one needs that can't have something linear where
    -- they're given it.
    refusing c t = case splitTyCon (plain (withoutMarks t)) of
        Just (tc, args) | any (involves env) args -> case M.lookup (c, tc) (sgInstances (sigs env)) of
            Just ins | and [ markedIn ins h | (h, a) <- zip (inHead ins) args, involves env a ] ->
                concat [ refusing c' a | Pred c' (TyVar x) <- inContext ins, (TyVar x', a) <- zip (inHead ins) args, x == x' ]
            _ -> [(c, t)]
        _ -> []

-- | The type variables of a function's that it only views, and so can stand for
-- something linear without being marked once.
views :: Signatures -> Name -> Set Name
views known f = M.findWithDefault mempty f (sgViewed known)

-- | Its type isn't enough to say so, as what it calls could use up what it's only
-- meant to view:
--
--     f : view List a -> ()
--     f xs = eat xs
--
-- That's fine for a List Int, so f is, but isn't for use with a List of something
-- linear. They're those that it can be checked with as if they were linear. One that
-- calls itself can if it can when it's assumed to.
viewing :: Signatures -> [Fun (Expr Node Name) Name] -> Signatures
viewing known funs = go known { sgViewed = sgViewed known <> M.map said (sgFunctions known) }
    where
    said (Scheme _ d) = let t = plain d in S.fromList [ x | x <- typeVarsInOrder t, onlyViewed x t ]
    kinds = holdsIn known

    go now | sgViewed next == sgViewed now = now
           | otherwise                     = go next
        where
        next = now { sgViewed = M.fromList [ (f, can fun (views now f)) | fun@(Fun f _) <- funs ] <> sgViewed now }

        can fun vs | fits fun vs = vs
                   | otherwise   = foldl (\ok v -> if fits fun (S.insert v ok) then S.insert v ok else ok) mempty vs

        fits fun vs = S.null vs || null (errorsOf True False now kinds vs fun)

onlyViewed :: Name -> Ty -> Bool
onlyViewed x = \case
    t | viewed t  -> True
    TyVar v       -> v /= x
    TyArr ps _ r  -> all (onlyViewed x) (r : ps)
    TyApp f a     -> onlyViewed x f && onlyViewed x a
    TyMark _ t    -> onlyViewed x t
    TyNoSlot t    -> onlyViewed x t
    _             -> True

-- | Whether an expression ends the program, so that it doesn't matter what it
-- hasn't used up.
stops :: Expr Node Name -> Bool
stops = \case
    App _ (Term (Var _ f)) _ -> f `elem` ends
    Term (Var _ f)           -> f `elem` ends
    Let _ b                  -> stops b
    Case _ _ alts            -> all (stops . snd) alts
    _                        -> False
    where
    ends = [ "Core.Error." <> f | f <- ["fail", "error", "undefined"] ]

-- * Locals

newLocal :: Env -> Holding -> Ty -> Set Int -> Set Int -> M Local
newLocal env h t reach inside = do
    k <- gets next
    modify' (\c -> c { next = k + 1 })
    pure (Local k h t reach inside (level env))

ordinary :: Env -> Ty -> Set Int -> M Local
ordinary env t reach = newLocal env Ordinary t reach reach

linearLocal :: Env -> Holding -> Ty -> Name -> Set Int -> Set Int -> M Local
linearLocal env h t v reach inside = do
    l <- newLocal env h t reach inside
    modify' (\c -> c { called = M.insert (ident l) v (called c) })
    pure l

usedUp :: Maybe Pos -> (Name, Local) -> M ()
usedUp pos (_, l) = when (holding l == Owned) $ do
    used <- gets (S.member (ident l) . gone)
    unless used $ do
        v <- name (ident l)
        complain pos [iii|#{v} is linear, but it's never used up: leave it, to keep it until its allocator is freed|]
        modify' (\c -> c { gone = S.insert (ident l) (gone c) })

-- | A pattern's variables, matched on something that could view these, and what's in
-- it these.
bindings :: Maybe Pos -> Holding -> Ty -> Set Int -> Set Int -> Pattern Name -> Env -> M [(Name, Local)]
bindings pos how t0 from inside p0 env = go t0 p0
    where
    go t = \case
        PVar v | linear env t -> (\l -> [(v, l)]) <$> linearLocal env how t v from inside
               | otherwise    -> (\l -> [(v, l)]) <$> ordinary env t (if functional env t then inside else mempty)
        PWild  | linear env t, how == Owned ->
                   [] <$ complain pos "this opens something linear, and _ would forget it, or a part of it: name it, to use it up"
        PDataCon c ps -> fields t c ps
        POpen c ps    -> fields t c ps
        _             -> pure []

    fields t c ps = concat <$> zipWithM go (fieldTypes (sigs env) t c) ps

-- | The types of a constructor's fields, with the marks of those that are functions:
-- what's put there has been checked to keep them.
fieldTypes :: Signatures -> Ty -> Name -> [Ty]
fieldTypes known t c = map (plain . substituteType (matching whole t)) fields
    where
    Scheme _ ct     = fromMaybe (Scheme [] (TyCon c)) (M.lookup c (sgFunctions known))
    (fields, whole) = fromMaybe ([], ct) (arrowOf (plain ct))

opens :: Expr t Name -> Bool
opens = \case
    Term _         -> False
    App _ f xs     -> any opens (f : xs)
    Lam _ _ b      -> opens b
    Let bs b       -> any (\(_, _, x) -> opens x) bs || opens b
    DataCon _ _ xs -> any opens xs
    Case _ s alts  -> opens s || any (\(p, b) -> isOpen p || opens b) alts
    BinOp _ _ a b  -> opens a || opens b
    where
    isOpen = \case
        POpen _ _ -> True
        _         -> False

-- | An ordinary value inside a linear one is only viewed when that's opened.
settle :: Signatures -> Holds Name -> Set Name -> Expr Node Name -> Expr Node Name
settle known kinds vars = go
    where
    go = \case
        Term t         -> Term t
        App n f xs     -> App n (go f) (map go xs)
        Lam n vs b     -> Lam n vs (go b)
        Let bs b       -> Let [ (n, v, go x) | (n, v, x) <- bs ] (go b)
        DataCon n c xs -> DataCon n c (map go xs)
        Case n s alts  -> Case n (go s) [ (pattern' (plain (typeAt s)) p, go b) | (p, b) <- alts ]
        BinOp n op a b -> BinOp n op (go a) (go b)

    pattern' t = \case
        POpen c ps -> (if isLinear kinds vars t then POpen else PDataCon) c (zipWith pattern' (fieldTypes known t c) ps)
        p          -> p

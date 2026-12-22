module Optimisation.Inline ( inlineModules
                           ) where

import Core.Expression  (Expr (..), Op (..), Pattern (..), Term (..), patternVars, takesArguments)
import Core.FreeVars    (freeVars)
import Core.Module      (Fun (..), Module (..), TypeSig (..), boolConstructor)
import Transform.Names  (inlined)
import TypeSystem.Class (TypeOf (..))
import TypeSystem.Types (MType (..), tyArr)

import           Control.Monad                    (foldM)
import           Control.Monad.Trans.State.Strict (State, evalState, gets, modify', state)
import           Data.Bifunctor                   (first)
import           Data.Foldable                    (toList)
import           Data.Graph                       (SCC (..), stronglyConnComp)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe)
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (IsString)

-- Replaces calls with the bodies of the functions they call, and simplifies
-- what that uncovers. It takes a whole program, saturated (see
-- 'Transform.EtaSaturate'), so every call has all its arguments, and a
-- reference to a top-level value is a call with none.
--
-- Functions are done after those they call, so a body is already simplified
-- when it's inlined. A recursive function isn't inlined, except for one that
-- passes a function it takes on to itself unchanged, like map: given a known
-- function, a call to it becomes a loop of its own, which calls that
-- function directly:
--
--     map (\x. x + 1) xs   ~>   let go xs = case xs of
--                                      Nil -> Nil
--                                      Cons x xt -> Cons (x + 1) (go xt)
--                               in go xs
--
-- What a program does never changes, including how it fails. Effects don't
-- say everything that matters there: a pure expression can overflow, divide by
-- zero, match nothing, or not end. So an argument is let-bound, to be evaluated
-- once, in the same order, and only what can't fail is dropped (see 'total').
--
-- A function's result depends only on it and what it uses, and not on what
-- else is in the program. So every module that has a copy of a specialisation
-- is given the same result for it, as linking requires, and a module's code
-- doesn't depend on what imports it.
inlineModules :: (Functor f, Foldable f, IsString s, Ord s)
              => f (Module (Expr (MType s) s) s)
              -> f (Module (Expr (MType s) s) s)
inlineModules ms = fmap (\md -> md { getFunDefns = map result (getFunDefns md) }) ms
    where
    funs = M.fromListWith (\_ old -> old) [ (n, e) | md <- toList ms, Fun n e <- getFunDefns md ]

    tops = M.keysSet funs <> S.fromList [ n | md <- toList ms, TypeSig n _ _ <- getForeigns md ]

    -- Two different definitions of a name are left for linking to report.
    result (Fun n e)
        | M.lookup n funs == Just e = Fun n (M.findWithDefault e n optimised)
        | otherwise                 = Fun n e

    (optimised, _) = foldl' group (M.empty, M.empty) $
        stronglyConnComp [ ((n, e), n, S.toList (freeVars e)) | (n, e) <- M.toList funs ]

    group acc = \case
        AcyclicSCC (n, e) -> define (pure . candidate) acc (n, e)
        CyclicSCC [(n, e)] -> define (loopCandidate n) acc (n, e)
        CyclicSCC nes      -> foldl' (define (const (pure Nothing))) acc nes

    define toCandidate (done, candidates) (n, e) =
        let (e', c) = evalState (do x <- optimise tops candidates e
                                    (,) x <$> toCandidate x) (Supply 0 tops)
        in (M.insert n e' done, maybe candidates (\x -> M.insert n x candidates) c)

type E s = Expr (MType s) s

-- | How often a variable is called, and how often it's used otherwise.
data Occurs = Occurs !Int !Int
    deriving Eq

instance Semigroup Occurs where
    Occurs a b <> Occurs c d = Occurs (a + c) (b + d)

-- | What a call to a top level can be replaced with.
data Candidate s
    = Function !Int !(E s)
      -- ^ its size, and its lambda
    | Loop ![Bool] !(E s)
      -- ^ which parameters are functions that stay the same, and a lambda
      -- with the recursion inside it
    | Value !(E s)
      -- ^ a top-level value that needn't be kept: a constant or a lambda

-- | What a variable is known to be. A field is Nothing if it has no name.
data Known s
    = KnownLam !(E s)
    | KnownCon !s ![Maybe (E s)]

data Env s =
    Env { envTops       :: !(Set s)
        , envCandidates :: !(Map s (Candidate s))
        , envRoom       :: !Bool
          -- ^ whether the function is still small enough to add much to
        , envOccurs     :: !(Map s Occurs)
        , envSubst      :: !(Map s (E s))
          -- ^ variables to replace with atoms
        , envKnown      :: !(Map s (Known s))
        }

-- | The next number for a name, and every name taken in this pass.
data Supply s = Supply !Int !(Set s)

type M s a = State (Supply s) a

-- * Limits, in the units of 'size'

-- | What's inlined wherever it's called: about what the call itself costs.
smallSize :: Int
smallSize = 16

functionSize, loopSize, roomSize, sharedAltSize, passes :: Int
functionSize  = 76    -- a function, given arguments that make it smaller
loopSize      = 100   -- a loop, given a function it can call directly
roomSize      = 2000  -- a function that isn't given any more, unless it's small
sharedAltSize = 4     -- an alternative that can be copied
passes        = 12

size :: Expr t s -> Int
size = \case
    Term _         -> 0
    App _ f xs     -> 1 + length xs + size f + sum (map size xs)
    Lam _ _ b      -> 1 + size b
    Let bs b       -> sum [ size e | (_, _, e) <- bs ] + size b
    DataCon _ _ [] -> 0
    DataCon _ _ xs -> 1 + length xs + sum (map size xs)
    Case _ s alts  -> size s + sum [ 1 + size e | (_, e) <- alts ]
    BinOp _ _ a b  -> 1 + size a + size b

-- * Candidates

candidate :: Eq s => E s -> Maybe (Candidate s)
candidate e = case e of
    Lam _ [] b                          -> value b
    Lam {} | n <= functionSize           -> Just (Function n e)
           | otherwise                   -> Nothing
    -- What 'keepValue' does to a lambda.
    Let [(_, x, l@Lam {})] (Term (Var _ y)) | x == y -> value l
    _                                   -> value e
    where
    n = size e

    value v | isAtom v                                 = Just (Value v)
            | Lam _ (_ : _) _ <- v, size v <= smallSize = Just (Value v)
            | otherwise                                = Nothing

-- | \f xs. ... map f xt ... as \f ys. let go = \xs. ... go xt ... in go ys.
loopCandidate :: (IsString s, Ord s) => s -> E s -> M s (Maybe (Candidate s))
loopCandidate self = \case
    e@(Lam t@(MTyArr ts r) ps body)
        | size e <= loopSize
        , Just calls <- callsTo self body
        , let same = [ isArrow ty && all (isParam p) args | (ty, p, args) <- zip3 ts ps (columns (length ps) calls) ]
        , or same, not (and same) -> do
            go    <- fresh
            outer <- traverse (\(s, p) -> if s then pure p else fresh) (zip same ps)
            let varying xs = [ x | (s, x) <- zip same xs, not s ]
                goType     = tyArr (varying ts) r
                goVar      = Term (Var goType go)
                loop       = Lam goType (varying ps) (redirect goVar varying body)
                start      = App r goVar (varying (zipWith (\ty p -> Term (Var ty p)) ts outer))
            pure (Just (Loop same (Lam t outer (Let [(goType, go, loop)] start))))
    _ -> pure Nothing
    where
    isArrow = \case
        MTyArr{} -> True
        _        -> False

    isParam p = \case
        Term (Var _ v) -> v == p
        _              -> False

    columns n rows = [ map (!! k) rows | k <- [0 .. n - 1] ]

    redirect go varying = rewrite $ \case
        App t (Term (Var _ f)) xs | f == self -> Just (App t go (map (redirect go varying) (varying xs)))
        _                                     -> Nothing

-- | The arguments of every call to a function, if it's only ever called.
callsTo :: Ord s => s -> Expr t s -> Maybe [[Expr t s]]
callsTo f = go
    where
    go = \case
        App _ (Term (Var _ g)) xs | g == f -> (xs :) <$> gos xs
        Term (Var _ g) | g == f -> Nothing
        e                       -> gos (children e)

    gos = fmap concat . traverse go

children :: Expr t s -> [Expr t s]
children = \case
    Term _         -> []
    App _ f xs     -> f : xs
    Lam _ _ b      -> [b]
    Let bs b       -> [ e | (_, _, e) <- bs ] <> [b]
    DataCon _ _ xs -> xs
    Case _ s alts  -> s : map snd alts
    BinOp _ _ a b  -> [a, b]

-- | Replace every outermost expression this gives something for.
rewrite :: (Expr t s -> Maybe (Expr t s)) -> Expr t s -> Expr t s
rewrite f = go
    where
    go e = fromMaybe (descend e) (f e)

    descend = \case
        Term tm        -> Term tm
        App t g xs     -> App t (go g) (map go xs)
        Lam t ps b     -> Lam t ps (go b)
        Let bs b       -> Let [ (t, n, go e) | (t, n, e) <- bs ] (go b)
        DataCon t c xs -> DataCon t c (map go xs)
        Case t s alts  -> Case t (go s) (map (fmap go) alts)
        BinOp t op a b -> BinOp t op (go a) (go b)

-- | Every variable's uses. Names have to be unique for a local's to be right.
occurrences :: Ord s => Expr t s -> Map s Occurs
occurrences e0 = go e0 M.empty
    where
    go e = case e of
        App _ (Term (Var _ f)) xs -> add f (Occurs 1 0) . flip (foldr go) xs
        Term (Var _ v)            -> add v (Occurs 0 1)
        _                         -> flip (foldr go) (children e)

    add = M.insertWith (<>)

-- * Names

fresh :: (IsString s, Ord s) => M s s
fresh =
    state (\(Supply n taken) -> let s = inlined n in (s, Supply (n + 1) (S.insert s taken)))

-- | Give every variable an expression binds a name of its own: a new one, or
-- if they needn't all be new, its own unless that's taken. With no name bound
-- twice, or bound where a top level has it, an expression can be moved
-- anywhere its variables are bound.
rename :: (IsString s, Ord s) => Bool -> E s -> M s (E s)
rename allNew = go M.empty
    where
    go names = \case
        Term (Var t v) -> pure (Term (Var t (M.findWithDefault v v names)))
        Term tm        -> pure (Term tm)
        App t f xs     -> App t <$> go names f <*> traverse (go names) xs
        Lam t ps b     -> do
            (names', ps') <- binds names ps
            Lam t ps' <$> go names' b
        Let bs b       -> do
            (names', ns) <- binds names [ n | (_, n, _) <- bs ]
            Let <$> traverse (\((t, _, e), n) -> (,,) t n <$> go names' e) (zip bs ns) <*> go names' b
        DataCon t c xs -> DataCon t c <$> traverse (go names) xs
        Case t s alts  -> Case t <$> go names s <*> traverse (alt names) alts
        BinOp t op a b -> BinOp t op <$> go names a <*> go names b

    alt names (p, e) = do
        (names', _) <- binds names (patternVars p)
        (,) (renamePattern names' p) <$> go names' e

    binds names vs = do
        vs' <- traverse new vs
        pure (M.fromList (zip vs vs') <> names, vs')

    new v = do
        taken <- gets (\(Supply _ names) -> S.member v names)
        if allNew || taken
            then fresh
            else v <$ modify' (\(Supply n names) -> Supply n (S.insert v names))

    renamePattern names = \case
        PVar v        -> PVar (M.findWithDefault v v names)
        PDataCon c ps -> PDataCon c (map (renamePattern names) ps)
        p             -> p

copy :: (IsString s, Ord s) => E s -> M s (E s)
copy = rename True

-- * Simplifying

-- | A top level's parameters stay as they are, and one with none still has none.
optimise :: (IsString s, Ord s) => Set s -> Map s (Candidate s) -> E s -> M s (E s)
optimise tops candidates e0 = go passes e0 >>= keepValue
    where
    go 0 e = pure e
    go n e = do
        modify' (\(Supply k _) -> Supply k tops)
        unique <- rename False e
        e'     <- top (Env tops candidates (size unique < roomSize) (occurrences unique) M.empty M.empty) unique
        if e' == e then pure e else go (n - 1) e'

    top env = \case
        Lam t ps b -> Lam t ps <$> simplify env b
        e          -> simplify env e

    keepValue e
        | takesArguments e, not (takesArguments e0) = do
            x <- fresh
            pure (Let [(typeOf e, x, e)] (Term (Var (typeOf e) x)))
        | otherwise = pure e

simplify :: (IsString s, Ord s) => Env s -> E s -> M s (E s)
simplify env = \case

    Term (Var t v) -> pure $ case M.lookup v (envSubst env) of
        Just (Term (Var _ v')) -> Term (Var t v')
        Just e                 -> e
        Nothing                -> Term (Var t v)

    Term tm -> pure (Term tm)

    App t f xs -> do
        f'  <- simplify env f
        xs' <- traverse (simplify env) xs
        apply env t f' xs'

    Lam t ps b -> Lam t ps <$> simplify env b

    Let bs body -> simplifyLet env bs body

    DataCon t c xs -> DataCon t c <$> traverse (simplify env) xs

    Case t s alts -> do
        (bs, s') <- floated <$> simplify env s
        (cs, s'') <- atomicFields s'
        lets (bs <> cs) <$> simplifyCase env t s'' alts

    BinOp t op a b -> operator t op <$> simplify env a <*> simplify env b

apply :: (IsString s, Ord s) => Env s -> MType s -> E s -> [E s] -> M s (E s)
apply env t f xs =
    case f of
        Lam (MTyArr ts _) ps b | not (null ps), length ps == length xs ->
            pure (lets [ [(ty, p, x)] | (ty, p, x) <- zip3 ts ps xs ] b)

        Let bs g -> Let bs <$> apply env t g xs

        Term (Var _ g)
            | Just c <- M.lookup g (envCandidates env) -> case c of
                Value v           | null xs                 -> copy v
                Function n l      | worthwhile n            -> copy l >>= \l' -> apply env t l' xs
                Loop same l       | envRoom env
                                  , or (zipWith (&&) same (map knownFunction xs)) -> copy l >>= \l' -> apply env t l' xs
                _                                           -> pure call

            | Just (KnownLam l) <- M.lookup g (envKnown env)
            , M.lookup g (envOccurs env) == Just (Occurs 1 0) || size l <= smallSize ->
                copy l >>= \l' -> apply env t l' xs

        App _ (Term (Var _ g)) [] | Just (Value l@Lam {}) <- M.lookup g (envCandidates env) ->
            copy l >>= \l' -> apply env t l' xs

        _ -> pure call
    where
    call = App t f xs

    worthwhile n = n <= smallSize || (envRoom env && n <= smallSize + sum (map worth xs))

    -- How much smaller knowing an argument could make the body.
    worth x
        | knownFunction x = 20
        | knownData x     = 6
        | otherwise       = 0

    knownFunction = \case
        Lam {}         -> True
        Term (Var (MTyArr _ _) v) -> v `S.member` envTops env || isKnownLam (M.lookup v (envKnown env))
        _              -> False

    knownData = \case
        Term (Var _ v) -> isKnownCon (M.lookup v (envKnown env))
        Term _         -> True
        DataCon {}     -> True
        _              -> False

    isKnownLam = \case
        Just KnownLam{} -> True
        _               -> False

    isKnownCon = \case
        Just KnownCon{} -> True
        _               -> False

simplifyLet :: (IsString s, Ord s) => Env s -> [(MType s, s, E s)] -> E s -> M s (E s)
simplifyLet env bs body

    | any (`S.member` foldMap (\(_, _, e) -> freeVars e) bs) names =
        if all (\(_, _, e) -> isLam e) bs && not (any (`S.member` freeVars body) names)
            then simplify env body
            else do
                bs'   <- traverse (\(t, n, e) -> (,,) t n <$> simplify env e) bs
                body' <- simplify env body
                splitFields env bs' body'

    | otherwise = case bs of
        []            -> simplify env body
        [(t, n, e)]   -> single t n e
        b : rest      -> simplifyLet env [b] (Let rest body)

    where
    names = [ n | (_, n, _) <- bs ]

    single t n e
        | unused, total e = simplify env body
        | usedOnce, not (isAtom e), Just body' <- plug n e body = simplify env body'
        | otherwise = do
            (outer, e')  <- floated <$> simplify env e
            (fields, e'') <- atomicFields e'
            lets (outer <> fields) <$> bound e''
        where
        unused   = isJustOccurs (Occurs 0 0)
        usedOnce = isJustOccurs (Occurs 1 0) || isJustOccurs (Occurs 0 1)

        isJustOccurs o = M.findWithDefault (Occurs 0 0) n (envOccurs env) == o

        bound e'
            | isAtom e' = simplify env { envSubst = M.insert n e' (envSubst env) } body
            | otherwise = Let [(t, n, e')] <$> simplify (knowing n e' env) body

    knowing n e = case e of
        Lam {}         -> know n (KnownLam e)
        DataCon _ c xs -> know n (KnownCon c (map Just xs))
        _              -> id

know :: Ord s => s -> Known s -> Env s -> Env s
know v k env = env { envKnown = M.insert v k (envKnown env) }

-- | A loop that's always called with a constructor in some position, both
-- from outside and by itself, takes that constructor's fields there instead,
-- and builds it inside, where it can usually be matched on without being
-- built at all:
--
--     let go c x = case c of Counted k r -> ... go (Counted (k - 1) r') x' ...
--     in go (Counted n r0) x0
--   ~>
--     let go k r x = let c = Counted k r in case c of ...  ... go (k - 1) r' x' ...
--     in go n r0 x0
--
-- An argument's fields are evaluated where they were, in the same order. A
-- variable bound to a constructor counts too, if its fields are atoms, which
-- can be used in its place.
splitFields :: (IsString s, Ord s) => Env s -> [(MType s, s, E s)] -> E s -> M s (E s)
splitFields env bs body = case bs of
    [(_, go, Lam (MTyArr ts r) ps lbody)]
        | Just calls <- (<>) <$> callsTo go lbody <*> callsTo go body
        , not (null calls)
        , let cons = [ sameCon p (map (!! k) calls) | (k, p) <- zip [0 ..] ps ]
        , any isJust' cons -> do
            fields <- traverse (traverse (\(_, tys) -> traverse (\ty -> (,) ty <$> fresh) tys)) cons
            let ts'    = concat [ maybe [t] (map fst) fs | (t, fs) <- zip ts fields ]
                ps'    = concat [ maybe [p] (map snd) fs | (p, fs) <- zip ps fields ]
                goType = MTyArr ts' r
                goVar  = Term (Var goType go)
                rebuilt = [ [(t, p, DataCon t c [ Term (Var ty f) | (ty, f) <- fs ])]
                          | (t, p, Just (c, _), Just fs) <- zip4' ts ps cons fields ]
                expand xs = concat [ case (c, x) of
                                         (Nothing, _) -> [x]
                                         (Just _, Term (Var _ v)) | v == p, Just fs' <- fs -> [ Term (Var ty f) | (ty, f) <- fs' ]
                                         (Just _, _) -> conFields x
                                   | (x, c, p, fs) <- zip4' xs cons ps fields ]
                redirect = rewrite $ \case
                    App t (Term (Var _ g)) xs | g == go -> Just (App t goVar (expand (map redirect xs)))
                    _                                   -> Nothing
                loop = Lam goType ps' (lets rebuilt (redirect lbody))
            pure (Let [(goType, go, loop)] (redirect body))
    _ -> pure (Let bs body)
    where
    -- Constructors bound by a let, anywhere: names are unique.
    bound = M.fromList [ (v, (c, xs)) | Let [(_, v, DataCon _ c xs)] _ <- universe (Let bs body), all isAtom xs ]
         <> M.fromList [ (v, (c, xs)) | (v, KnownCon c mxs) <- M.toList (envKnown env)
                                      , Just xs <- [sequence mxs], all isAtom xs, all typed xs ]

    typed x = typeOf x /= MTyCon "?"

    con = \case
        DataCon _ c xs@(_ : _) -> Just (c, xs)
        Term (Var _ v)         -> M.lookup v bound
        _                      -> Nothing

    conFields x = maybe [x] snd (con x)

    -- The constructor every call passes, and its fields' types. The loop can
    -- also pass on what it was given there, which is the same constructor.
    sameCon p args = case traverse con [ a | a <- args, not (isVar p a) ] of
        Just ((c, xs) : rest) | all ((== c) . fst) rest, all ((== length xs) . length . snd) rest
                              , all typed xs -> Just (c, map typeOf xs)
        _ -> Nothing

    isVar p = \case
        Term (Var _ v) -> v == p
        _              -> False

    isJust' = \case
        Just _  -> True
        Nothing -> False

    zip4' (a : as) (b : bs') (c : cs) (d : ds) = (a, b, c, d) : zip4' as bs' cs ds
    zip4' _ _ _ _ = []

-- | An expression and every expression in it.
universe :: Expr t s -> [Expr t s]
universe e = e : concatMap universe (children e)

-- | Replace a variable, used once, by what it's bound to, if that's the first
-- thing its scope evaluates. It isn't put in a constructor that's bound or
-- matched on, whose fields are better as atoms.
plug :: Ord s => s -> E s -> E s -> Maybe (E s)
plug x e = go
    where
    go = \case
        Term (Var _ v) | v == x -> Just e
        App t f xs     -> list (f : xs) >>= \case
            f' : xs' -> Just (App t f' xs')
            []       -> Nothing
        DataCon t c xs -> DataCon t c <$> list xs
        BinOp t op a b
            | op `elem` [And, Or] -> (\a' -> BinOp t op a' b) <$> go a
            | otherwise           -> list [a, b] >>= \case
                [a', b'] -> Just (BinOp t op a' b')
                _        -> Nothing
        Case t s alts | not (isCon s) -> (\s' -> Case t s' alts) <$> go s
        Let [(t, n, r)] b
            | isCon r || n `S.member` freeVars r -> Nothing
            | Just r' <- go r                    -> Just (Let [(t, n, r')] b)
            | inert r                            -> Let [(t, n, r)] <$> go b
        _ -> Nothing

    list = \case
        []                     -> Nothing
        y : ys
            | Just y' <- go y  -> Just (y' : ys)
            | inert y          -> (y :) <$> list ys
            | otherwise        -> Nothing

    inert y = isAtom y || isLam y

    isCon = \case
        DataCon _ _ (_ : _) -> True
        _                   -> False

-- * Case

data Match s
    = Fails
    | Unsure
    | Matches ![(s, E s)]

matches :: Ord s => Map s (Known s) -> Pattern s -> E s -> Match s
matches known = go
    where
    go p e = case p of
        PWild         -> Matches []
        PVar v        -> Matches [(v, e)]
        PLitInt n     | Term (LitInt m) <- e  -> bool (n == m)
        PLitWord n    | Term (LitWord m) <- e -> bool (n == m)
        PDataCon c ps | Just (d, xs) <- con e -> if c == d then fields (zipWith field ps xs) else Fails
        _             -> Unsure

    bool b = if b then Matches [] else Fails

    con = \case
        DataCon _ d xs -> Just (d, map Just xs)
        Term (Var _ v) | Just (KnownCon d xs) <- M.lookup v known -> Just (d, xs)
        _ -> Nothing

    field p = \case
        Just e           -> go p e
        Nothing | PWild <- p -> Matches []
        Nothing          -> Unsure

    fields = foldr both (Matches [])

    both a b = case (a, b) of
        (Fails, _)                 -> Fails
        (_, Fails)                 -> Fails
        (Matches xs, Matches ys)   -> Matches (xs <> ys)
        _                          -> Unsure

-- | The scrutinee is simplified, and a constructor's fields are atoms.
simplifyCase :: (IsString s, Ord s) => Env s -> MType s -> E s -> [(Pattern s, E s)] -> M s (E s)
simplifyCase env t s alts

    -- case e == False of True -> a; False -> b
    | BinOp _ Equals e no <- s, isBool False no, Just flipped <- traverse flipBool alts =
        simplifyCase env t e flipped

    | otherwise = case possible of
        (_, e, Matches bs) : _ -> matched bs e
        -- Nothing matches, which is for the program to find out.
        [] -> Case t s <$> traverse (\(p, e) -> (,) p <$> simplify env e) alts
        _  -> do
            alts' <- traverse alternative [ (p, e) | (p, e, _) <- possible ]
            fromMaybe (pure (Case t s alts')) (caseOfCase t s alts')
    where
    possible = upToMatch [ (p, e, m) | (p, e) <- alts, let m = matches (envKnown env) p s, not (failed m) ]

    failed = \case
        Fails -> True
        _     -> False

    upToMatch = \case
        a@(_, _, Matches _) : _ -> [a]
        a : rest                -> a : upToMatch rest
        []                      -> []

    -- Only a pattern that's just a variable is bound to more than an atom.
    matched bs e = case [ b | b@(_, x) <- bs, not (isAtom x) ] of
        (v, x) : _     -> Let [(typeOf x, v, x)] <$> simplify env e
        [] | total s   -> simplify env' e
           | otherwise -> do
               v <- fresh
               Let [(typeOf s, v, s)] <$> simplify env' e
        where
        env' = env { envSubst = M.fromList bs <> envSubst env }

    alternative (p, e) = case (p, s) of
        (PVar v, _) | isAtom s -> (,) PWild <$> simplify env { envSubst = M.insert v s (envSubst env) } e
        (PDataCon c ps, Term (Var _ v)) -> (,) p <$> simplify (know v (KnownCon c (map named ps)) env) e
        _ -> (,) p <$> simplify env e

    -- Its type isn't known here, but a variable replaced by another keeps
    -- its own.
    named = \case
        PVar v -> Just (Term (Var (MTyCon "?") v))
        _      -> Nothing

    flipBool (p, e) = case p of
        PWild         -> Just (p, e)
        PDataCon c [] | c == boolConstructor True  -> Just (PDataCon (boolConstructor False) [], e)
                      | c == boolConstructor False -> Just (PDataCon (boolConstructor True) [], e)
        _             -> Nothing

-- | A case on the result of a case, each of whose alternatives gives a
-- constant or a constructor, goes straight from one to the other:
--
--     case (case a of p -> LT; q -> GT) of LT -> x; GT -> y
--         ~>   case a of p -> x; q -> y
--
-- unless that would copy an alternative that isn't small.
caseOfCase :: (IsString s, Ord s) => MType s -> E s -> [(Pattern s, E s)] -> Maybe (M s (E s))
caseOfCase t s alts = case s of
    Case {} | Just picks <- traverse pick (results s), affordable picks -> Just (push s)
    _ -> Nothing
    where
    results = \case
        Let _ b     -> results b
        Case _ _ as -> concatMap (results . snd) as
        e           -> [e]

    pick e = go (0 :: Int) alts
        where
        go _ [] = Nothing
        go k ((p, _) : rest) = case matches M.empty p e of
            Matches _ | isValue e -> Just k
            Fails                 -> go (k + 1) rest
            _                     -> Nothing

    -- A constructor's fields are evaluated where they are, before the
    -- alternative it picks, as they would have been.
    isValue = \case
        DataCon {} -> True
        e          -> isConstant e

    isConstant = \case
        Term (Var _ _) -> False
        Term _         -> True
        _              -> False

    affordable picks = and [ count <= (1 :: Int) || size (snd (alts !! k)) <= sharedAltSize
                           | (k, count) <- M.toList (M.fromListWith (+) [ (k, 1) | k <- picks ]) ]

    push = \case
        Let bs b     -> Let bs <$> push b
        Case _ e as  -> Case t e <$> traverse (\(p, b) -> (,) p <$> push b) as
        e            -> copy (Case t e [ alts !! k | Just k <- [pick e] ])

-- * Operators

-- | Constants are folded, unless that's an error, which is left for the
-- program to report.
operator :: (IsString s, Eq s) => MType s -> Op -> E s -> E s -> E s
operator t op a b = case (op, a, b) of
    (And, _, _) | isBool True a  -> b
                | isBool False a -> a
                | isBool True b  -> a
    (Or, _, _)  | isBool False a -> b
                | isBool True a  -> a
                | isBool False b -> a

    (Equals, _, _) | isBool True b -> a
                   | isBool False b, BinOp _ op' x y <- a, Just op'' <- negated op' -> BinOp t op'' x y

    (Equals, Term (LitString x), Term (LitString y)) -> bool (x == y)

    (_, Term (LitInt x), Term (LitInt y))
        | Just r <- comparison op x y                                 -> bool r
        | Just r <- exact op x y, r == toInteger (fromInteger r :: Int) -> Term (LitInt (fromInteger r))

    (_, Term (LitWord x), Term (LitWord y))
        | Just r <- comparison op x y -> bool r
        | Just r <- exact op x y      -> Term (LitWord (fromInteger r))

    _ -> BinOp t op a b
    where
    bool r = DataCon t (boolConstructor r) []

    exact :: Integral a => Op -> a -> a -> Maybe Integer
    exact o x y = case o of
        Plus         -> Just (toInteger x + toInteger y)
        Minus        -> Just (toInteger x - toInteger y)
        Times        -> Just (toInteger x * toInteger y)
        Div | y /= 0 -> Just (toInteger x `div` toInteger y)
        _            -> Nothing

    comparison :: Ord a => Op -> a -> a -> Maybe Bool
    comparison o x y = case o of
        Equals    -> Just (x == y)
        NotEquals -> Just (x /= y)
        Lt        -> Just (x < y)
        LtEq      -> Just (x <= y)
        Gt        -> Just (x > y)
        GtEq      -> Just (x >= y)
        _         -> Nothing

negated :: Op -> Maybe Op
negated = \case
    Equals    -> Just NotEquals
    NotEquals -> Just Equals
    Lt        -> Just GtEq
    LtEq      -> Just Gt
    Gt        -> Just LtEq
    GtEq      -> Just Lt
    _         -> Nothing

isBool :: (IsString s, Eq s) => Bool -> Expr t s -> Bool
isBool b = \case
    DataCon _ c [] -> c == boolConstructor b
    _              -> False

-- * Expressions

-- | What evaluating does nothing, and can be copied.
isAtom :: Expr t s -> Bool
isAtom = \case
    Term _         -> True
    DataCon _ _ [] -> True
    _              -> False

isLam :: Expr t s -> Bool
isLam = \case
    Lam {} -> True
    _      -> False

-- | Whether evaluating it can only give a value: it can't fail, not end, or
-- have an effect. An Int's arithmetic can overflow.
total :: (IsString s, Eq s) => E s -> Bool
total = \case
    Term _         -> True
    Lam {}         -> True
    DataCon _ _ xs -> all total xs
    BinOp _ op a b -> total a && total b && (op `notElem` [Plus, Minus, Times, Div] || (op /= Div && typeOf a == MTyCon "Word"))
    _              -> False

lets :: [[(t, s, Expr t s)]] -> Expr t s -> Expr t s
lets bs e = foldr Let e bs

floated :: Expr t s -> ([[(t, s, Expr t s)]], Expr t s)
floated = \case
    Let bs e -> first (bs :) (floated e)
    e        -> ([], e)

-- | A constructor whose fields are atoms, given what they're bound to.
atomicFields :: (IsString s, Ord s) => E s -> M s ([[(MType s, s, E s)]], E s)
atomicFields = \case
    DataCon t c xs | not (all isAtom xs) -> do
        (bs, xs') <- foldM field ([], []) xs
        pure (reverse bs, DataCon t c (reverse xs'))
    e -> pure ([], e)
    where
    field (bs, xs) x
        | isAtom x  = pure (bs, x : xs)
        | otherwise = do
            v <- fresh
            pure ([(typeOf x, v, x)] : bs, Term (Var (typeOf x) v) : xs)

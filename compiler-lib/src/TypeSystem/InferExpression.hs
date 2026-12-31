module TypeSystem.InferExpression ( Env
                                  , inferExpr
                                  , openEffects
                                  , seedType
                                  ) where

import Core.Expression
import Core.FreeVars               (freeVars)
import Core.Position               (Located (..), Pos, locate, unlocated)
import TypeSystem.Class
import TypeSystem.Common
import TypeSystem.ConstraintSolver (Constraint (..), ordinary)
import TypeSystem.Effects
import TypeSystem.Types

import           Control.Applicative              ((<|>))
import           Control.Monad                    (foldM, mapAndUnzipM, replicateM)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (StateT, mapStateT)
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe                       (fromMaybe, listToMaybe)
import qualified Data.Set as S
import           Data.String                      (IsString, fromString)
import           Data.String.Interpolate          (iii)

-- | What's in scope: variables, top-level functions and data constructors.
type Env s = Map s (Polytype s)

-- | Infer an expression's type, given the effects allowed where it is.
inferExpr :: (IsString s, Ord s, Show s) => Effect s
          -> Env s
          -> Expr Pos s
          -> Infer s ( [Located (Constraint s)]
                     , Expr (Type s) s )
inferExpr allowed env expr =

    mapStateT (locate (exprPos expr)) $ case expr of

        Term t ->
            fmap Term <$> inferTerm env t

        -- A hole that's called takes the arguments it's given.
        App pos (Term (Var _ x)) xs@(_:_) | x == hole -> do
            (cs, xs') <- mapAndUnzipM (inferExpr allowed env) xs
            e         <- freshEffect
            tv        <- freshTVar
            let t = TyArr (map typeOf xs') e tv
            pure ( at pos [Hole env t, Allow (Within "" e allowed)] ++ concat cs
                 , App tv (Term (Var t x)) xs' )

        -- \ -> e has e's type, and is evaluated where it is.
        Lam _ [] e -> do
            (cs, e') <- inferExpr allowed env e
            pure (cs, Lam (typeOf e') [] e')

        -- The body's effects are those of calling the lambda.
        Lam _ vs e -> do
            tvs  <- replicateM (length vs) freshTVar
            body <- freshEffect
            params <- mergeBindings "a function's parameters" (zipWith M.singleton vs (Forall [] [] <$> tvs))
            (cs, e') <- inferExpr body (params `M.union` env) e
            pure ( cs
                 , Lam (TyArr tvs body (typeOf e')) vs e' )

        -- e [] has e's type.
        App _ f [] -> do
            (cs, f') <- inferExpr allowed env f
            pure (cs, App (typeOf f') f' [])

        -- The head's arity may not be known yet, so the call is typed by
        -- the solver, once it is (see 'solveGroup'). It's never assumed
        -- from how many arguments the call happens to pass.
        App pos f xs -> do
            (c1, f')  <-               inferExpr allowed env  f
            (cs, xs') <- mapAndUnzipM (inferExpr allowed env) xs
            tv        <- freshTVar
            pure ( c1 ++ concat cs ++ at pos [AppC (describeHead f) (typeOf f') (map typeOf xs') allowed tv]
                 , App tv f' xs' )

        -- A let group is recursive: every name in it is in scope in every
        -- right-hand side, and in the body. Let-bound names are monomorphic.
        -- A group that uses its own names isn't evaluated in the order it's
        -- written, so that has to be pure.
        Let bs body -> do
            seeds <- traverse (\(_, _, e) -> seedType e) bs
            let env' = M.fromList [ (n, Forall [] [] ty) | ((_, n, _), ty) <- zip bs seeds ]
                           `M.union` env
                names     = S.fromList [ n | (_, n, _) <- bs ]
                recursive = any (\(_, _, e) -> not (S.disjoint names (freeVars e))) bs
                why       = [iii|in the definition of #{unwords (map renderName (S.toList names))}, which refers to itself|]
            inside     <- if recursive then freshEffect else pure allowed
            (css, bs') <- mapAndUnzipM (\((pos, n, e), ty) -> do
                              (cs, e') <- inferExpr inside env' e
                              pure (at pos [Equal ty (typeOf e')] ++ cs, (ty, n, e')))
                          (zip bs seeds)
            (csBody, body') <- inferExpr allowed env' body
            pure ( [ Located (exprPos expr) (Allow (Within why inside mempty)) | recursive ] ++ concat css ++ csBody
                 , Let bs' body' )

        DataCon pos c xs -> do
            (cs, xs')        <- mapAndUnzipM (inferExpr allowed env) xs
            (openCs, ct)     <- instantiateCon Covariant c =<< lookupCon env c
            (fieldCs, resTy) <- constructorExpr c ct (map typeOf xs')
            pure ( at pos openCs ++ concat cs ++ at pos fieldCs
                 , DataCon resTy c xs' )

        Case pos scrut alts -> do
            (csScrut, scrut') <- inferExpr allowed env scrut
            tv                <- freshTVar
            (altCs, alts') <- mapAndUnzipM (\(pat, e) -> do
                (csPat, patTy, bindings) <- inferPattern env pat
                (csE, e') <- inferExpr allowed (bindings `M.union` env) e
                pure ( at pos csPat ++ csE ++ at pos [Equal patTy (typeOf scrut')]
                                                 ++ [Located (Just (fromMaybe pos (exprPos e))) (Equal (typeOf e') tv)]
                     , (pat, e') )) alts
            pure ( csScrut ++ concat altCs
                 , Case tv scrut' alts' )

        -- Arithmetic is on Ints or Words, and logic on Bools. Equality needs both
        -- operands to have the same type, and gives a Bool.
        BinOp pos op a b -> do
            (csA, a') <- inferExpr allowed env a
            (csB, b') <- inferExpr allowed env b
            let (opCs, resTy) = binOpConstraints op (typeOf a') (typeOf b')
            pure ( csA ++ csB ++ at pos opCs
                 , BinOp resTy op a' b' )

    where
    at pos = map (Located (Just pos))

-- | A literal doesn't have one.
exprPos :: Expr Pos s -> Maybe Pos
exprPos = \case
    Term (Var pos _)    -> Just pos
    Term _              -> Nothing
    App pos _ _         -> Just pos
    Lam pos _ _         -> Just pos
    Let bs body         -> listToMaybe [ pos | (pos, _, _) <- bs ] <|> exprPos body
    DataCon pos _ _     -> Just pos
    Case pos _ _        -> Just pos
    BinOp pos _ _ _     -> Just pos

-- | The constraints a binary operator puts on its operands' types, and the
-- type of its result.
binOpConstraints :: IsString s => Op -> Type s -> Type s -> ([Constraint s], Type s)
binOpConstraints op ta tb =
    case op of
        Plus   -> arithmetic
        Minus  -> arithmetic
        Times  -> arithmetic
        Div    -> arithmetic
        And    -> both typeBool
        Or     -> both typeBool
        Equals    -> compares
        NotEquals -> compares
        Lt        -> compares
        LtEq      -> compares
        Gt        -> compares
        GtEq      -> compares
    where
    both ty = ([Equal ty ta, Equal ty tb], ty)
    arithmetic = ([Equal ta tb, Arithmetic ta], ta)
    -- Only primitives are these, with types they work on.
    compares = ([Equal ta tb], typeBool)

-- | A variable's use needs its type scheme's context, at the type it's used at.
inferTerm :: (IsString s, Ord s, Show s) => Env s -> Term Pos s -> Infer s ([Located (Constraint s)], Term (Type s) s)
inferTerm env = \case
    Var pos x | x == hole -> do
        t <- freshTVar
        pure ([Located (Just pos) (Hole env t)], Var t x)
    Var pos x   -> do
        scheme@(Forall _ _ general) <- lookupVar env x
        (ps, t)  <- instantiateQual scheme
        (cs, t') <- openEffects Covariant [iii|by the type of #{renderName x}, #{renderType general}#{insteadOf x}|] t
        pure (map (Located (Just pos)) (cs ++ map (Has x) ps), Var t' x)
    LitInt n    -> pure ([], LitInt n)
    LitWord n   -> pure ([], LitWord n)
    LitString s -> pure ([], LitString s)

-- | What to use when it's given a function with effects.
insteadOf :: Show s => s -> String
insteadOf x
    | renderName x == "Core.Functor.map" = ": traverse is for a function with effects, or for a Stream or a Parser, that module's own traverse"
    | otherwise                          = ""

-- Each sub-pattern's own type is threaded up through its parent constructor's
-- instantiated field types, rather than fixed ahead of time, so nested
-- PDataCon patterns get checked against the constructor's real field types.
inferPattern :: (IsString s, Ord s, Show s) => Env s
             -> Pattern s
             -> Infer s ( [Constraint s]
                        , Type s
                        , Env s )
inferPattern _ (PLitInt _) =
    pure ([], typeInt, mempty)

inferPattern _ (PLitWord _) =
    pure ([], typeWord, mempty)

inferPattern _ (PVar v) = do
    tv <- freshTVar
    pure ([], tv, M.singleton v (Forall [] [] tv))

inferPattern _ PViewed = do
    tv <- freshTVar
    pure ([], tv, mempty)

inferPattern _ PWild = do
    tv <- freshTVar
    pure ([], tv, mempty)

inferPattern env (PDataCon c ps) = inferMatch (Just ordinary) env c ps
inferPattern env (POpen c ps)    = inferMatch (Just linear) env c ps
inferPattern env (PView c ps)    = inferMatch Nothing env c ps

-- | A constructor doesn't say which kind of data it's of: how it's matched can.
inferMatch :: (IsString s, Ord s, Show s) => Maybe (Type s)
           -> Env s
           -> s
           -> [Pattern s]
           -> Infer s ( [Constraint s]
                      , Type s
                      , Env s )
inferMatch kind env c ps = do
    subs <- mapM (inferPattern env) ps
    let (css, ts, bindingss) = unzip3 subs
    (kindCs, (openCs, ct)) <- fmap (\r@(_, t) -> ([ Equal k k' | Just k <- [kind], Just k' <- [kindOf t] ], r))
                                  . instantiateCon Contravariant c =<< lookupCon env c
    (fieldCs, resTy) <- constructorApp c ct ts
    bindings         <- mergeBindings "a pattern" bindingss
    pure ( kindCs ++ openCs ++ concat css ++ fieldCs
         , resTy
         , bindings )

-- | What says which kind of data a constructor makes, given its type.
kindOf :: Type s -> Maybe (Type s)
kindOf = \case
    TyArr _ _ r -> kindOf r
    TyApp f _   -> kindOf f
    TyKind k _  -> Just k
    _           -> Nothing

-- | The variables bound by a constructor pattern's sub-patterns, or by a
-- function's parameters. A variable may only be bound once in either.
mergeBindings :: (IsString s, Ord s, Show s) => String -> [Env s] -> Infer s (Env s)
mergeBindings place = foldM step mempty
    where
    step acc m =
        case M.keys (M.intersection acc m) of
            []    -> pure (acc `M.union` m)
            v : _ -> failWith [iii|
                         variable #{renderName v} is bound more than once in #{place}
                     |]

-- | A data constructor (whose instantiated type is given) in an expression,
-- given some of its fields: given all of them, it has the constructed
-- value's type; given fewer, it's a function over the rest, (Pair 1 has
-- type b -> Pair Int b), which 'Transform.EtaSaturate' turns into a lambda.
-- It can't be given more. Returns the constraints on the fields given, and
-- the expression's type.
constructorExpr :: (IsString s, Show s) => s -> Type s -> [Type s] -> Infer s ([Constraint s], Type s)
constructorExpr c ct ts =
    case ct of
        TyArr fields e r | length ts <= length fields ->
            pure ( zipWith Equal fields ts
                 , if length ts == length fields then r else TyArr (drop (length ts) fields) e r )
        _ ->
            constructorApp c ct ts

-- | A data constructor (whose instantiated type is given) applied to
-- exactly its fields, as a pattern must be. Returns the constraints on the
-- fields, and the constructed value's type.
constructorApp :: (IsString s, Show s) => s -> Type s -> [Type s] -> Infer s ([Constraint s], Type s)
constructorApp c ct ts =
    case ct of
        TyArr fields _ r | length fields == length ts -> pure (zipWith Equal fields ts, r)
        TyArr fields _ _                              -> wrongCount (length fields)
        r | null ts                                   -> pure ([], r)
          | otherwise                                 -> wrongCount 0
    where
    wrongCount n = failWith [iii|
        constructor #{renderName c} expects #{n :: Int} field(s),
        but is given #{length ts}
    |]

instantiateCon :: (IsString s, Ord s, Show s) => Polarity -> s -> Polytype s -> Infer s ([Constraint s], Type s)
instantiateCon p c scheme = do
    openEffects p [iii|by constructor #{renderName c}|] =<< instantiate scheme

-- | Give each arrow, and effect that's a type's argument, an effect
-- variable, constrained by the effect it has:
-- a use of a function can be given a type with more effects than it has,
-- and with parameters with fewer than it allows. Constructor fields are the
-- other way round in a pattern, as is a declared type a definition is
-- checked against.
openEffects :: (IsString s, Ord s) => Polarity -> String -> Type s -> Infer s ([Constraint s], Type s)
openEffects polarity why = go polarity
    where
    go p = \case
        TyArr ps e r -> do
            v         <- freshEffect
            (cs, ps') <- mapAndUnzipM (go (opposite p)) ps
            (cs', r') <- go p r
            pure (within p e v ++ concat cs ++ cs', TyArr ps' v r')
        TyApp f x -> do
            (cs, f')  <- go p f
            (cs', x') <- go Invariant x
            pure (cs ++ cs', TyApp f' x')
        -- What's used has fresh variables of its own, so one of those can just
        -- be itself. A declared type's are rigid, and can't be.
        TyEff e | polarity /= Invariant, S.null (effectNames e), S.size (effectVars e) == 1 -> pure ([], TyEff e)
        TyEff e -> do
            v <- freshEffect
            pure (within p e v, TyEff v)
        t -> pure ([], t)

    within p e v = map Allow $ case p of
        Covariant     -> [Within why e v]
        Contravariant -> [Within why v e]
        Invariant     -> [Within why e v, Within why v e]

-- | The type to give a name before inferring the definition bound to it.
-- A lambda's arity is known from its binders, so its name starts out as an
-- arrow of that arity: a recursive call to it can then be resolved as soon
-- as it's seen, rather than only once the definition has been unified with
-- the name. (Either way gives the same result; this isn't a guess.)
seedType :: (Monad m, IsString s, Ord s) => Expr t s -> StateT GroupState m (Type s)
seedType = \case
    Lam _ vs@(_:_) _ -> TyArr <$> traverse (const freshTVar) vs <*> freshEffect <*> freshTVar
    _                -> freshTVar

-- | What a call's head is, for an error message about the call.
describeHead :: Show s => Expr t s -> String
describeHead = \case
    Term (Var _ x) -> renderName x
    Term _         -> "a literal"
    Lam{}          -> "a lambda"
    App{}          -> "the result of a call"
    _              -> "an expression"

lookupVar :: (IsString s, Ord s, Show s) => Env s -> s -> Infer s (Polytype s)
lookupVar env x =
    maybe (failWith [iii|unbound variable: #{renderName x}|]) pure (M.lookup x env)

lookupCon :: (IsString s, Ord s, Show s) => Env s -> s -> Infer s (Polytype s)
lookupCon env c =
    maybe (failWith [iii|unknown constructor: #{renderName c}|]) pure (M.lookup c env)

failWith :: IsString s => String -> Infer s a
failWith = lift . Left . unlocated . fromString

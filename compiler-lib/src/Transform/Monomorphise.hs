module Transform.Monomorphise ( isGeneric
                              , linkSpecialisations
                              , monomorphise
                              , monomorphiseModule
                              ) where

import Core.Expression             (Expr (..), Term (..), patternVars)
import Core.Module                 (Fun (..), Module (..), entryPoint)
import TypeSystem.CallGraph        (CallGraph (..))
import TypeSystem.Common           (Subst (..), exprTypes, mapExprType, substituteType,
                                    traverseExprType, typeOf)
import TypeSystem.ConstraintSolver (freeInType)
import TypeSystem.Types            (MType (..), Type (..), renderName, renderType, typeInt)
import TypeSystem.TypesCallGraph   (buildModuleGraph)

import           Control.Monad                (foldM)
import           Control.Monad.Trans.Class    (lift)
import           Control.Monad.Trans.RWS.CPS  (RWST, asks, evalRWST, get, put, tell)
import           Data.Foldable                (toList)
import           Data.List                    (intercalate)
import           Data.Map.Strict              (Map)
import qualified Data.Map.Strict as M
import           Data.Sequence                (Seq)
import qualified Data.Sequence as Seq
import           Data.Set                     (Set)
import qualified Data.Set as S
import           Data.String                  (IsString, fromString)
import           Data.String.Interpolate      (iii)

monomorphise :: (IsString s, Ord s, Show s)
             => Module (Expr (Type s) s) s
             -> Either s (Module (Expr (MType s) s) s)
monomorphise md =
    specialiseFrom mempty isRoot md

    where
    called = let CallGraph cg = buildModuleGraph md
             in S.unions (M.elems cg)

    isRoot (Fun n e) = not (isGeneric e) || n `S.notMember` called

monomorphiseModule :: (IsString s, Ord s, Show s)
                   => Map s (Expr (Type s) s)
                   -> Module (Expr (Type s) s) s
                   -> Either s (Module (Expr (MType s) s) s)
monomorphiseModule importedGenerics =
    specialiseFrom importedGenerics isRoot

    where
    isRoot (Fun n e) = not (isGeneric e) || n == entryPoint

isGeneric :: (IsString s, Ord s) => Expr (Type s) s -> Bool
isGeneric = not . S.null . freeInType . typeOf

specialiseFrom :: (IsString s, Ord s, Show s)
               => Map s (Expr (Type s) s)
               -> (Fun (Expr (Type s) s) s -> Bool)
               -> Module (Expr (Type s) s) s
               -> Either s (Module (Expr (MType s) s) s)
specialiseFrom importedGenerics isRoot md = do

    let funs     = getFunDefns md

        generics = M.fromList [ (n, e) | Fun n e <- funs, isGeneric e ] `M.union` importedGenerics

        funMap   = M.map (\e -> (quantified e, e)) generics

        initial  = filter isRoot funs

    (emitted, extras) <- evalRWST (traverse emitUnderOwnName initial) funMap mempty

    pure md { getFunDefns = emitted ++ toList extras }

    where
    emitUnderOwnName (Fun n e) = do
        let subst       = totalise (quantified e) mempty
            substituted = mapExprType (substituteType (Subst subst)) e
        e' <- specExpr substituted
        Fun n <$> lift (monoExpr e')

linkSpecialisations :: (Eq a, Ord s, Show s, IsString s) => [[Fun a s]] -> Either s [Fun a s]
linkSpecialisations = fmap (reverse . snd) . foldM add (M.empty, []) . concat
    where
    add (seen, acc) f@(Fun n e) =
        case M.lookup n seen of
            Nothing -> pure (M.insert n e seen, f : acc)
            Just e'
                | e == e'   -> pure (seen, acc)
                | otherwise -> Left $ fromString
                                   [iii|Internal error: two different definitions of #{renderName n}|]

quantified :: Ord s => Expr (Type s) s -> Set s
quantified = foldMap freeInType . exprTypes

monoExpr :: (IsString s, Show s) => Expr (Type s) s -> Either s (Expr (MType s) s)
monoExpr = traverseExprType monoType

monoType :: (IsString s, Show s) => Type s -> Either s (MType s)
monoType (TyVar v)    = Left $ fromString
                            [iii|Monomorphise: unresolved type variable #{renderName v}|]
monoType (TyCon c)    = pure (MTyCon c)
monoType (TyArr ps r) = MTyArr <$> traverse monoType ps <*> monoType r
monoType (TyApp f x)  = MTyApp <$> monoType f <*> monoType x

type Mono s = RWST -- Reader: the module's top-level functions by name, with
                   -- their quantified type variables.
                   (Map s (Set s, Expr (Type s) s))

                   -- Writer: specialised copies, in the order they finish being built.
                   (Seq (Fun (Expr (MType s) s) s))

                   -- State: memo of (generic name, concrete instantiation) -> specialised name.
                   (Map (s, Type s) s)

                   (Either s)

specExpr :: (IsString s, Ord s, Show s) => Expr (Type s) s -> Mono s (Expr (Type s) s)
specExpr = go S.empty

    where
    go bound = \case

        Term (Var t x) | x `S.notMember` bound ->

            asks (M.lookup x) >>= \case

                Just (qs, body) | not (S.null qs) ->
                    Term . Var t <$> specialise x qs body t

                _ ->
                    pure (Term (Var t x))

        Term tm ->
            pure (Term tm)

        App t f xs ->
            App t <$> go bound f <*> traverse (go bound) xs

        Lam t vs body ->
            Lam t vs <$> go (bound <> S.fromList vs) body

        Let bs body ->
            let bound' = bound <> S.fromList [ n | (_, n, _) <- bs ]
            in Let <$> traverse (\(t, n, e) -> (,,) t n <$> go bound' e) bs
                   <*> go bound' body

        DataCon t c xs ->
            DataCon t c <$> traverse (go bound) xs

        Case t scrut alts ->
            Case t <$> go bound scrut <*> traverse alt alts
            where
            alt (p, e) = (,) p <$> go (bound <> S.fromList (patternVars p)) e

        BinOp t op a b ->
            BinOp t op <$> go bound a <*> go bound b

-- | Get-or-create the specialisation of a generic function's body at one
-- concrete instantiation. The memo entry is recorded before recursing into
-- the specialised body, so a generic that calls itself (or a function in
-- its own binding group) at the same instantiation resolves back to the
-- copy already being built, instead of looping forever.
specialise :: (IsString s, Ord s, Show s) => s
                                          -> Set s
                                          -> Expr (Type s) s
                                          -> Type s
                                          -> Mono s s
specialise origName qs body concreteTy = do

    memo <- get

    case M.lookup (origName, concreteTy) memo of

        Just specName ->
            pure specName

        Nothing -> do
            matched <- lift (matchInstantiation qs (typeOf body) concreteTy)

            let subst    = totalise qs matched
                specName = specialisationName origName
                               [ subst M.! v | v <- typeVarsInOrder qs (typeOf body) ]

            put $! M.insert (origName, concreteTy) specName memo

            let substituted = mapExprType (substituteType (Subst subst)) body
            specialisedBody <- specExpr substituted

            mono <- lift (monoExpr specialisedBody)
            tell (Seq.singleton (Fun specName mono))

            pure specName

specialisationName :: (IsString s, Show s) => s -> [Type s] -> s
specialisationName origName args =
    fromString (renderName origName ++ "$" ++ argsPart)

    where
    argsPart | null args = "_"
             | otherwise = intercalate "_" (map mangle args)

    mangle = \case
        TyVar v    -> renderName v
        TyCon c    -> renderName c
        t@TyApp {} -> let (f, xs) = spine t []
                      in mangle f ++ "(" ++ intercalate "_" (map mangle xs) ++ ")"
        TyArr ps r -> "(" ++ intercalate "_" (map mangle ps) ++ "->" ++ mangle r ++ ")"

    spine (TyApp f x) acc = spine f (x : acc)
    spine t           acc = (t, acc)

-- | The quantified variables of a type, in order of first appearance.
typeVarsInOrder :: Ord s => Set s -> Type s -> [s]
typeVarsInOrder qs = nubOrd . go
    where
    go = \case
        TyVar v | v `S.member` qs -> [v]
        TyVar _    -> []
        TyCon _    -> []
        TyApp f x  -> go f <> go x
        TyArr ps r -> concatMap go ps <> go r

    nubOrd = goN S.empty
    goN _ [] = []
    goN seen (x : xs)
        | x `S.member` seen = goN seen xs
        | otherwise         = x : goN (S.insert x seen) xs

-- | Match a generalised function's own type against one concrete
-- instantiation of it, recovering the substitution from each quantified
-- variable to the concrete type it stands for at that use.
matchInstantiation :: (IsString s, Ord s, Show s) => Set s
                                                  -> Type s
                                                  -> Type s
                                                  -> Either s (Map s (Type s))
matchInstantiation qs generalised concrete = go generalised concrete

    where
    go (TyVar v) ct
        | v `S.member` qs = pure (M.singleton v ct)
        | otherwise       = pure mempty

    go (TyCon c) (TyCon c')
        | c == c' = pure mempty

    go (TyApp f x) (TyApp f' x') = do
        a <- go f f'
        b <- go x x'
        merge a b

    go (TyArr ps r) (TyArr ps' r')
        | length ps == length ps' =
            foldM merge mempty =<< sequence (go r r' : zipWith go ps ps')

    go _ _ =
        Left $ fromString [iii|
            Monomorphise: can't match generalised type #{renderType generalised}
            against concrete instantiation #{renderType concrete}
        |]

    merge a b
        | and (M.intersectionWith (==) a b) = pure (a <> b)
        | otherwise = Left $ fromString [iii|
            Monomorphise: inconsistent instantiation of #{renderType generalised}
            at #{renderType concrete}
        |]

-- | Bind whatever 'matchInstantiation' left out: a quantified variable that
-- doesn't occur in the function's own type, so no use of the function can
-- pin it down (or, for a root, every quantified variable). Every such
-- variable defaults to the same placeholder -- which one doesn't matter,
-- since nothing ever observes a value of that type.
totalise :: (IsString s, Ord s) => Set s -> Map s (Type s) -> Map s (Type s)
totalise qs matched =
    matched <> M.fromSet (const typeInt) (qs S.\\ M.keysSet matched)

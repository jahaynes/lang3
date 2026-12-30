module TypeSystem.Kinds ( Kind (..)
                        , checkInstanceKinds
                        , checkTypeKinds
                        , classKinds
                        , markEffects
                        , parameterKinds
                        , renderKind
                        , typeKinds
                        ) where

import Core.Module      (ClassDefn (..), InstanceDefn (..), Module (..), TypeSig (..))
import Core.Position    (Declared (..), Located, Positions, locateDeclared)
import TypeSystem.CallGraph (CallGraph (..), createPlan)
import TypeSystem.Effects (knownEffects)
import TypeSystem.Types (DataDefn (..), DCon (..), Effect (..), Pred (..), Type (..), renderName, renderType,
                         typeBytes, typeInt, typeWord)

import           Control.Monad                    (foldM, forM_, unless)
import           Control.Monad.Trans.Class        (lift)
import           Control.Monad.Trans.State.Strict (StateT, evalStateT, gets, mapStateT, modify)
import           Data.IntMap.Strict               (IntMap)
import qualified Data.IntMap.Strict as IM
import           Data.Map.Strict                  (Map)
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String                      (IsString, fromString)
import           Data.String.Interpolate          (iii)

-- | A type's kind is Star, or it takes a type of one kind to a type of
-- another: Maybe is Star -> Star. Or it's an effect, which only a type's
-- argument can be: in Parser e a = Parser (Slice ->e Result a), Parser is
-- KEffect -> Star -> Star.
data Kind = Star | KEffect | KArr !Kind !Kind
    deriving (Eq, Ord, Show)

renderKind :: Kind -> String
renderKind = \case
    Star            -> "*"
    KEffect         -> "effect"
    KArr a@KArr{} b -> "(" ++ renderKind a ++ ") -> " ++ renderKind b
    KArr a b        -> renderKind a ++ " -> " ++ renderKind b

-- | A kind while it's inferred, which can have variables.
data K = KStar | KEff | KFun K K | KVar Int
    deriving Eq

data Failure = Mismatch | Infinite

data St s =
    St { stNext  :: !Int
       , stSubst :: !(IntMap K)
       , stVars  :: !(Map s K)
       }

type KindM s = StateT (St s) (Either (Located s))

run :: Ord s => KindM s a -> Either (Located s) a
run m = evalStateT m (St 0 mempty mempty)

-- | The kinds of a module's own data types, and of the types it imports. A
-- parameter nothing constrains is a Star. Types that refer to each other are
-- inferred together, after those they use, whose kinds say where a type with no
-- slot has been given for one that has: see 'fitSlots'.
typeKinds :: (IsString s, Ord s, Show s) => Positions s -> Map s Kind -> [DataDefn s] -> Either (Located s) (Map s Kind)
typeKinds positions imported dataDefns = foldM group (imported <> builtins) (createPlan (CallGraph uses))
    where
    builtins = M.fromList [ (c, Star) | TyCon c <- [typeInt, typeBytes, typeWord] ]

    defns = M.fromList [ (t, d) | d@(DataDefn t _ _) <- dataDefns ]
    uses  = M.map (\(DataDefn _ _ dcs) -> S.fromList (concat [ typeNames f | DCon _ fs <- dcs, f <- fs ])) defns

    group known ts = typeKindsTogether positions known
        [ DataDefn t ps [ DCon c (map (fitSlots known) fs) | DCon c fs <- dcs ]
        | d@(DataDefn t _ _) <- dataDefns, t `S.member` ts, DataDefn _ ps dcs <- [d] ]

    typeNames = \case
        TyCon c      -> [c]
        TyKind _ c   -> [c]
        TyArr ps _ r -> concatMap typeNames (r : ps)
        TyApp f x    -> typeNames f <> typeNames x
        TyNoSlot t   -> typeNames t
        _            -> []

typeKindsTogether :: (IsString s, Ord s, Show s) => Positions s -> Map s Kind -> [DataDefn s] -> Either (Located s) (Map s Kind)
typeKindsTogether positions imported dataDefns = run $ do
    decls <- traverse (\d@(DataDefn _ ps _) -> (,) d <$> traverse (\p -> (,) p <$> fresh) ps) dataDefns
    let cons = M.fromList [ (c, foldr (KFun . snd) KStar pks) | (DataDefn c _ _, pks) <- decls ]
               `M.union` M.map fromKind imported
    forM_ decls $ \(DataDefn c _ dcs, pks) -> mapStateT (locateDeclared positions (DataType c)) $ do
        modify (\st -> st { stVars = M.fromList pks })
        sequence_ [ check cons [iii|constructor #{renderName dc} of data type #{renderName c}|] f KStar
                  | DCon dc fs <- dcs, f <- fs ]
    su <- gets stSubst
    pure (M.map (toKind su) cons)

-- | The kinds of the types a module's own classes are of, inferred together
-- from their methods and then their superclasses, and of the classes it
-- imports.
classKinds :: (IsString s, Ord s, Show s) => Positions s -> Map s Kind -> Map s Kind -> [ClassDefn s] -> Either (Located s) (Map s Kind)
classKinds positions types imported classes = run $ do
    own <- traverse (\cd -> (,) cd <$> fresh) classes
    let ks = M.fromList [ (c, k) | (ClassDefn _ c _ _, k) <- own ] `M.union` M.map fromKind imported
    forM_ own $ \(ClassDefn _ c v ms, k) -> mapStateT (locateDeclared positions (Class c)) $
        forM_ ms $ \(TypeSig m _ t) -> do
            modify (\st -> st { stVars = M.singleton v k })
            check (M.map fromKind types) [iii|the type of method #{renderName m}|] (fitSlots types t) KStar
    forM_ own $ \(ClassDefn ctx c _ _, k) -> mapStateT (locateDeclared positions (Class c)) $
        forM_ [ (s, ks') | Pred s _ <- ctx, Just ks' <- [M.lookup s ks] ] $ \(s, ks') ->
            unify' k ks' $ \su -> [iii|
                class #{renderName c} is of types of kind #{render su k}, but its superclass
                #{renderName s} is of types of kind #{render su ks'}
            |]
    su <- gets stSubst
    pure (M.map (toKind su) ks)

-- | Where a type that has a slot for an effect is needed, and one that hasn't is
-- given, make it one that has: the List of Wrap List {} Int, with
-- Wrap f e a = Wrap (f{e} a). See 'TyNoSlot'.
fitSlots :: Ord s => Map s Kind -> Type s -> Type s
fitSlots types = go
    where
    go t = case t of
        TyArr ps e r -> TyArr (map go ps) e (go r)
        TyApp f x    -> let f' = go f
                            x' = go x
                        in TyApp f' $ case (kindOf f', kindOf x') of
                               (Just (KArr (KArr KEffect k) _), Just k') | k == k' -> TyNoSlot x'
                               _                                                  -> x'
        TyNoSlot t'  -> TyNoSlot (go t')
        _            -> t

    -- If its head says: a variable's kind depends on what's around it.
    kindOf = \case
        TyCon c    -> M.lookup c types
        TyKind _ c -> M.lookup c types
        TyApp f _  | Just (KArr _ k) <- kindOf f -> Just k
        TyNoSlot t -> KArr KEffect <$> kindOf t
        _          -> Nothing

-- | Source writes an effect variable that's a type's argument like a type's,
-- Parser e a, and only its kind says it's an effect. Make those TyEff. Types
-- that aren't well-kinded are left alone, to be rejected when they're checked.
--
-- Types with no slot for an effect where one is needed are made to have one: see
-- 'fitSlots'. An instance's type can have no slot for an effect where its class's does,
-- like List in Functor List. It's made one that has: see 'TyNoSlot'.
markEffects :: (IsString s, Ord s, Show s) => Map s Kind -> Map s Kind -> Module a s -> Module a s
markEffects types classes md = md
    { getDataDefns = [ DataDefn t ps [ DCon c (map (mark (paramKinds t ps) . fitSlots types) fs) | DCon c fs <- dcs ]
                     | DataDefn t ps dcs <- getDataDefns md ]
    , getTypeSigs  = [ TypeSig n ctx (mark (varKinds mempty ctx t KStar) t) | TypeSig n ctx written <- getTypeSigs md, let t = fitSlots types written ]
    , getClasses   = [ ClassDefn ctx c v [ TypeSig m asks (mark (varKinds (ofClass c v) [] t KStar) t) | TypeSig m asks written <- ms, let t = fitSlots types written ]
                     | ClassDefn ctx c v ms <- getClasses md ]
    , getInstances = [ InstanceDefn ctx c (if noSlot then TyNoSlot marked else marked) ms
                     | InstanceDefn ctx c t ms <- getInstances md
                     , let kc     = M.lookup c classes
                           noSlot = or [ hasKind ctx t (fromKind k) | Just (KArr KEffect k) <- [kc] ]
                           k'     = case kc of
                               Just (KArr KEffect k) | noSlot -> fromKind k
                               _                              -> maybe KStar fromKind kc
                           marked = mark (varKinds mempty ctx t k') t ]
    }
    where
    hasKind ctx t k = either (const False) (const True) $ run $ do
        check (M.map fromKind types) "" t k
        mapM_ (constrain classes "") ctx

    paramKinds t ps = M.fromList (zip ps (maybe [] parameterKinds (M.lookup t types)))

    ofClass c v = foldMap (M.singleton v . fromKind) (M.lookup c classes)

    varKinds given ctx t k = either (const mempty) id $ run $ do
        modify (\st -> st { stVars = given })
        check (M.map fromKind types) "" t k
        mapM_ (constrain classes "") ctx
        gets (\st -> M.map (toKind (stSubst st)) (stVars st)) `asTypeOf` pure mempty

    mark kinds = go
        where
        go = \case
            TyVar v | M.lookup v kinds == Just KEffect -> TyEff (Effect mempty (S.singleton v))
            TyArr ps e r                               -> TyArr (map go ps) e (go r)
            TyApp f x                                  -> TyApp (go f) (go x)
            TyNoSlot t                                 -> TyNoSlot (go t)
            t                                          -> t

parameterKinds :: Kind -> [Kind]
parameterKinds = \case
    KArr a r -> a : parameterKinds r
    _        -> []

-- | A type is a Star, as a signature's is, and each type variable a
-- context constrains is of its class's kind.
checkTypeKinds :: (IsString s, Ord s, Show s) => Map s Kind -> Map s Kind -> String -> [Pred s] -> Type s -> Either (Located s) ()
checkTypeKinds types classes context ctx t = run $ do
    check (M.map fromKind types) context t KStar
    mapM_ (constrain classes context) ctx

-- | An instance's head is of its class's kind.
checkInstanceKinds :: (IsString s, Ord s, Show s) => Map s Kind -> Map s Kind -> InstanceDefn s -> Either (Located s) ()
checkInstanceKinds types classes (InstanceDefn ctx c t _) = run $ do
    k <- fresh
    check (M.map fromKind types) [iii|instance #{described}|] t k
    forM_ (M.lookup c classes) $ \kc ->
        unify' k (fromKind kc) $ \su -> [iii|
            class #{renderName c} is of types of kind #{renderKind kc}, but #{renderType t}
            has kind #{render su k}, in instance #{described}
        |]
    mapM_ (constrain classes [iii|the context of instance #{described}|]) ctx
    where
    described = renderName c ++ " " ++ renderType t

constrain :: (IsString s, Ord s, Show s) => Map s Kind -> String -> Pred s -> KindM s ()
constrain classes context (Pred c ct) =
    case (ct, M.lookup c classes) of
        (TyVar v, Just kc) -> do
            kv <- varKind v
            unify' kv (fromKind kc) $ \su -> [iii|
                type variable #{renderName v} has kind #{render su kv}, but class #{renderName c}
                is of types of kind #{renderKind kc}, in #{context}#{hint v (toKind su kv) kc}
            |]
        _ -> pure ()
    where
    hint v kv kc
        | kc == KArr KEffect kv = ": " ++ name ++ " can keep effects, so write " ++ name ++ "{e}, or " ++ name ++ "{} for none"
        | otherwise             = ""
        where
        name = renderName v

-- | Check a type has a kind, given its constructors'.
check :: (IsString s, Ord s, Show s) => Map s K -> String -> Type s -> K -> KindM s ()
check cons context whole expected = go [] whole
    where
    go args = \case
        TyApp f x -> go (x : args) f
        TyEff e -> do
            known e
            mapM_ effectVar (S.toList (effectVars e))
            unify' KEff expected $ \su -> [iii|
                the effect #{renderType (TyEff e)} is used as a type of kind #{render su expected} in #{context}
            |]
        TyView t -> go args t
        TyNoSlot t -> do
            k <- fresh
            unify' (KFun KEff k) expected $ \su -> [iii|#{renderType t} is used as a type of kind #{render su expected} in #{context}|]
            check cons context t k
        TyArr ps e r -> do
            known e
            mapM_ effectVar (S.toList (effectVars e))
            mapM_ (\p -> check cons context p KStar) (r : ps)
            unless (null args) $ failK [iii|a function type is applied to arguments in #{context}|]
            unify' KStar expected $ \su -> [iii|
                a function type is used as a type of kind #{render su expected} in #{context}
            |]
        TyVar v -> varKind v >>= applied [iii|type variable #{renderName v}|] args
        TyKind _ c -> go args (TyCon c)
        TyCon c -> maybe (failK [iii|unknown type #{renderName c} in #{context}|])
                         (applied [iii|type #{renderName c}|] args)
                         (M.lookup c cons)

    known e = forM_ (S.toList (effectNames e S.\\ knownEffects)) $ \n ->
        failK [iii|unknown effect #{renderName n} in #{context}|]

    effectVar v = varKind v >>= \k -> unify' KEff k $ const [iii|#{renderName v} is both a type and an effect in #{context}|]

    applied name args kh = do
        kas <- traverse (\a -> fresh >>= \k -> k <$ check cons context a k) args
        su  <- gets stSubst
        case unify su kh (foldr KFun expected kas) of
            Right su' -> modify (\st -> st { stSubst = su' })
            Left failure -> failK (explain context whole expected su name args kh kas failure)

-- | Why a type constructor or variable can't be given its arguments: too
-- many or too few, one of the wrong kind, or the result of the wrong kind.
explain :: Show s => String -> Type s -> K -> IntMap K -> String -> [Type s] -> K -> [K] -> Failure -> String
explain context whole expected su name args kh kas failure =
    case [ (a, p, k) | (a, p, k) <- zip3 args params kas, isMismatch (unify su p k) ] of
        _ | fewer || more -> [iii|#{name} takes #{length params} argument(s), but is given #{given} in #{context}|]
        (a, p, k) : _ -> [iii|
            #{name} needs an argument of kind #{render su p}, but #{renderType a} has kind
            #{render su k}, in #{context}
        |]
        [] -> case failure of
            Infinite -> [iii|#{name} would need an infinite kind in #{context}|]
            Mismatch -> [iii|
                #{renderType whole} has kind #{render su (foldr KFun end (drop given params))}, but
                needs kind #{render su expected} in #{context}
            |]
    where
    (params, end) = arrows (zonk su kh)
    given         = length args
    fewer         = given < length params && walk su expected == KStar
    more          = given > length params && end == KStar

    isMismatch = either (const True) (const False)

varKind :: Ord s => s -> KindM s K
varKind v = gets (M.lookup v . stVars) >>= maybe new pure
    where
    new = do
        k <- fresh
        modify (\st -> st { stVars = M.insert v k (stVars st) })
        pure k

fresh :: KindM s K
fresh = do
    n <- gets stNext
    modify (\st -> st { stNext = n + 1 })
    pure (KVar n)

unify' :: IsString s => K -> K -> (IntMap K -> String) -> KindM s ()
unify' a b message = do
    su <- gets stSubst
    either (const (failK (message su))) (\su' -> modify (\st -> st { stSubst = su' })) (unify su a b)

unify :: IntMap K -> K -> K -> Either Failure (IntMap K)
unify su a b = case (walk su a, walk su b) of
    (KVar x, KVar y) | x == y   -> Right su
    (KVar x, t)                 -> bind x t
    (t, KVar x)                 -> bind x t
    (KStar, KStar)              -> Right su
    (KEff, KEff)                -> Right su
    (KFun a1 r1, KFun a2 r2)    -> unify su a1 a2 >>= \su' -> unify su' r1 r2
    _                           -> Left Mismatch
    where
    bind x t | occurs x t = Left Infinite
             | otherwise  = Right (IM.insert x t su)
    occurs x t = case walk su t of
        KVar y   -> x == y
        KFun p r -> occurs x p || occurs x r
        _        -> False

walk :: IntMap K -> K -> K
walk su = \case
    KVar x | Just t <- IM.lookup x su -> walk su t
    t                                 -> t

zonk :: IntMap K -> K -> K
zonk su t = case walk su t of
    KFun a r -> KFun (zonk su a) (zonk su r)
    t'       -> t'

arrows :: K -> ([K], K)
arrows = \case
    KFun a r -> let (ps, end) = arrows r in (a : ps, end)
    t        -> ([], t)

-- | Unsolved, a kind is a Star.
toKind :: IntMap K -> K -> Kind
toKind su t = case zonk su t of
    KFun a r -> KArr (toKind su a) (toKind su r)
    KEff     -> KEffect
    _        -> Star

fromKind :: Kind -> K
fromKind = \case
    Star     -> KStar
    KEffect  -> KEff
    KArr a r -> KFun (fromKind a) (fromKind r)

render :: IntMap K -> K -> String
render su = renderKind . toKind su

failK :: IsString s => String -> KindM s a
failK = lift . Left . fromString

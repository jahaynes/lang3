module TypeSystem.Signatures ( InstanceOf (..)
                             , Name
                             , Scheme (..)
                             , Signatures (..)
                             , Ty
                             , arrowOf
                             , hasMarks
                             , isVar
                             , matching
                             , methodOf
                             , plain
                             , signaturesOf
                             ) where

import Core.Expression
import Core.Module       (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), TypeSig (..), instanceHead)
import TypeSystem.Common (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe      (listToMaybe)
import           Data.Set        (Set)
import qualified Data.Set as S

-- What a program's types say about memory: which are linear, and what each
-- function's signature promises with view, sealed and once. 'TypeSystem.Reach'
-- and 'TypeSystem.Linear' check that those promises are kept.

type Name = ByteString

type Ty = Type Name

data Scheme = Scheme ![Pred Name] !Ty

-- | What's known of a program's functions, constructors, types and classes,
-- with what they say about memory.
data Signatures =
    Signatures { sgFunctions :: !(Map Name Scheme)
               , sgTypes     :: !(Map Name ([Name], [[Ty]]))
               , sgClasses   :: !(Map Name ([Name], Name, [Ty]))
               , sgMethods   :: !(Map Name (Name, Name, Ty))
                 -- ^ each method's class, its variable, and its type as it's
                 -- written
               , sgLinear    :: !(Set Name)
               , sgOnce      :: !(Map Name (Set Name))
                 -- ^ the type variables of a function's that can be linear
               , sgViewed    :: !(Map Name (Set Name))
                 -- ^ those that can as well, as it only views them, once
                 -- 'TypeSystem.Linear' has found which do
               , sgInstances :: !(Map (Name, Name) InstanceOf)
                 -- ^ by class and type constructor
               }

-- | An instance's context, the types its head's type constructor is given, and
-- the type variables there that are marked once, which can be linear.
data InstanceOf =
    InstanceOf { inContext :: ![Pred Name]
               , inHead    :: ![Ty]
               , inOnce    :: !(Set Name)
               }

instance Semigroup Signatures where
    Signatures f t c m l o v i <> Signatures f' t' c' m' l' o' v' i' =
        Signatures (f <> f') (t <> t') (c <> c') (m <> m') (l <> l') (o <> o') (v <> v') (i <> i')

instance Monoid Signatures where
    mempty = Signatures mempty mempty mempty mempty mempty mempty mempty mempty

-- | Those a module defines, given it as it was written, and as it was inferred.
signaturesOf :: Signatures -> Module a Name -> Module (Expr Ty Name) Name -> Signatures
signaturesOf imported written typed =
    Signatures { sgFunctions = M.map (\(Scheme ctx t) -> Scheme ctx (withoutOnce t)) functions
               , sgTypes     = M.fromList [ (t, (vs, map snd dcs)) | (t, vs, dcs) <- datas ]
               , sgClasses   = M.fromList [ (c, ([ s | Pred s _ <- ctx ], v, map snd ms)) | ClassDefn ctx c v ms <- getClasses typed ]
               , sgMethods   = own
               , sgLinear    = S.fromList (getLinear written)
               , sgOnce      = M.filter (not . S.null) (M.map (\(Scheme _ t) -> onceIn t) functions)
               , sgViewed    = mempty
               , sgInstances = M.fromList [ ((c, instanceHead t), InstanceOf ctx (maybe [] snd (splitTyCon (plain t))) (onceIn t'))
                                          | (InstanceDefn ctx c t _, InstanceDefn _ _ t' _) <- zip (getInstances typed) (getInstances written) ]
               }
    where
    functions = M.fromList $
        [ (f, Scheme (M.findWithDefault [] f (getContexts typed)) (marked f (typeOfExpr e))) | Fun f e <- getFunDefns typed ]
        <> [ (f, Scheme ctx t) | TypeSig f ctx t <- getForeigns written ]
        <> [ (m, Scheme [Pred c (TyVar v)] (overlay t t')) | (ClassDefn _ c v ms, ClassDefn _ _ _ ms') <- zip (getClasses written) (getClasses typed)
                                                          , ((m, t), (_, t')) <- zip ms ms' ]
        <> [ (c, Scheme [] (tyArr fs (foldl TyApp (TyCon t) (map TyVar vs)))) | (t, vs, dcs) <- datas, (c, fs) <- dcs ]

    datas = [ (t, vs, [ (c, map withoutOnce (zipWith overlay fs fs')) | (DCon c fs, DCon _ fs') <- zip dcs dcs' ])
            | (DataDefn t vs dcs, DataDefn _ _ dcs') <- zip (getDataDefns written) (getDataDefns typed) ]

    marked f t = maybe t (`overlay` t) (M.lookup f promised)

    promised = M.fromList ([ (f, t) | TypeSig f _ t <- getTypeSigs written ] <> methods)

    own = M.fromList [ (m, (c, v, t)) | ClassDefn _ c v ms <- getClasses written, (m, t) <- ms ]

    -- An instance's methods promise what its class's do, wherever that's from.
    methods = [ (f, substituteType (Subst (M.singleton v head')) t)
              | InstanceDefn _ c head' ms <- getInstances typed, (m, f) <- ms
              , Just (_, (_, v, t)) <- [methodOf (own <> sgMethods imported) c m] ]

-- | A class's method, that an instance has by its name without a module.
methodOf :: Map Name (Name, Name, Ty) -> Name -> Name -> Maybe (Name, (Name, Name, Ty))
methodOf methods c m =
    listToMaybe [ x | x@(m', (c', _, _)) <- M.toList methods, c' == c, m' == m || ("." <> m) `C8.isSuffixOf` m' ]

-- * Types and their marks

-- | A type as it was inferred, with the marks of how it was written.
overlay :: Ty -> Ty -> Ty
overlay written t = case (written, t) of
    (TyMark m w, _)                -> TyMark m (overlay w t)
    (_, TyNoSlot t')               -> TyNoSlot (overlay written t')
    (TyArr ps _ r, TyArr ps' e r') | length ps == length ps' -> TyArr (zipWith overlay ps ps') e (overlay r r')
    (TyApp f x, TyApp f' x')       -> TyApp (overlay f f') (overlay x x')
    _                              -> t

-- | The type variables marked once.
onceIn :: Ty -> Set Name
onceIn = \case
    TyMark Once (TyVar v) -> S.singleton v
    TyMark _ t            -> onceIn t
    TyArr ps _ r          -> foldMap onceIn (r : ps)
    TyApp f x             -> onceIn f <> onceIn x
    TyNoSlot t            -> onceIn t
    _                     -> mempty

withoutOnce :: Ty -> Ty
withoutOnce = \case
    TyMark Once t -> withoutOnce t
    TyMark m t    -> TyMark m (withoutOnce t)
    TyArr ps e r  -> TyArr (map withoutOnce ps) e (withoutOnce r)
    TyApp f x     -> TyApp (withoutOnce f) (withoutOnce x)
    TyNoSlot t    -> TyNoSlot (withoutOnce t)
    t             -> t

hasMarks :: Ty -> Bool
hasMarks = \case
    TyMark _ _   -> True
    TyArr ps _ r -> any hasMarks (r : ps)
    TyApp f x    -> hasMarks f || hasMarks x
    TyNoSlot t   -> hasMarks t
    _            -> False

-- | Without effects, which nothing here depends on, or slots that aren't there.
plain :: Ty -> Ty
plain = go . eraseEffects
    where
    go = \case
        TyArr ps e r -> TyArr (map go ps) e (go r)
        TyApp f x    -> tyApp (go' f) (go x)
        TyNoSlot t   -> go t
        TyMark m t   -> TyMark m (go t)
        t            -> t

    go' = \case
        TyNoSlot t -> TyNoSlot (go t)
        TyMark m t -> TyMark m (go' t)
        t          -> go t

typeOfExpr :: Expr Ty Name -> Ty
typeOfExpr = \case
    Term (Var t _)  -> t
    Term (LitInt _) -> typeInt
    Term (LitWord _) -> typeWord
    Term (LitString _) -> typeBytes
    App t _ _       -> t
    Lam t _ _       -> t
    Let _ b         -> typeOfExpr b
    DataCon t _ _   -> t
    Case t _ _      -> t
    BinOp t _ _ _   -> t

arrowOf :: Ty -> Maybe ([Ty], Ty)
arrowOf = \case
    TyArr ps _ r -> Just (ps, r)
    TyMark _ t   -> arrowOf t
    TyNoSlot t   -> arrowOf t
    _            -> Nothing

matching :: Ty -> Ty -> Subst Name
matching general t =
    Subst (either (const mempty) id (matchInstantiation (S.fromList (typeVarsInOrder general')) general' (eraseEffects (withoutMarks t))))
    where
    general' = eraseEffects (withoutMarks general)

isVar :: Ty -> Bool
isVar = \case
    TyVar _ -> True
    _       -> False

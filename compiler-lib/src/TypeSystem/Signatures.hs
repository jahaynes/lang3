module TypeSystem.Signatures ( Name
                             , Scheme (..)
                             , Signatures (..)
                             , Ty
                             , arrowOf
                             , fieldsOf
                             , kindOf
                             , overlay
                             , signaturesOf
                             , spine
                             , tidy
                             , writtenViews
                             ) where

import Core.Expression
import Core.Module       (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), TypeSig (..))
import TypeSystem.Classes (headVars)
import TypeSystem.Common (Subst (..), substituteType)
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe      (listToMaybe)
import           Data.Set        (Set)
import qualified Data.Set as S

-- What a program's types say about memory, with view and linear, for
-- 'TypeSystem.Reach' and 'TypeSystem.Linear'.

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
               , sgInstances :: !(Map (Name, Name) ([Name], [Pred Name]))
                 -- ^ by class and type, the variables of its head and its context
               , sgLinears   :: !(Set Name)
                 -- ^ the types that are declared linear
               , sgKeeps     :: !(Map Name [Bool])
                 -- ^ of each function that's defined with parameters, which of them may
                 -- be in what it gives: see 'TypeSystem.Reach'
               }

instance Semigroup Signatures where
    Signatures f t c m i l k <> Signatures f' t' c' m' i' l' k' = Signatures (f <> f') (t <> t') (c <> c') (m <> m') (i <> i') (l <> l') (k <> k')

instance Monoid Signatures where
    mempty = Signatures mempty mempty mempty mempty mempty mempty mempty

-- | Those a module defines, given it as it was written, and as it was inferred.
signaturesOf :: Signatures -> Module a Name -> Module (Expr Ty Name) Name -> Signatures
signaturesOf imported written typed =
    Signatures { sgFunctions = functions
               , sgTypes     = M.fromList [ (t, (vs, map snd dcs)) | (t, vs, dcs) <- datas ]
               , sgClasses   = M.fromList [ (c, ([ s | Pred s _ <- ctx ], v, [ t | TypeSig _ _ t <- ms ])) | ClassDefn ctx c v ms <- getClasses typed ]
               , sgMethods   = own
               , sgInstances = M.fromList [ ((c, k), (headVars args, ctx)) | InstanceDefn ctx c t _ <- getInstances typed, Just (k, args) <- [splitTyCon t] ]
               , sgLinears   = getLinears typed
               , sgKeeps     = mempty
               }
    where
    functions = M.fromList $
        [ (f, Scheme (M.findWithDefault [] f (getContexts typed)) (marked f e)) | Fun f e <- getFunDefns typed ]
        <> [ (f, Scheme ctx t) | TypeSig f ctx t <- getForeigns written ]
        <> [ (m, Scheme (Pred c (TyVar v) : [ p | p@(Pred s _) <- ctx, isMemoryClass s ] <> asks) (overlay t t'))
           | (ClassDefn ctx c v ms, ClassDefn _ _ _ ms') <- zip (getClasses written) (getClasses typed)
           , (TypeSig m asks t, TypeSig _ _ t') <- zip ms ms' ]
        <> [ (c, Scheme [] (tyArr fs (foldl TyApp (TyCon t) (map TyVar vs)))) | (t, vs, dcs) <- datas, (c, fs) <- dcs ]

    datas = [ (t, vs, [ (c, zipWith overlay fs fs') | (DCon c fs, DCon _ fs') <- zip dcs dcs' ])
            | (DataDefn t vs dcs, DataDefn _ _ dcs') <- zip (getDataDefns written) (getDataDefns typed) ]

    -- A signature has the last word, and a lambda's own views are checked against it.
    marked f e = maybe (writtenViews e t) (`overlay` t) (M.lookup f signed)
        where t = typeOfExpr e

    signed = M.fromList ([ (f, t) | TypeSig f _ t <- getTypeSigs written ] <> methods)

    own = M.fromList [ (m, (c, v, t)) | ClassDefn _ c v ms <- getClasses written, TypeSig m _ t <- ms ]

    -- An instance's methods view what its class's do, wherever that's from.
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
    (TyView w, _)                -> TyView (overlay w t)
    (_, TyNoSlot t')               -> TyNoSlot (overlay written t')
    (TyArr ps _ r, TyArr ps' e r') | length ps == length ps' -> TyArr (zipWith overlay ps ps') e (overlay r r')
    (TyApp f x, TyApp f' x')       -> TyApp (overlay f f') (overlay x x')
    _                              -> t

-- | The type of a lambda, with a view for each parameter that it's written with.
writtenViews :: Expr t Name -> Ty -> Ty
writtenViews e t = case (e, t) of
    (Lam _ vs b, TyArr ps eff r) | length vs == length ps ->
        TyArr [ if viewed then TyView p else p | (viewed, p) <- zip (viewedParams vs b) ps ] eff (writtenViews (inside b) r)
    (_, TyNoSlot t') -> TyNoSlot (writtenViews e t')
    _                -> t
    where
    inside = \case
        Case _ _ [(PViewed, b)]       -> inside b
        Case _ _ [(PDataCon _ [], b)] -> inside b
        b                             -> b

-- | The types of a constructor's fields, given that of the whole. In something linear, what
-- has the type itself in it is linear too.
fieldsOf :: Signatures -> Name -> Ty -> [Ty]
fieldsOf sigs c t = case M.lookup c (sgFunctions sigs) of
    Just (Scheme _ s) | (fs, r) <- maybe ([], tidy s) id (arrowOf (tidy s)), (TyCon self, vs) <- spine r ->
        let raised = maybe id (`withItself` self) (kindOf t)
            su     = Subst (M.fromList (zip [ v | v <- map name vs ] (snd (spine t))))
        in map (tidy . substituteType su . raised) fs
    _ -> []
    where
    name = \case
        TyVar v -> v
        _       -> ""

-- | Its kind, if it's not known to be ordinary. A view can be of something of either.
kindOf :: Ty -> Maybe Ty
kindOf t = case fst (spine t) of
    TyKind k _ -> Just k
    _          -> Nothing

-- | What a type is of, and what that's given.
spine :: Ty -> (Ty, [Ty])
spine = along []
    where
    along xs = \case
        TyApp f x  -> along (x : xs) f
        TyNoSlot f -> along xs f
        TyView f   -> along xs f
        t          -> (t, xs)

-- | Without effects, which nothing here depends on, or slots that aren't there.
tidy :: Ty -> Ty
tidy = go . eraseEffects
    where
    go = \case
        TyArr ps e r -> TyArr (map go ps) e (go r)
        TyApp f x    -> tyApp (go' f) (go x)
        TyNoSlot t   -> go t
        TyView t   -> TyView (go t)
        t            -> t

    go' = \case
        TyNoSlot t -> TyNoSlot (go t)
        TyView t -> TyView (go' t)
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
    TyView t   -> arrowOf t
    TyNoSlot t   -> arrowOf t
    _            -> Nothing

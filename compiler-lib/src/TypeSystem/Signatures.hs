module TypeSystem.Signatures ( Name
                             , Scheme (..)
                             , Signatures (..)
                             , Ty
                             , arrowOf
                             , hasMarks
                             , isVar
                             , matching
                             , overlay
                             , plain
                             , signaturesOf
                             , tidy
                             ) where

import Core.Expression
import Core.Module       (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), TypeSig (..))
import TypeSystem.Common (Subst (..), matchInstantiation, substituteType, typeVarsInOrder)
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe      (listToMaybe)
import qualified Data.Set as S

-- What a program's types say about memory: what each function's signature
-- promises with view and sealed. 'TypeSystem.Reach' checks that those promises
-- are kept.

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
               }

instance Semigroup Signatures where
    Signatures f t c m <> Signatures f' t' c' m' = Signatures (f <> f') (t <> t') (c <> c') (m <> m')

instance Monoid Signatures where
    mempty = Signatures mempty mempty mempty mempty

-- | Those a module defines, given it as it was written, and as it was inferred.
signaturesOf :: Signatures -> Module a Name -> Module (Expr Ty Name) Name -> Signatures
signaturesOf imported written typed =
    Signatures { sgFunctions = functions
               , sgTypes     = M.fromList [ (t, (vs, map snd dcs)) | (t, vs, dcs) <- datas ]
               , sgClasses   = M.fromList [ (c, ([ s | Pred s _ <- ctx ], v, map snd ms)) | ClassDefn ctx c v ms <- getClasses typed ]
               , sgMethods   = own
               }
    where
    functions = M.fromList $
        [ (f, Scheme (M.findWithDefault [] f (getContexts typed)) (marked f (typeOfExpr e))) | Fun f e <- getFunDefns typed ]
        <> [ (f, Scheme ctx t) | TypeSig f ctx t <- getForeigns written ]
        <> [ (m, Scheme [Pred c (TyVar v)] (overlay t t')) | (ClassDefn _ c v ms, ClassDefn _ _ _ ms') <- zip (getClasses written) (getClasses typed)
                                                          , ((m, t), (_, t')) <- zip ms ms' ]
        <> [ (c, Scheme [] (tyArr fs (foldl TyApp (TyCon t) (map TyVar vs)))) | (t, vs, dcs) <- datas, (c, fs) <- dcs ]

    datas = [ (t, vs, [ (c, zipWith overlay fs fs') | (DCon c fs, DCon _ fs') <- zip dcs dcs' ])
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

hasMarks :: Ty -> Bool
hasMarks = \case
    TyMark _ _   -> True
    TyArr ps _ r -> any hasMarks (r : ps)
    TyApp f x    -> hasMarks f || hasMarks x
    TyNoSlot t   -> hasMarks t
    _            -> False

-- | Without effects, which nothing here depends on, or slots that aren't there. Something
-- linear is taken for something ordinary, that could be in an arena: that only refuses more.
plain :: Ty -> Ty
plain = asOrdinary . tidy
    where
    asOrdinary = \case
        TyArr ps e r -> TyArr (map asOrdinary ps) e (asOrdinary r)
        TyApp f x    -> TyApp (asOrdinary f) (asOrdinary x)
        TyNoSlot t   -> TyNoSlot (asOrdinary t)
        TyMark m t   -> TyMark m (asOrdinary t)
        TyKind _ t   -> TyCon t
        t            -> t

-- | The same, but for what's linear, which still is.
tidy :: Ty -> Ty
tidy = go . eraseEffects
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
    Subst (either (const mempty) id (matchInstantiation (S.fromList (typeVarsInOrder general')) general' (plain (withoutMarks t))))
    where
    general' = plain (withoutMarks general)

isVar :: Ty -> Bool
isVar = \case
    TyVar _ -> True
    _       -> False

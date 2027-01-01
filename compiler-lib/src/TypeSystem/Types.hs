{-# LANGUAGE DeriveFunctor #-}

module TypeSystem.Types ( DataDefn (..)
                        , DCon (..)
                        , Effect (..)
                        , MType (..)
                        , Polytype (..)
                        , Pred (..)
                        , Type (..)
                        , TypeLike (..)
                        , TypeView (..)
                        , anyElement
                        , arity
                        , elementsOf
                        , eraseEffects
                        , isKindVar
                        , isMemoryClass
                        , layoutEffect
                        , isTupleName
                        , layoutType
                        , layoutTypeAt
                        , linear
                        , isLinearName
                        , linearName
                        , mapEffects
                        , withoutMarks
                        , renderEffect
                        , renderName
                        , renderType
                        , splitTyCon
                        , withItself
                        , tyArr
                        , typeBool
                        , typeInt
                        , typeBytes
                        , typeLinearBytes
                        , typeUnit
                        , typeWord
                        ) where

import Pretty.Common    (parensIf)
import TypeSystem.Class (LitTypes (..))

import           Data.List   (intercalate, intersperse)
import           Data.Set    (Set)
import qualified Data.Set as S
import           Data.String (IsString (..))

-- | Type application is curried: @Either a b@ is
-- @TyApp (TyApp (TyCon "Either") a) b@, and 'TyCon' is always nullary.
--
-- Arrows are n-ary: a function's arity is part of its type, so
-- @TyArr [a, b] c@ (takes two arguments at once) and
-- @TyArr [a] (TyArr [b] c)@ (takes one, returning a function that takes
-- one) are different types, and don't unify. A 'TyArr' never has an empty
-- parameter list: build arrows with 'tyArr', which keeps that invariant.
--
-- An arrow has the effect of calling it with all its arguments.
data Type s = TyVar s
            | TyCon s
            | TyArr ![Type s] !(Effect s) !(Type s)
            | TyApp !(Type s) !(Type s)
            | TyEff !(Effect s)  -- ^ a data type's argument that's an effect: the e of Parser e a
            | TyView !(Type s)
              -- ^ A parameter that's only looked at. Only 'TypeSystem.Marks' and
              -- 'TypeSystem.Linear' see these: see 'withoutMarks'.
            | TyKind !(Type s) !s
              -- ^ A data type, and which kind of it: 'linear', or a type variable
              -- if that's still to be found out. One that's ordinary is only a
              -- 'TyCon'. In both kinds it has the same constructors.
                deriving (Eq, Ord)

linear :: IsString s => Type s
linear = TyCon "linear"

-- | In a data type's fields, what has the type itself in it is of the same kind as the
-- whole: a linear Tree's children are in a linear List. What it's of is left alone, so a
-- linear List (List Int) has ordinary lists in it.
withItself :: Eq s => Type s -> s -> Type s -> Type s
withItself kind self = go False
    where
    -- Whether it's what something is of, that has the type in it.
    go around t = case t of
        TyCon c | around || c == self -> TyKind kind c
        TyApp f x | around || mentions f || mentions x -> TyApp (go True f) (go False x)
        TyArr ps e r -> TyArr (map (go False) ps) e (go False r)
        TyView t'  -> TyView (go around t')
        _            -> t

    mentions = \case
        TyCon c      -> c == self
        TyApp f x    -> mentions f || mentions x
        TyArr ps _ r -> any mentions (r : ps)
        TyView t   -> mentions t
        _            -> False

-- | What a signature asks of its type variables' memory, written like a class. With Any
-- a, it can be linear, and with Drop a too, it can be dropped. Neither has instances or
-- methods, so inference passes them on, and 'TypeSystem.Linear' checks them.
isMemoryClass :: (IsString s, Eq s) => s -> Bool
isMemoryClass c = c `elem` ["Any", "Drop", anyElement]

-- | What Any a is, in the type of a class's method that has the class's own type of a, as
-- in class Any f => Functor f, with
--
--     map : (Any a, Any b) => (a -> b, f a) -> f b
--
-- What's ordinary only holds what's ordinary, so a and b can be linear just where f is: for
-- a linear List, but not for a List, or for an f that could be either. A view f a makes no
-- difference, as looking at something is the same for both. It can't be written:
-- 'Core.Module.withElements' finds which these are.
anyElement :: IsString s => s
anyElement = "Any$"

-- | What a method asks of its type variables, for the class's type at one of its uses, or in
-- an instance.
elementsOf :: (IsString s, Eq s) => Type s -> [Pred s] -> [Pred s]
elementsOf container = concatMap $ \case
    Pred c t | c == anyElement -> [ Pred "Any" t | isLinear container ]
    p                          -> [p]
    where
    isLinear = \case
        TyApp f _  -> isLinear f
        TyView t   -> isLinear t
        TyKind k _ -> k == linear
        _          -> False

-- | What a linear one is called where types are only names.
linearName :: (IsString s, Show s) => s -> s
linearName t = fromString ("linear " <> renderName t)

-- | Whether 'linearName' gave it.
isLinearName :: Show s => s -> Bool
isLinearName t = take 7 (renderName t) == "linear "

-- | What stands for which kind a view is of, in a signature: see 'Core.Module.eitherKind'.
isKindVar :: Show s => s -> Bool
isKindVar v = take 5 (renderName v) == "kind$"

-- | Without view.
withoutMarks :: Type s -> Type s
withoutMarks = \case
    TyArr ps e r -> TyArr (map withoutMarks ps) e (withoutMarks r)
    TyApp f x    -> TyApp (withoutMarks f) (withoutMarks x)
    TyView t   -> withoutMarks t
    t            -> t

-- | What a call may do: named effects, and effect variables. A pure call
-- has none. Type and effect variables share one namespace.
data Effect s =
    Effect { effectNames :: !(Set s)
           , effectVars  :: !(Set s)
           } deriving (Eq, Ord, Show)

instance Ord s => Semigroup (Effect s) where
    Effect ns vs <> Effect ns' vs' = Effect (ns <> ns') (vs <> vs')

instance Ord s => Monoid (Effect s) where
    mempty = Effect mempty mempty

mapEffects :: (Effect s -> Effect s) -> Type s -> Type s
mapEffects f = go
    where
    go = \case
        TyArr ps e r -> TyArr (map go ps) (f e) (go r)
        TyApp g x    -> TyApp (go g) (go x)
        TyEff e      -> TyEff (f e)
        TyView t   -> TyView (go t)
        t            -> t

eraseEffects :: Ord s => Type s -> Type s
eraseEffects = mapEffects (const mempty)

-- | Effects only matter to the type checker, so a monomorphic type has none.
data MType s = MTyCon s
             | MTyArr ![MType s] !(MType s)
             | MTyApp !(MType s) !(MType s)
                deriving (Eq, Ord, Functor)

data TypeView s t = VarView s
                  | ConView s
                  | ArrView [t] (Effect s) t
                  | AppView t t
                  | EffView (Effect s)
                  | LinearView s

class TypeLike t where
    viewType :: t s -> TypeView s (t s)
    arrow    :: Ord s => [t s] -> t s -> t s

instance TypeLike Type where
    viewType = \case
        TyVar v      -> VarView v
        TyCon c      -> ConView c
        TyArr ps e r -> ArrView ps e r
        TyApp f x    -> AppView f x
        TyEff e      -> EffView e
        TyView t   -> viewType t
        TyKind (TyCon _) t -> LinearView t
        TyKind _ t   -> ConView t
    arrow ps = TyArr ps mempty

instance TypeLike MType where
    viewType = \case
        MTyCon c    -> ConView c
        MTyArr ps r -> ArrView ps (Effect S.empty S.empty) r
        MTyApp f x  -> AppView f x
    arrow = MTyArr

-- | A pure arrow from the given parameters. With none, it's just the result
-- type: @\\ -> e@ and @e []@ have @e@'s type.
tyArr :: (TypeLike t, Ord s) => [t s] -> t s -> t s
tyArr [] r = r
tyArr ps r = arrow ps r

-- | How many arguments a value of this type takes at once: 0 for anything
-- but an arrow.
arity :: TypeLike t => t s -> Int
arity t = case viewType t of
    ArrView ps _ _ -> length ps
    _              -> 0

instance Show s => Show (Type s) where
    show = showType

instance Show s => Show (MType s) where
    show = showType

showType :: (TypeLike t, Show s) => t s -> String
showType t = case viewType t of
    VarView v      -> show v
    ConView c      -> show c
    ArrView ps e r -> "(" ++ showParams (map showType ps) ++ layoutArrow show e ++ showType r ++ ")"
    AppView f x    -> "(" ++ showType f ++ " " ++ showType x ++ ")"
    EffView e      -> layoutEffect show e
    LinearView c   -> "linear " ++ show c
    where
    showParams [p] = p
    showParams ps  = "(" ++ intercalate ", " ps ++ ")"

-- | Whether a name is what a pair is called, or more parts than two. It's Core.(,) where
-- it was written as (a, b), until names are looked up.
isTupleName :: Int -> String -> Bool
isTupleName parts c = parts > 1 && c `elem` [name, "Core." <> name]
    where
    name = "(" <> replicate (parts - 1) ',' <> ")"

-- | A type as it's written in source: @(Int, Int) -> Int@ takes two
-- arguments at once, and @Int -> Int -> Int@ takes one, returning a function.
layoutType :: (TypeLike t, IsString b, Monoid b, Show s) => (s -> b) -> t s -> b
layoutType = layoutTypeAt 0

-- | At precedence 0 (anywhere), 1 (an arrow's parameter, or the head of an
-- application) or 2 (an application's argument).
layoutTypeAt :: (TypeLike t, IsString b, Monoid b, Show s) => Int -> (s -> b) -> t s -> b
layoutTypeAt p0 name = go p0
    where
    go p t = case viewType t of
        VarView v      -> name v
        ConView c      -> name c
        LinearView c   -> parensIf (p > 1) ("linear " <> name c)
        AppView _ _
            | (h, ts) <- applied t, Just mark <- tuple (length ts) h -> parensIf (p > (1 :: Int) && mark) ((if mark then "linear " else "") <> params ts)
        AppView f x    -> parensIf (p > (1 :: Int)) (go 1 f <> argument f x)
        ArrView ps e r -> parensIf (p > 0) (params ps <> layoutArrow name e <> go 0 r)
        EffView e      -> case (S.toList (effectNames e), S.toList (effectVars e)) of
                              ([], [v]) -> name v
                              _         -> layoutEffect name e

    applied t = case viewType t of
        AppView f x -> let (h, ts) = applied f in (h, ts <> [x])
        _           -> (t, [])

    -- Whether it's a pair's, or more, and if so whether that's linear.
    tuple n t = case viewType t of
        ConView c    | isTuple n c -> Just False
        LinearView c | isTuple n c -> Just True
        _                          -> Nothing

    isTuple n = isTupleName n . renderName

    -- A type variable's effect is next to it, f{e} a.
    argument f x = case (viewType f, viewType x) of
        (VarView _, EffView e) -> layoutEffect name e
        _                      -> " " <> go 2 x

    params [q] = go 1 q
    params ps  = "(" <> commas (map (go 0) ps) <> ")"

layoutArrow :: (IsString b, Monoid b) => (s -> b) -> Effect s -> b
layoutArrow name e@(Effect ns vs)
    | null ns && null vs = " -> "
    | otherwise          = " ->" <> layoutEffect name e <> " "

-- | In braces: {IO, e}.
layoutEffect :: (IsString b, Monoid b) => (s -> b) -> Effect s -> b
layoutEffect name (Effect ns vs) = "{" <> commas (map name (S.toList ns <> S.toList vs)) <> "}"

commas :: (IsString b, Monoid b) => [b] -> b
commas = mconcat . intersperse ", "

renderEffect :: Show s => Effect s -> String
renderEffect (Effect ns vs) = commas (map renderName (S.toList ns <> S.toList vs))

-- | A type as it reads in an error message: @(Int, Int) -> List a@.
-- Names are shown without the quotes 'show' gives a String.
renderType :: (TypeLike t, Show s) => t s -> String
renderType = layoutType renderName

-- | A name as it reads in an error message, without the quotes 'show'
-- gives a String or ByteString.
renderName :: Show s => s -> String
renderName = filter (/= '"') . show

-- | A type's head constructor and its arguments: List a is (List, [a]). A linear one is
-- a type of its own here, so it can have instances of its own: see 'linearName'. One that
-- could be of either kind has none.
splitTyCon :: (IsString s, Eq s, Show s) => Type s -> Maybe (s, [Type s])
splitTyCon = go []
    where
    go args = \case
        TyCon c   -> Just (c, args)
        TyApp f x -> go (x : args) f
        TyKind k c | k == linear -> Just (linearName c, args)
        _         -> Nothing

-- | A class constraint: a class, and the type it constrains.
data Pred s =
    Pred !s !(Type s)
        deriving (Eq, Ord, Show)

data Polytype s =
    Forall [s] [Pred s] (Type s)
        deriving (Eq, Show)

-- | A data type declaration: its name, its type parameters, and its
-- constructors. Every constructor is quantified over exactly the declared
-- parameters (see 'TypeSystem.InferModule.dataDefnToType').
data DataDefn s =
    DataDefn !s ![s] ![DCon s]
        deriving (Eq, Show)

-- | A data constructor and its field types.
data DCon s =
    DCon !s ![Type s]
        deriving (Eq, Show)

typeBool, typeInt, typeBytes, typeUnit, typeWord :: IsString s => Type s
typeBool   = TyCon "Bool"
typeInt    = TyCon "Int"
typeBytes = TyCon "Bytes"

typeLinearBytes :: IsString s => Type s
typeLinearBytes = TyKind linear "Bytes"
typeUnit   = TyCon "()"
typeWord   = TyCon "Word"

instance IsString s => LitTypes (Type s) where
    litIntType    = typeInt
    litWordType   = typeWord
    litBytesType = typeBytes

instance IsString s => LitTypes (MType s) where
    litIntType    = MTyCon "Int"
    litWordType   = MTyCon "Word"
    litBytesType = MTyCon "Bytes"

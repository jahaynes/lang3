{-# LANGUAGE DeriveFunctor #-}

module TypeSystem.Types ( ArrowStyle (..)
                        , DataDefn (..)
                        , DCon (..)
                        , MType (..)
                        , Polytype (..)
                        , Pred (..)
                        , Type (..)
                        , TypeLike (..)
                        , TypeView (..)
                        , arity
                        , layoutType
                        , layoutTypeAt
                        , renderName
                        , renderType
                        , splitTyCon
                        , tyArr
                        , typeBool
                        , typeInt
                        , typeString
                        ) where

import Pretty.Common    (parensIf)
import TypeSystem.Class (LitTypes (..))

import Data.List   (intercalate, intersperse)
import Data.String (IsString)

-- | Type application is curried: @Either a b@ is
-- @TyApp (TyApp (TyCon "Either") a) b@, and 'TyCon' is always nullary.
--
-- Arrows are n-ary: a function's arity is part of its type, so
-- @TyArr [a, b] c@ (takes two arguments at once) and
-- @TyArr [a] (TyArr [b] c)@ (takes one, returning a function that takes
-- one) are different types, and don't unify. A 'TyArr' never has an empty
-- parameter list: build arrows with 'tyArr', which keeps that invariant.
data Type s = TyVar s
            | TyCon s
            | TyArr ![Type s] !(Type s)
            | TyApp !(Type s) !(Type s)
                deriving (Eq, Ord, Functor)

data MType s = MTyCon s
             | MTyArr ![MType s] !(MType s)
             | MTyApp !(MType s) !(MType s)
                deriving (Eq, Ord, Functor)

data TypeView s t = VarView s
                  | ConView s
                  | ArrView [t] t
                  | AppView t t

class TypeLike t where
    viewType :: t s -> TypeView s (t s)
    arrow    :: [t s] -> t s -> t s

instance TypeLike Type where
    viewType = \case
        TyVar v    -> VarView v
        TyCon c    -> ConView c
        TyArr ps r -> ArrView ps r
        TyApp f x  -> AppView f x
    arrow = TyArr

instance TypeLike MType where
    viewType = \case
        MTyCon c    -> ConView c
        MTyArr ps r -> ArrView ps r
        MTyApp f x  -> AppView f x
    arrow = MTyArr

-- | An arrow from the given parameters. With none, it's just the result
-- type: @\\ -> e@ and @e []@ have @e@'s type.
tyArr :: TypeLike t => [t s] -> t s -> t s
tyArr [] r = r
tyArr ps r = arrow ps r

-- | How many arguments a value of this type takes at once: 0 for anything
-- but an arrow.
arity :: TypeLike t => t s -> Int
arity t = case viewType t of
    ArrView ps _ -> length ps
    _            -> 0

instance Show s => Show (Type s) where
    show = showType

instance Show s => Show (MType s) where
    show = showType

showType :: (TypeLike t, Show s) => t s -> String
showType t = case viewType t of
    VarView v    -> show v
    ConView c    -> show c
    ArrView ps r -> "(" ++ showParams (map showType ps) ++ " -> " ++ showType r ++ ")"
    AppView f x  -> "(" ++ showType f ++ " " ++ showType x ++ ")"
    where
    showParams [p] = p
    showParams ps  = "(" ++ intercalate ", " ps ++ ")"

-- | How an arrow's parameters are written: 'Tupled' as in error messages,
-- @(Int, Int) -> Int@; 'Curried' as in source, @Int -> Int -> Int@ (where a
-- curried type is @Int -> (Int -> Int)@).
data ArrowStyle = Tupled | Curried

layoutType :: (TypeLike t, IsString b, Monoid b) => ArrowStyle -> (s -> b) -> t s -> b
layoutType style = layoutTypeAt style 0

-- | At precedence 0 (anywhere), 1 (an arrow's parameter, or the head of an
-- application) or 2 (an application's argument).
layoutTypeAt :: (TypeLike t, IsString b, Monoid b) => ArrowStyle -> Int -> (s -> b) -> t s -> b
layoutTypeAt style p0 name = go p0
    where
    go p t = case viewType t of
        VarView v    -> name v
        ConView c    -> name c
        AppView f x  -> parensIf (p > (1 :: Int)) (go 1 f <> " " <> go 2 x)
        ArrView ps r -> parensIf (p > 0) (arrowParts ps r)

    arrowParts ps r = case (style, ps) of
        (Tupled, [q]) -> go 1 q <> " -> " <> go 0 r
        (Tupled, _)   -> "(" <> commas (map (go 0) ps) <> ") -> " <> go 0 r
        (Curried, _)  -> mconcat (intersperse " -> " (map (go 1) (ps ++ [r])))

    commas = mconcat . intersperse ", "

-- | A type as it reads in an error message: @(Int, Int) -> List a@.
-- Names are shown without the quotes 'show' gives a String.
renderType :: (TypeLike t, Show s) => t s -> String
renderType = layoutType Tupled renderName

-- | A name as it reads in an error message, without the quotes 'show'
-- gives a String or ByteString.
renderName :: Show s => s -> String
renderName = filter (/= '"') . show

-- | A type's head constructor and its arguments: List a is (List, [a]).
splitTyCon :: Type s -> Maybe (s, [Type s])
splitTyCon = go []
    where
    go args = \case
        TyCon c   -> Just (c, args)
        TyApp f x -> go (x : args) f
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

typeBool, typeInt, typeString :: IsString s => Type s
typeBool   = TyCon "Bool"
typeInt    = TyCon "Int"
typeString = TyCon "String"

instance IsString s => LitTypes (Type s) where
    litIntType    = typeInt
    litStringType = typeString

instance IsString s => LitTypes (MType s) where
    litIntType    = MTyCon "Int"
    litStringType = MTyCon "String"

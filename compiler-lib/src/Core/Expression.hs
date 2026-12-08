module Core.Expression ( Expr (..)
                       , Op (..)
                       , Pattern (..)
                       , Term (..)
                       , patternVars
                       ) where

import TypeSystem.Class (LitTypes (..), TypeOf (..))

data Expr t s
    = Term !(Term t s)
    | App !t !(Expr t s) ![Expr t s]
    | Lam !t ![s] !(Expr t s)
    | Let ![(t, s, Expr t s)] !(Expr t s)
    | DataCon !t !s ![Expr t s]
    | Case !t !(Expr t s) ![(Pattern s, Expr t s)]
    | BinOp !t !Op !(Expr t s) !(Expr t s)
        deriving (Eq, Show)

instance TypeOf Expr where
    typeOf = \case
        Term t        -> typeOf t
        App t _ _     -> t
        Lam t _ _     -> t
        Let _ body    -> typeOf body
        DataCon t _ _ -> t
        Case t _ _    -> t
        BinOp t _ _ _ -> t

instance TypeOf Term where
    typeOf = \case
        Var t _     -> t
        LitInt _    -> litIntType
        LitString _ -> litStringType

data Op = Plus | Minus | Times | Div
        | Equals | NotEquals | Lt | LtEq | Gt | GtEq
        | And | Or
    deriving (Eq, Ord, Show)

data Term t s
    = Var !t !s
    | LitInt !Int
    | LitString !s
        deriving (Eq, Show)

data Pattern s
    = PLitInt !Int
    | PVar !s
    | PDataCon !s ![Pattern s]
    | PWild
        deriving (Eq, Show)

patternVars :: Pattern s -> [s]
patternVars = \case
    PVar v        -> [v]
    PDataCon _ ps -> concatMap patternVars ps
    _             -> []

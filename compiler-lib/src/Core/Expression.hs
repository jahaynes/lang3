module Core.Expression ( Expr (..)
                       , LitTypes (..)
                       , Op (..)
                       , Pattern (..)
                       , Term (..)
                       , atomType
                       , patternVars
                       ) where

data Expr t s
    = Term !(Term t s)
    | App !t !(Expr t s) ![Expr t s]
    | Lam !t ![s] !(Expr t s)
    | Let ![(t, s, Expr t s)] !(Expr t s)
    | DataCon !t !s ![Expr t s]
    | Case !t !(Expr t s) ![(Pattern s, Expr t s)]
    | BinOp !t !Op !(Expr t s) !(Expr t s)
        deriving (Eq, Show)

class LitTypes t where
    litIntType, litStringType :: t

instance LitTypes () where
    litIntType    = ()
    litStringType = ()

atomType :: LitTypes t => Term t s -> t
atomType = \case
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

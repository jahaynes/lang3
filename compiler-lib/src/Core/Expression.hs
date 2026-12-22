module Core.Expression ( Expr (..)
                       , Op (..)
                       , Pattern (..)
                       , Term (..)
                       , builtinSymbols
                       , hole
                       , lambdaParams
                       , patternVars
                       , shortCircuitsOn
                       , takesArguments
                       , traversePatternCons
                       , traverseScoped
                       ) where

import TypeSystem.Class (LitTypes (..), TypeOf (..))

import           Codec.Serialise (Serialise)
import           Data.Set    (Set)
import qualified Data.Set as S
import           Data.String (IsString)
import           GHC.Generics (Generic)

data Expr t s
    = Term !(Term t s)
    | App !t !(Expr t s) ![Expr t s]
    | Lam !t ![s] !(Expr t s)
    | Let ![(t, s, Expr t s)] !(Expr t s)
    | DataCon !t !s ![Expr t s]
    | Case !t !(Expr t s) ![(Pattern s, Expr t s)]
    | BinOp !t !Op !(Expr t s) !(Expr t s)
        deriving (Eq, Show, Generic)

instance (Serialise t, Serialise s) => Serialise (Expr t s)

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
        LitWord _   -> litWordType
        LitString _ -> litBytesType

data Op = Plus | Minus | Times | Div
        | Equals | NotEquals | Lt | LtEq | Gt | GtEq
        | And | Or
    deriving (Bounded, Enum, Eq, Ord, Show, Generic)

instance Serialise Op

-- | The symbols that aren't functions: logic, as it might not evaluate its
-- second operand, and arithmetic, as it's on both Ints and Words.
builtinSymbols :: IsString s => [(s, Op)]
builtinSymbols = [("&&", And), ("||", Or), ("+", Plus), ("-", Minus), ("*", Times), ("/", Div)]

data Term t s
    = Var !t !s
    | LitInt !Int
    | LitWord !Word
    | LitString !s
        deriving (Eq, Show, Generic)

instance (Serialise t, Serialise s) => Serialise (Term t s)

-- | A variable no definition can bind: the type checker stops at one, to say
-- what's needed there.
hole :: IsString s => s
hole = "_"

data Pattern s
    = PLitInt !Int
    | PLitWord !Word
    | PVar !s
    | PDataCon !s ![Pattern s]
    | PWild
        deriving (Eq, Show, Generic)

instance Serialise s => Serialise (Pattern s)

patternVars :: Pattern s -> [s]
patternVars = \case
    PVar v        -> [v]
    PDataCon _ ps -> concatMap patternVars ps
    _             -> []

traversePatternCons :: Applicative f => (s -> f s) -> Pattern s -> f (Pattern s)
traversePatternCons onCon = go
    where
    go = \case
        PDataCon c ps -> PDataCon <$> onCon c <*> traverse go ps
        PVar v        -> pure (PVar v)
        PLitInt n     -> pure (PLitInt n)
        PLitWord n    -> pure (PLitWord n)
        PWild         -> pure PWild

traverseScoped :: (Applicative f, Ord s)
               => (Set s -> Term t s -> f (Term t s))
               -> (t -> s -> f s)
               -> Set s
               -> Expr t s
               -> f (Expr t s)
traverseScoped onTerm onCon = go
    where
    go bound = \case

        Term tm -> Term <$> onTerm bound tm

        App t f xs -> App t <$> go bound f <*> traverse (go bound) xs

        Lam t vs body -> Lam t vs <$> go (bound <> S.fromList vs) body

        Let bs body ->
            let bound' = bound <> S.fromList [ n | (_, n, _) <- bs ]
            in Let <$> traverse (\(t, n, e) -> (,,) t n <$> go bound' e) bs
                   <*> go bound' body

        DataCon t c xs -> DataCon t <$> onCon t c <*> traverse (go bound) xs

        Case t scrut alts -> Case t <$> go bound scrut <*> traverse (alt t bound) alts

        BinOp t op a b -> BinOp t op <$> go bound a <*> go bound b

    alt t bound (p, e) =
        (,) <$> traversePatternCons (onCon t) p <*> go (bound <> S.fromList (patternVars p)) e

lambdaParams :: Expr t s -> ([s], Expr t s)
lambdaParams = \case
    Lam _ vs body -> (vs, body)
    e             -> ([], e)

takesArguments :: Expr t s -> Bool
takesArguments = not . null . fst . lambdaParams

shortCircuitsOn :: Op -> Maybe Bool
shortCircuitsOn = \case
    And -> Just False
    Or  -> Just True
    _   -> Nothing

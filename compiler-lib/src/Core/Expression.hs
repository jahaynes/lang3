module Core.Expression ( Expr (..)
                       , Op (..)
                       , Pattern (..)
                       , Term (..)
                       , builtinSymbols
                       , hole
                       , lambdaParams
                       , patternVars
                       , viewedParams
                       , withoutViews
                       , shortCircuitsOn
                       , takesArguments
                       , traversePatternCons
                       , traverseScoped
                       ) where

import TypeSystem.Class (LitTypes (..), TypeOf (..))

import           Data.Set    (Set)
import qualified Data.Set as S
import           Data.String (IsString)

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
        LitWord _   -> litWordType
        LitString _ -> litBytesType

data Op = Plus | Minus | Times | Div
        | Equals | NotEquals | Lt | LtEq | Gt | GtEq
        | And | Or
    deriving (Bounded, Enum, Eq, Ord, Show)

-- | The symbols that aren't functions: logic, as it might not evaluate its
-- second operand, and arithmetic, as it's on both Ints and Words.
builtinSymbols :: IsString s => [(s, Op)]
builtinSymbols = [("&&", And), ("||", Or), ("+", Plus), ("-", Minus), ("*", Times), ("/", Div)]

data Term t s
    = Var !t !s
    | LitInt !Int
    | LitWord !Word
    | LitString !s
        deriving (Eq, Show)

-- | A variable no definition can bind: the type checker stops at one, to say
-- what's needed there.
hole :: IsString s => s
hole = "_"

data Pattern s
    = PLitInt !Int
    | PLitWord !Word
    | PVar !s
    | PDataCon !s ![Pattern s]
    | PView !s ![Pattern s]
      -- ^ like PDataCon, of either kind of data type. After checking there are none
    | POpen !s ![Pattern s]
      -- ^ like PDataCon, of something linear. Once all of the pattern has matched,
      -- the object is freed
    | PViewed
      -- ^ says of a variable that it's only viewed: of a parameter, as \(view x) does, see
      -- 'viewedParams', or of a function that can have views in it, as let view f does. After
      -- checking there are none
    | PWild
        deriving (Eq, Show)

patternVars :: Pattern s -> [s]
patternVars = \case
    PVar v        -> [v]
    PDataCon _ ps -> concatMap patternVars ps
    POpen _ ps    -> concatMap patternVars ps
    PView _ ps    -> concatMap patternVars ps
    _             -> []

-- | A match that only views is like any other once it's been checked.
withoutViews :: Expr t s -> Expr t s
withoutViews = go
    where
    f = \case
        PView c ps    -> PDataCon c (map f ps)
        PDataCon c ps -> PDataCon c (map f ps)
        POpen c ps    -> POpen c (map f ps)
        p             -> p

    go = \case
        Term t         -> Term t
        App t g xs     -> App t (go g) (map go xs)
        Lam t vs b     -> Lam t vs (go b)
        Let bs b       -> Let [ (t, n, go e) | (t, n, e) <- bs ] (go b)
        DataCon t c xs -> DataCon t c (map go xs)
        Case _ _ [(PViewed, e)] -> go e
        Case t s alts  -> Case t (go s) [ (f p, go e) | (p, e) <- alts ]
        BinOp t op a b -> BinOp t op (go a) (go b)

-- | Which parameters of a lambda, given its body, are written with a view.
viewedParams :: Eq s => [s] -> Expr t s -> [Bool]
viewedParams vs = \body -> map (`elem` marked body) vs
    where
    marked = \case
        Case _ (Term (Var _ v)) [(PViewed, e)] -> v : marked e
        Case _ (Term (Var _ _)) [(PDataCon _ [], e)] -> marked e
        _                                      -> []

traversePatternCons :: Applicative f => (s -> f s) -> Pattern s -> f (Pattern s)
traversePatternCons onCon = go
    where
    go = \case
        PDataCon c ps -> PDataCon <$> onCon c <*> traverse go ps
        POpen c ps    -> POpen <$> onCon c <*> traverse go ps
        PView c ps    -> PView <$> onCon c <*> traverse go ps
        PVar v        -> pure (PVar v)
        PLitInt n     -> pure (PLitInt n)
        PLitWord n    -> pure (PLitWord n)
        PViewed       -> pure PViewed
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

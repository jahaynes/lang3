module Optimisation.WithoutClosures ( withoutClosures ) where

import Core.Expression  (Expr (..), Term (..), patternVars)
import Core.FreeVars    (freeVars)
import Core.Module      (Fun (..), Module (..))
import TypeSystem.Types (MType (..))

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import           Data.Set        (Set)
import qualified Data.Set as S

type E = Expr (MType ByteString) ByteString

-- | A local function that's only ever called is given what it uses from around
-- it, so that it needn't have a closure to keep that in:
--
--     let go xs = ... f x ... go xt     ~>   let go f xs = ... f x ... go f xt
--     in go ys                               in go f ys
--
-- Inlining a recursive function makes these. Closures go in whichever allocator
-- is in use, where nothing says that there's one.
--
-- Inlining leaves each variable of a function with a name of its own, so what's
-- in scope where it's bound can't be hidden where it's called.
withoutClosures :: Module E ByteString -> Module E ByteString
withoutClosures md = md { getFunDefns = [ Fun f (go S.empty e) | Fun f e <- getFunDefns md ] }

-- | Given the local variables in scope that a closure would have to keep.
go :: Set ByteString -> E -> E
go scope = \case
    Let [(MTyArr ts r, f, Lam t ps b)] body
        | not (S.null given), S.size given + length ps <= mostParameters
        , onlyCalled f (length ps) b, onlyCalled f (length ps) body ->
            let vs      = [ (ty, v) | v <- S.toList given, Just ty <- [M.lookup v (types b)] ]
                ft      = MTyArr (map fst vs <> ts) r
                calling = givenTo f ft [ Term (Var ty v) | (ty, v) <- vs ]
            in Let [(ft, f, Lam (widened vs t) (map snd vs <> ps) (go (scope <> S.fromList ps) (calling b)))]
                   (go scope (calling body))
        where
        given = (freeVars b S.\\ S.fromList (f : ps)) `S.intersection` scope

    -- One with nothing to keep has no closure either.
    Let [(t, f, l@(Lam _ ps b))] body | S.null ((freeVars b S.\\ S.fromList (f : ps)) `S.intersection` scope) ->
        Let [(t, f, go scope l)] (go scope body)

    Let bs body    -> let scope' = scope <> S.fromList [ v | (_, v, _) <- bs ]
                      in Let [ (t, v, go scope' e) | (t, v, e) <- bs ] (go scope' body)
    Lam t ps b     -> Lam t ps (go (scope <> S.fromList ps) b)
    Case t s alts  -> Case t (go scope s) [ (p, go (scope <> S.fromList (patternVars p)) e) | (p, e) <- alts ]
    Term t         -> Term t
    App t f xs     -> App t (go scope f) (map (go scope) xs)
    DataCon t c xs -> DataCon t c (map (go scope) xs)
    BinOp t op a b -> BinOp t op (go scope a) (go scope b)
    where
    widened vs = \case
        MTyArr ts r -> MTyArr (map fst vs <> ts) r
        t           -> t

-- | More than this could take longer to pass than a closure does to make.
mostParameters :: Int
mostParameters = 8

onlyCalled :: ByteString -> Int -> E -> Bool
onlyCalled f n = ok
    where
    ok = \case
        App _ (Term (Var _ g)) xs | g == f -> length xs == n && all ok xs
        Term (Var _ g)                     -> g /= f
        e                                  -> all ok (children e)

givenTo :: ByteString -> MType ByteString -> [E] -> E -> E
givenTo f ft vs = add
    where
    add = \case
        App t (Term (Var _ g)) xs | g == f -> App t (Term (Var ft f)) (vs <> map add xs)
        Term t         -> Term t
        App t g xs     -> App t (add g) (map add xs)
        Lam t ps b     -> Lam t ps (add b)
        Let bs b       -> Let [ (t, v, add e) | (t, v, e) <- bs ] (add b)
        DataCon t c xs -> DataCon t c (map add xs)
        Case t s alts  -> Case t (add s) (map (fmap add) alts)
        BinOp t op a b -> BinOp t op (add a) (add b)

-- | Each variable's type, from where it's used.
types :: E -> M.Map ByteString (MType ByteString)
types = \case
    Term (Var t v) -> M.singleton v t
    e              -> foldMap types (children e)

children :: E -> [E]
children = \case
    Term _         -> []
    App _ f xs     -> f : xs
    Lam _ _ b      -> [b]
    Let bs b       -> [ e | (_, _, e) <- bs ] <> [b]
    DataCon _ _ xs -> xs
    Case _ s alts  -> s : map snd alts
    BinOp _ _ a b  -> [a, b]

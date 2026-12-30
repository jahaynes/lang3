module Optimisation.IdleArenas ( withoutIdleArenas ) where

import Core.Expression (Pattern (..), Term (..))
import Transform.Anf   (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M

-- | Take out the arenas that nothing is allocated in, which inlining uncovers.
-- A stream's map makes one for each element:
--
--     let mapped = arenaNew ()
--     let old = arenaEnter mapped
--     let y = x * 3                    ~>   let y = x * 3
--     let _ = arenaLeave old                let r = step acc y
--     let r = step acc y                    r
--     let _ = arenaFree mapped
--     r
--
-- First, entering an arena goes if nothing can be allocated before it's left.
-- Then an arena goes if it's only made and freed.
withoutIdleArenas :: NModule t ByteString -> NModule t ByteString
withoutIdleArenas (NModule fs) = NModule [ NFun f t fvs vs (expr e) | NFun f t fvs vs e <- fs ]

type E t = NExpr t ByteString

expr :: E t -> E t
expr = \case
    NLet t v e b    -> outer (NLet t v (expr e) (expr b))
    NLetRec bs b    -> NLetRec [ (t, v, expr e) | (t, v, e) <- bs ] (expr b)
    CExpr c         -> CExpr (alternatives expr c)
    e@AExpr {}      -> e
    e@NTerminate {} -> e
    where
    outer = \case
        NLet _ old e b | Just _   <- calls "arenaEnter" e, Just b' <- unentered old b -> b'
        NLet _ tmp e b | Just _   <- calls "arenaNew" e, uses tmp (freeless tmp b) == (0 :: Int) -> freeless tmp b
        e -> e

-- | What follows entering an arena, without leaving it, if all that's done
-- before that allocates nothing.
unentered :: ByteString -> E t -> Maybe (E t)
unentered old = \case
    NLet t v e b | isOn "arenaLeave" old e -> Just b
                 | quiet e                 -> NLet t v e <$> unentered old b
    CExpr (CCase t s alts)                 -> CExpr . CCase t s <$> traverse (traverse (unentered old)) alts
    _                                      -> Nothing

freeless :: ByteString -> E t -> E t
freeless tmp = go
    where
    go = \case
        NLet t v e b | isOn "arenaFree" tmp e -> go b
                     | otherwise              -> NLet t v (go e) (go b)
        NLetRec bs b    -> NLetRec [ (t, v, go e) | (t, v, e) <- bs ] (go b)
        CExpr c         -> CExpr (alternatives go c)
        e@AExpr {}      -> e
        e@NTerminate {} -> e

-- | Whether it certainly allocates nothing, and frees nothing. A call might.
quiet :: E t -> Bool
quiet = \case
    AExpr _                -> True
    CExpr (CBinOp {})      -> True
    CExpr (CCase _ _ alts) -> and [ not (opens p) && quiet e | (p, e) <- alts ]
    NLet _ _ e b           -> quiet e && quiet b
    _                      -> False
    where
    opens = \case
        POpen _ _     -> True
        PDataCon _ ps -> any opens ps
        _             -> False

alternatives :: (E t -> E t) -> CExpr t ByteString -> CExpr t ByteString
alternatives f = \case
    CCase t s alts -> CCase t s (map (fmap f) alts)
    c              -> c

calls :: ByteString -> E t -> Maybe [Atom t ByteString]
calls f = \case
    CExpr (CApp _ (ATerm (Var _ g)) xs) | g == "Core.Allocator." <> f -> Just xs
    _                                                               -> Nothing

isOn :: ByteString -> ByteString -> E t -> Bool
isOn f v e = case calls f e of
    Just [ATerm (Var _ x)] -> x == v
    _                      -> False

uses :: ByteString -> E t -> Int
uses v = go
    where
    go = \case
        AExpr a      -> atom a
        NTerminate a -> atom a
        NLet _ _ e b -> go e + go b
        NLetRec bs b -> sum [ go e | (_, _, e) <- bs ] + go b
        CExpr c      -> case c of
            CApp _ f xs     -> sum (map atom (f : xs))
            CMkClo _ env _  -> length (filter (== v) (M.keys env <> M.elems env))
            CDataCon _ _ xs -> sum (fmap atom xs)
            CCase _ s alts  -> atom s + sum [ go e | (_, e) <- alts ]
            CBinOp _ _ a b  -> atom a + atom b

    atom = \case
        ATerm (Var _ x) | x == v -> 1
        _                        -> 0

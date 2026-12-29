{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- | Random functions, with linear values, functions that view them, classes and
-- arenas all at once. What's linear is mostly used just once, as otherwise little
-- would be accepted, but what could still view it is used whenever.
module Main (main) where
import Oracle
import Quick
import Optimisation
import Pipeline
import Control.Exception
import Control.Monad
import Control.Monad.Trans.Class
import Control.Monad.Trans.Maybe
import Control.Monad.Trans.State.Strict
import Data.Bits
import Data.IORef
import Data.List
import Data.Maybe
import Data.Word
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map as M
import System.Environment
import System.IO
import System.Timeout

data T = C String [T] | F [(Bool, T)] T | V String | A String T deriving (Eq, Ord, Show)

int, unit, tree, fuel, viewer :: T
viewer = F [(False, int)] int
int = C "Int" []; unit = C "()" []; tree = C "T" []; fuel = C "N" []
list, bx, qu :: T -> T
list t = C "List" [t]; bx t = C "Bx" [t]; qu t = C "Q" [t]

type G = MaybeT (State Word64)
rnd :: Int -> G Int
rnd n = lift (state (\s0 -> let s1 = s0 `xor` (s0 `shiftL` 13); s2 = s1 `xor` (s1 `shiftR` 7); s3 = s2 `xor` (s2 `shiftL` 17) in (fromIntegral ((s3 * 2685821657736338717) `shiftR` 33) `mod` n, s3)))
pick :: [a] -> G a
pick [] = mzero
pick xs = (xs !!) <$> rnd (length xs)
chance :: Int -> G Bool
chance p = (< p) <$> rnd 100
weighted :: [(Int, G a)] -> G a
weighted ws | sum (map fst ws) <= 0 = mzero
            | otherwise = do
    k <- rnd (sum (map fst ws))
    let go i ((w, g) : rest) j | j < w = (i, g) | otherwise = go (i + 1) rest (j - w)
        go i [] _ = (i, mzero)
        (ix, g0) = go (0 :: Int) ws k
    g0 `mplus` weighted (take ix ws <> drop (ix + 1) ws)

sh :: [String] -> T -> String
sh once = go False False where
    go seen p = \case
        V v | v `elem` once, not seen -> par p ("once " <> v)
            | otherwise -> v
        C c [] -> c
        C c ts -> par p (unwords (c : map (go seen True) ts))
        A f t -> par p (f <> " " <> go seen True t)
        F ps r -> par True (args seen ps <> " -> " <> go seen False r)
    par True s = "(" <> s <> ")"
    par False s = s
    args _ [] = "()"
    args s [p] = arg s p
    args s ps = "(" <> intercalate ", " (map (arg s) ps) <> ")"
    arg _ (True, t) = "view " <> go True True t
    arg s (False, t) = go s False t

data Glob = Glob { gname :: String, gvars :: [String], gonce :: [String], gctx :: [(String, String)], gps :: [(Bool, T)], gret :: T }
data Env = Env { vars :: [(String, T)], seen :: [(String, T)], arenas :: [String], tvs :: [String], once :: [String], ctxs :: [(String, String)], globs :: [Glob] }
type Own = [(String, T)]

lin :: Env -> T -> Bool
lin env = \case
    C c ts -> c `elem` ["T", "Q"] || any (lin env) ts
    V v -> v `elem` once env
    A _ t -> lin env t
    F _ _ -> False

con :: [(String, String, [String], [T])]
con = [ ("Nil", "List", ["a"], []), ("Cons", "List", ["a"], [V "a", list (V "a")]), ("Bx", "Bx", ["a"], [V "a"])
      , ("E", "T", [], []), ("N", "T", [], [tree, int, tree]), ("Q", "Q", ["a"], [tree, V "a"]), ("Ops", "Ops", ["a"], [F [(False, V "a")] unit, F [(True, V "a")] int]), ("See", "See", ["a", "b"], [F [(True, V "a")] (V "b")]) ]

consOf :: T -> [(String, [T])]
consOf t = [ (c, map (sub (M.mapKeys (drop 1) m)) fs) | (c, tc, vs, fs) <- con, Just m <- [match1 M.empty (C tc [ V ('?' : v) | v <- vs ]) t] ]

base :: [Glob]
base =
    [ g "sum" [] [] [(True, tree)] int, g "free" [] [] [(False, tree)] unit, g "total" [] [] [(False, tree)] int, g "leave" ["a"] ["a"] [(False, a)] unit
    , g "eat" ["a"] ["a"] [(False, list a)] unit, g "eatq" ["a"] ["a"] [(False, qu a)] unit, g "eatb" ["a"] ["a"] [(False, bx a)] unit
    , g "unBx" ["a"] [] [(True, bx a)] a, g "unQ" ["a"] [] [(True, qu a)] a, g "openQ" ["a"] ["a"] [(False, qu a)] a
    , g "after" ["a"] ["a"] [(False, unit), (False, a)] a, g "after" ["a"] ["a"] [(False, unit), (False, a)] a
    , g "app" ["a", "b"] ["a"] [(False, F [(False, a)] b), (False, a)] b, g "seeing" ["a", "b"] [] [(False, F [(True, a)] b), (True, a)] b
    , g "L.foldl" ["a", "b"] ["b"] [(False, F [(False, b), (False, a)] b), (False, b), (True, list a)] b
    , g "look" ["a", "b"] ["b"] [(False, F [(False, b), (True, a)] b), (False, b), (True, list a)] b
    , g "L.consume" ["a", "b"] ["a", "b"] [(False, F [(False, b), (False, a)] b), (False, b), (False, list a)] b
    , see, see, see, g "ask" ["a"] ["a"] [(False, C "Ops" [a]), (True, a)] int
    , g "first" ["a"] [] [(True, list a), (False, a)] a, g "later" ["a"] [] [(True, list a), (False, F [(True, a)] int)] (F [(False, int)] int)
    , k "drop" [(False, a)] unit, k "run" [(True, a)] int, k "dup" [(True, a)] a, k "mk" [(False, F [(False, int)] int)] a, k "same" [(False, a)] (F [(False, int)] int)
    , Glob "gone" ["a", "f"] ["a"] [("H", "f")] [(False, A "f" a)] unit
    , Glob "peek" ["a", "f"] [] [("H", "f")] [(True, A "f" a), (False, F [(True, a)] int)] int
    , Glob "one" ["a", "f"] ["a"] [("H", "f")] [(False, a)] (A "f" a) ]
    where
    a = V "a"; b = V "b"
    see = g "see" ["a", "b"] ["a"] [(False, C "See" [a, b]), (True, a)] b
    g n vs os = Glob n vs os []
    k n ps r = Glob n ["a"] [] [("K", "a")] ps r

sub :: M.Map String T -> T -> T
sub m = \case
    V v -> M.findWithDefault (V v) v m
    C c ts -> C c (map (sub m) ts)
    A f t -> case M.lookup f m of
        Just (C c []) | c /= "" -> C c [sub m t]
        Just (V f') -> A f' (sub m t)
        _ -> A f (sub m t)
    F ps r -> F [ (v, sub m p) | (v, p) <- ps ] (sub m r)

match1 :: M.Map String T -> T -> T -> Maybe (M.Map String T)
match1 m p t = case (p, t) of
    (V v, _) | Just t' <- M.lookup v m -> if t' == t then Just m else Nothing
             | "?" `isPrefixOf` v -> Just (M.insert v t m)
    (A f x, C c [y]) | "?" `isPrefixOf` f, c `elem` hs -> bind f (C c []) >>= \m' -> match1 m' x y
    (A f x, A g y) | "?" `isPrefixOf` f -> bind f (V g) >>= \m' -> match1 m' x y
                   | f == g -> match1 m x y
    (C c xs, C d ys) | c == d, length xs == length ys -> foldM (\m' (x, y) -> match1 m' x y) m (zip xs ys)
    (F ps r, F qs s) | map fst ps == map fst qs -> foldM (\m' (x, y) -> match1 m' x y) m (zip (map snd ps <> [r]) (map snd qs <> [s]))
    _ | p == t -> Just m
      | otherwise -> Nothing
    where bind f c = case M.lookup f m of { Nothing -> Just (M.insert f c m); Just c' | c == c' -> Just m; _ -> Nothing }

hs :: [String]
hs = ["List", "Bx", "Q"]

fresh :: [String] -> T -> T
fresh vs = \case
    V v | v `elem` vs -> V ('?' : v)
    A f t -> A (if f `elem` vs then '?' : f else f) (fresh vs t)
    C c ts -> C c (map (fresh vs) ts)
    F ps r -> F [ (v, fresh vs p) | (v, p) <- ps ] (fresh vs r)
    t -> t

ty :: Env -> Int -> G T
ty env d = weighted $
    [ (4, pure int), (7, pure tree), (4, pure (F [(False, int)] int)), (1, pure (C "W" [])) ] <> [ (9, V <$> pick vs) | vs@(_ : _) <- [tvs env] ]
    <> [ (6, A <$> pick fs <*> ty env (d - 1)) | d > 0, fs@(_ : _) <- [[ f | ("H", f) <- ctxs env ]] ]
    <> if d <= 0 then [] else
    [ (5, list <$> ty env (d - 1)), (4, bx <$> ty env (d - 1)), (4, qu <$> ty env (d - 1)), (2, (\t -> C "Ops" [t]) <$> ty env (d - 1))
    , (3, (\t u -> C "See" [t, u]) <$> weighted [(2, pure tree), (1, ty env (d - 1))] <*> weighted [(2, pure int), (2, pure viewer), (1, ty env (d - 1))])
    , (3, (\t r v -> F [(v, t)] r) <$> ty env (d - 1) <*> weighted [(3, pure int), (1, ty env (d - 1)), (1, pure (F [(False, int)] int))] <*> chance 60) ]

markable :: T -> Bool
markable = \case { C "Int" _ -> False; C "()" _ -> False; F _ _ -> False; _ -> True }

nm :: String -> G String
nm p = (\n -> p <> show n) <$> rnd 100000

at :: Env -> G String
at env = case arenas env of { [] -> pure ""; as -> chance 40 >>= \c -> if c then (" @" <>) <$> pick as else pure "" }

-- What an argument is, and what's left of what's owned.
arg :: Env -> Own -> Int -> (Bool, T) -> G (String, Own)
arg env own d (v, t)
    | v, lin env t = (\x -> (x, own)) . fst <$> pick [ x | x@(_, t') <- own <> own <> seen env, t' == t ]
    | otherwise = expr env own d t

args :: Env -> Own -> Int -> [(Bool, T)] -> G ([String], Own)
args env own d = foldM (\(es, o) p -> (\(e, o') -> (es <> [e], o')) <$> arg env o d p) ([], own)

expr :: Env -> Own -> Int -> T -> G (String, Own)
expr env own d t = weighted $
    [ (14, (\(v, _) -> (v, own)) <$> pick vs) | not (null vs) ]
    <> [ (20, pick os >>= \(v, _) -> chance 3 >>= \c -> pure (v, if c then own else filter ((/= v) . fst) own)) | not (null os) ]
    <> [ (8, callVar) | d > 0 ] <> [ (12, callGlob) | d > 0 ]
    <> case t of
        C "Int" [] -> [ (2, (\n -> (show n, own)) <$> rnd 9) ] <> [ (3, do { (a, o) <- expr env own (d - 1) int; (b, o') <- expr env o (d - 1) int; pure ("(" <> a <> " + " <> b <> ")", o') }) | d > 0 ]
        C "()" [] -> [ (1, pure ("()", own)) ]
        C "N" [] -> [ (1, pure ("Z", own)) ]
        C "W" [] -> [ (3, do { (e, o) <- expr env own (d - 1) (F [(False, int)] int); pure ("(W " <> e <> ")", o) }) ]
        -- By name, whether or not it looks where it has to.
        F ps r -> [ (14, lambda ps r) ] <> [ (8, (\n -> (n, own)) <$> pick ns) | ns@(_ : _) <- [[ gname g | g <- globs env, null (gvars g), map snd (gps g) == map snd ps, gret g == r ]] ] <> [ (12, (\w -> ("(\\k. " <> w <> " + k)", own)) <$> pick ws) | t == viewer, ws@(_ : _) <- [concatMap watch (own <> seen env)] ]
        C _ _ -> [ (if null fs then 2 else 8, build c fs) | (c, fs) <- consOf t, null fs || d > 0 ]
        _ -> []
    where
    vs = [ x | x@(_, t') <- vars env, t' == t ]
    os = [ x | x@(_, t') <- own, t' == t ]
    watch (x, t') = case t' of
        C "T" [] -> ["sum " <> x]
        C "Q" [u] | u == viewer -> ["(unQ " <> x <> ") 1"]
        C "List" [C "T" []] -> ["peek " <> x <> " (\\z. sum z)"]
        V v | ("K", v) `elem` ctxs env -> ["run " <> x]
        _ -> []
    build c [] = pure (c, own)
    build c fs = do { a <- at env; (es, o) <- args env own (d - 1) (map ((,) False) fs); pure ("(" <> unwords ((c <> a) : es) <> ")", o) }
    lambda ps r = do
        xs <- mapM (const (nm "x")) ps
        -- Sometimes it uses up what it's only to look at, which has to be refused.
        eats <- chance 12
        let bound = zip xs (if eats then map ((,) False . snd) ps else ps)
            env' = env { vars = [ (x, p) | (x, (_, p)) <- bound, not (lin env p) ] <> vars env
                       , seen = [ (x, p) | (x, (True, p)) <- bound, lin env p ] <> own <> seen env }
        (e, left) <- expr env' [ (x, p) | (x, (False, p)) <- bound, lin env p ] (d - 1) r
        pure ("(\\" <> unwords (if null xs then ["_"] else xs) <> ". " <> foldr (\(x, _) b -> "after (leave " <> x <> ") (" <> b <> ")") e left <> ")", own)
    callVar = do
        (f, F ps _) <- pick [ x | x@(_, F _ r) <- vars env, r == t ]
        a <- at env
        (es, o) <- args env own (d - 1) ps
        pure ("(" <> unwords ((f <> a) : if null es then ["()"] else es) <> ")", o)
    callGlob = do
        (g, m0) <- pick [ (g, m) | g <- globs env, Just m <- [match1 M.empty (fresh (gvars g) (gret g)) t] ]
        m <- choose env g m0
        a <- at env
        (es, o) <- args env own (d - 1) [ (v, sub (M.mapKeys (drop 1) m) p) | (v, p) <- gps g ]
        pure ("(" <> unwords ((gname g <> a) : if null es then ["()"] else es) <> ")", o)

-- What the rest of its type variables are. It's likelier to be what there is.
choose :: Env -> Glob -> M.Map String T -> G (M.Map String T)
choose env g m0 = do
    m <- foldM (\m v -> if M.member ('?' : v) m then pure m else case lookup v (map swap (gctx g)) of
              Just "H" -> (\c -> M.insert ('?' : v) c m) <$> pick (map (\c -> C c []) hs <> [ V f | ("H", f) <- ctxs env ])
              Just _ -> (\t -> M.insert ('?' : v) t m) <$> pick ([tree, tree, C "W" [], int] <> [ V x | ("K", x) <- ctxs env ])
              _ -> (\t -> M.insert ('?' : v) t m) <$> weighted [(2, ty env 1), (if v `notElem` gonce g && v `elem` concatMap free' (gret g : [ p | (False, p) <- gps g ]) then 0 else 3, pick [tree, tree, qu int, list tree])]) m0 (gvars g)
    guard (and [ ok c (m M.! ('?' : v)) | (c, v) <- gctx g ])
    let bare = [ v | v <- gvars g, v `notElem` gonce g, v `notElem` map snd (gctx g), v `elem` concatMap free' (gret g : [ p | (False, p) <- gps g ]), lin env (m M.! ('?' : v)) ]
    unlikely <- chance 8
    guard (null bare || unlikely)
    pure m
    where
    swap (x, y) = (y, x)
    -- What these are of is only looked at.
    free' = \case { V v -> [v]; C "See" [_, t] -> free' t; C "Ops" _ -> []; C _ ts -> concatMap free' ts; A f t -> f : free' t; F ps u -> concatMap free' (u : [ p | (False, p) <- ps ]) }
    ok "H" = \case { V f -> ("H", f) `elem` ctxs env; C c [] -> c `elem` hs; _ -> False }
    ok _ = \case { V x -> ("K", x) `elem` ctxs env; C "T" [] -> True; C "W" [] -> True; C "Int" [] -> True; _ -> False }

type Block = [String]
ind :: Block -> Block
ind = map ("    " <>)

-- Uses up all that's owned by its end.
block :: Env -> Own -> Int -> T -> G Block
block env own d t = weighted $
    [ (3, end) ]
    <> if d <= 0 then [] else
    [ (7, do { v <- nm "v"; t' <- weighted [(3, ty env 2), (1, pick [viewer, bx viewer, list viewer, C "See" [tree, int], C "See" [tree, viewer]])]; (e, o) <- expr env own 3 t'; bind v t' ("let " <> v <> " = " <> e) o })
    , (3, do { a <- nm "t"; rest <- block env { arenas = a : arenas env } own (d - 1) t; pure (("@" <> a) : rest) })
    , (2, do { v <- nm "v"; t' <- ty env 1; b <- block env { seen = own <> seen env } [] (d - 1) t'; rest <- bind v t' "" own; pure (("let " <> v <> " =") : ind (ind b) <> drop 1 rest) })
    , (if null own then 0 else 6, do { (x, _) <- pick own; (e, o) <- eater x; rest <- block env o (d - 1) t; pure (e : rest) })
    -- Something that's ordinary here, but mightn't be to whoever calls this.
    , (if null (tvs env) then 1 else 5, do
        (x, t') <- pick (vars env)
        guard (t' /= int && t' /= unit && t' /= fuel)
        e <- eats x t'
        rest <- block env own (d - 1) t
        pure (e : rest))
    , (5, do
        (x, t') <- pick ([ x | x@(_, C c _) <- vars env, c `notElem` ["Int", "()", "W", "N"] ] <> own <> seen env)
        guard (not (null (consOf t')))
        alts <- forM (consOf t') $ \(c, fs) -> do
            ys <- mapM (const (nm "y")) fs
            b <- block (add (zip ys fs) True) own (d - 1) t
            pure ((unwords (c : ys) <> " ->") : ind b)
        pure (("view " <> x <> " of") : ind (concat alts)))
    , (if null own then 0 else 7, do
        (x, t') <- pick own
        guard (not (null (consOf t')))
        alts <- forM (consOf t') $ \(c, fs) -> do
            ys <- mapM (const (nm "y")) fs
            b <- block (add (zip ys fs) False) ([ y | y@(_, p) <- zip ys fs, lin env p ] <> filter ((/= x) . fst) own) (d - 1) t
            pure ((unwords (c : ys) <> " ->") : ind b)
        pure (("open " <> x <> " of") : ind (concat alts))) ]
    where
    add ys viewing = env { vars = [ y | y@(_, p) <- ys, not (lin env p) ] <> vars env, seen = [ y | viewing, y@(_, p) <- ys, lin env p ] <> seen env }
    bind v t' l o = (l :) <$> if lin env t' then block env ((v, t') : o) (d - 1) t else block env { vars = (v, t') : (v, t') : vars env } o (d - 1) t
    end = do
        (e, left) <- expr env own 3 t
        case left of
            [] -> pure [e]
            _ | lin env t -> do { r <- nm "r"; es <- mapM (fmap fst . eater . fst) left; pure (("let " <> r <> " = " <> e) : es <> [r]) }
              | otherwise -> do { r <- nm "r"; es <- mapM (fmap fst . eater . fst) left; now <- chance 50; (e', _) <- if now then pure (r, []) else expr env { vars = (r, t) : (r, t) : vars env } [] 2 t; pure (("let " <> r <> " = " <> e) : es <> [e']) }
    eater x = do
        t' <- maybe mzero pure (lookup x own)
        e <- eats x t'
        pure (e, filter ((/= x) . fst) own)
    eats x t' = pick ([ "leave " <> x ] <> case t' of
        C "T" [] -> ["free " <> x, "drop " <> x]
        C "Q" _ -> ["eatq " <> x, "gone " <> x]
        C "List" _ -> ["eat " <> x, "gone " <> x]
        C "Bx" _ -> ["eatb " <> x, "gone " <> x]
        V v | ("K", v) `elem` ctxs env -> ["drop " <> x, "drop " <> x]
        A f _ | ("H", f) `elem` ctxs env -> ["gone " <> x, "gone " <> x]
        _ -> [])

preamble :: String
preamble = unlines
    [ "import Collections.List (List(..)) qualified as L", "import Core.Allocator (leave)", ""
    , "linear T = E | N T Int T", "linear Q a = Q T a", "Bx a = Bx a", "W = W (Int -> Int)", "N = Z | S N", "Ops a = Ops (a -> ()) (view a -> Int)", "See a b = See (view a -> b)", ""
    , "see : (See (once a) b, view a) -> b", "see s x = view s of", "    See g -> g x", "", "ask : (Ops (once a), view a) -> Int", "ask o x = view o of", "    Ops _ g -> g x", ""
    , "sum : view T -> Int", "sum t = view t of", "    E -> 0", "    N l n r -> sum l + n + sum r", ""
    , "free : T -> ()", "free t = open t of", "    E -> ()", "    N l n r ->", "        free l", "        free r", ""
    , "total : T -> Int", "total t =", "    let n = sum t", "    free t", "    n", ""
    , "eat : List (once a) -> ()", "eat xs = open xs of", "    Nil -> ()", "    Cons x xt ->", "        leave x", "        eat xt", ""
    , "eatq : Q (once a) -> ()", "eatq q = open q of", "    Q t x ->", "        free t", "        leave x", ""
    , "eatb : Bx (once a) -> ()", "eatb b = open b of", "    Bx x -> leave x", ""
    , "unBx : view Bx a -> a", "unBx b = view b of", "    Bx x -> x", "", "unQ : view Q a -> a", "unQ q = view q of", "    Q t x -> x", ""
    , "openQ : Q (once a) -> a", "openQ q = open q of", "    Q t x ->", "        free t", "        x", ""
    , "after : ((), once a) -> a", "after u x = x", "", "app : (once a -> b, once a) -> b", "app f x = f x", "", "seeing : (view a -> b, view a) -> b", "seeing f x = f x", ""
    , "first : (view List a, a) -> a", "first xs z = view xs of", "    Nil -> z", "    Cons x xt -> x", ""
    , "later : (view List a, view a -> Int) -> (Int -> Int)", "later xs m = view xs of", "    Nil -> \\k. k", "    Cons x xt -> \\k. m x + k", ""
    , "class K a", "    drop : a -> ()", "    run : view a -> Int", "    dup : view a -> a", "    mk : (Int -> Int) -> a", "    same : a -> (Int -> Int)", ""
    , "instance K T", "    drop t = free t", "    run t = sum t", "    dup t = view t of", "        E -> E", "        N l n r -> N (dup l) n (dup r)", "    mk g = N E (g 1) E", "    same t =", "        let n = sum t", "        free t", "        \\k. n + k", ""
    , "instance K Int", "    drop n = ()", "    run n = n", "    dup n = n", "    mk g = g 2", "    same n = \\k. n + k", ""
    , "instance K W", "    drop w = ()", "    run w = view w of", "        W g -> g 1", "    dup w = view w of", "        W g -> if g 1 == 0 then W (\\k. k) else W (\\k. k + 1)", "    mk g = W g", "    same w = view w of", "        W g -> g", ""
    , "class H f", "    gone : f (once a) -> ()", "    peek : (view f a, view a -> Int) -> Int", "    one : once a -> f a", ""
    , "instance H List", "    gone xs = eat xs", "    peek xs f = look (\\n x. n + f x) 0 xs", "    one x = Cons x Nil", ""
    , "instance H Bx", "    gone b = eatb b", "    peek b f = view b of", "        Bx x -> f x", "    one x = Bx x", ""
    , "instance H Q", "    gone q = eatq q", "    peek q f = view q of", "        Q t x -> sum t + f x", "    one x = Q (N E 7 E) x", "" ]

decl :: [Glob] -> String -> G (Glob, [String])
decl gs name = do
    vs0 <- pick [[], ["a"], ["a"], ["a", "b"]]
    h <- chance 20; k <- chance 40
    marked <- filterM (const (chance 45)) vs0
    let vs = vs0 <> [ "f" | h ]
        ctx = [ ("K", "a") | k, "a" `elem` vs0 ] <> [ ("H", "f") | h ]
        env0 = Env [] [] [] vs0 marked ctx gs
    n <- (+ 1) <$> rnd 3
    ps <- replicateM n (do { t <- ty env0 2; v <- chance 50; pure (v && markable t, t) })
    r <- weighted [(3, pure int), (3, pure (F [(False, int)] int)), (4, ty env0 1), (1, pure unit)]
    let has v = v `elem` concatMap anyIn (r : map snd ps)
    guard (and [ has v | (_, v) <- ctx ])
    let plainly = concatMap open' (r : [ p | (False, p) <- ps ])
        env = env0 { once = filter (`elem` plainly) marked }
    xs <- mapM (const (nm "a")) ps
    let bound = zip xs ps
        inner = env { vars = [ (x, p) | (x, (_, p)) <- bound, not (lin env p) ], seen = [ (x, p) | (x, (True, p)) <- bound, lin env p ] }
        own = [ (x, p) | (x, (False, p)) <- bound, lin env p ]
    rec' <- chance 25
    let self = Glob name vs (once env) ctx ((False, fuel) : ps) r
    (g, params, b) <- if rec'
        then do
            z <- block inner own 2 r
            j <- nm "k"
            s <- block inner { globs = self : self : self : globs env, vars = (j, fuel) : vars inner } own 4 r
            pure (self, "k" : xs, "view k of" : ind (["Z ->"] <> ind z <> ["S " <> j <> " ->"] <> ind s))
        else (\b -> (self { gps = ps }, xs, b)) <$> block inner own 5 r
    let sig = name <> " : " <> (case ctx of { [] -> ""; [(c, v)] -> c <> " " <> v <> " => "; _ -> "(" <> intercalate ", " [ c <> " " <> v | (c, v) <- ctx ] <> ") => " }) <> drop1 (sh (once env) (F (gps g) r))
    guard (length (concat b) < 2500)
    pure (g, sig : (unwords (name : params) <> " =") : ind b)
    where
    drop1 s = init (drop 1 s)
    anyIn = \case { V v -> [v]; C _ ts -> concatMap anyIn ts; A f t -> f : anyIn t; F ps r -> concatMap anyIn (r : map snd ps) }
    open' = \case { V v -> [v]; C _ ts -> concatMap open' ts; A _ t -> open' t; F ps r -> concatMap open' (r : [ p | (False, p) <- ps ]) }

-- What's given is seen before and after, and what comes back as well.
caller :: [Glob] -> [Glob] -> String -> G [String]
caller gs mine name = do
    g <- pick mine
    let env0 = Env [] [] [] [] [] [] gs
    m <- choose env0 g M.empty
    let to = sub (M.mapKeys (drop 1) m)
    (own, ls) <- setup env0
    let env1 = env0 { vars = [ x | x@(_, t) <- own, not (lin env0 t) ] }
        mineOwn = [ x | x@(_, t) <- own, lin env0 t ]
        count p = if p == fuel then pure ("(S (S Z))", ()) else mzero
    (es, o) <- foldM (\(es, o) (v, p) -> weighted [ (9, (\(e, _) -> (es <> [e], o)) <$> count (to p)), (if to p == fuel then 0 else 3, (\(e, o') -> (es <> [e], o')) <$> arg env1 o 3 (v, to p)) ]) ([], mineOwn) (gps g)
    r <- nm "r"
    let t = to (gret g)
        now = "let " <> r <> " = " <> unwords (gname g : es)
        env2 = if lin env0 t then env1 else env1 { vars = replicate 4 (r, t) <> vars env1 }
        o2 = [ (r, t) | lin env0 t ] <> o
    b <- block env2 o2 4 int
    pure ([name <> " : () -> Int", name <> " () ="] <> ind (ls <> [now] <> b))
    where
    setup env = foldM (\(own, ls) i -> do
        t <- pick [tree, tree, F [(False, int)] int, list tree, qu (F [(False, int)] int), bx (F [(False, int)] int), qu int, list (F [(False, int)] int), C "W" []]
        let env' = env { vars = [ x | x@(_, u) <- own, not (lin env u) ], seen = [] }
        (e, o) <- expr env' [ x | x@(_, u) <- own, lin env u ] 3 t
        let v = "s" <> show (i :: Int)
        pure ((v, t) : [ x | x@(_, u) <- own, not (lin env u) ] <> o, ls <> ["let " <> v <> " = " <> e])) ([], []) [0 .. 3]

gen :: Word64 -> G a -> (Maybe a, Word64)
gen s g = runState (runMaybeT g) s

program :: Lib -> IORef (M.Map String Int) -> Word64 -> IO ([[String]], [([String], String)])
program lib stats s0 = go s0 (0 :: Int) [] []
    where
    count k = modifyIORef' stats (M.insertWith (+) k 1)
    ok fs = either (Just . C8.unpack) (const Nothing) (quick lib (C8.pack (preamble <> unlines (concat fs) <> "main () = ()\n")))
    try' fs = evaluate (let r = ok fs in maybe 0 length r `seq` r) `catch` \e -> do { hPutStrLn stderr ("CRASH " <> show (e :: ErrorCall)); pure (Just "crash") }
    why e = "no: " <> take 60 (dropWhile (`elem` ("0123456789: " :: String)) (drop 1 (dropWhile (/= ':') e)))
    go s i mine fs
        | i >= 24 = if null mine then pure ([], []) else calls s (0 :: Int) mine fs []
        | otherwise = case gen s (decl (mine <> mine <> base) ("f" <> show i)) of
            (Nothing, s') -> go s' (i + 1) mine fs
            (Just (g, src), s') -> try' (fs <> [src]) >>= \case
                Nothing -> count "accepted" >> go s' (i + 1) (g : mine) (fs <> [src])
                Just e -> count "refused" >> count (why e) >> go s' (i + 1) mine fs
    calls s j mine fs cs
        | j >= 40 = pure (fs, cs)
        | otherwise = case gen s (caller (mine <> base) mine ("m" <> show j)) of
            (Nothing, s') -> calls s' (j + 1) mine fs cs
            (Just src, s') -> try' (fs <> [src]) >>= \r -> calls s' (j + 1) mine fs (cs <> [ (src, "m" <> show j) | isNothing r ])

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    [from, count, dir] <- getArgs
    lib <- prepare "import Collections.List (List(..)) qualified as L\nimport Core.Allocator (leave)\nmain () = ()\n"
    stats <- newIORef M.empty; outs <- newIORef M.empty
    forM_ [read from .. read from + read count - 1 :: Int] $ \seed -> do
        p <- timeout 60000000 (program lib stats (fromIntegral seed * 0x9E3779B97F4A7C15 + 12345))
        fine <- fmap concat $ forM (maybe [] (\(fs, cs) -> map ((,) fs) cs) p) $ \(fs, (c, name)) -> do
            let src = C8.pack (preamble <> unlines (concat fs) <> unlines c <> "main () =\n    if " <> name <> " () == 123456 then putLine \"a\" else putLine \"b\"\n")
            case quick lib src of
                Left e -> [] <$ hPutStrLn stderr ("main refused " <> C8.unpack e)
                Right ck -> fmap (\gs -> [ (c, name) | and gs ]) $ forM [mempty, allOptimisations] $ \o -> do
                    r <- either (Stopped . ("nocompile " <>) . C8.unpack) id <$> traverse (run 100000) (compileChecked o ck)
                    modifyIORef' outs (M.insertWith (+) (case r of { Fine _ -> "fine"; Fault _ -> "FAULT"; Stopped w -> "stopped " <> take 60 w; Timeout -> "timeout" }) (1 :: Int))
                    case r of
                        Fault w -> do { putStrLn ("FAULT seed " <> show seed <> " " <> name <> (if null o then "" else " opt") <> ": " <> w); C8.writeFile (dir <> "/both" <> show seed <> name <> ".l3") src }
                        _ -> pure ()
                    pure (case r of { Fine _ -> True; _ -> False })
        -- For running it as machine code: all that ran, in one program that prints them.
        emit <- lookupEnv "EMIT"
        case (emit, p) of
            (Just to, Just (fs, _)) | not (null fine) -> C8.writeFile (to <> "/p" <> show seed <> ".l3") $ C8.pack $
                "import Core.Int qualified as I\n" <> preamble <> unlines (concat fs) <> unlines (concatMap fst fine) <> "main () =\n" <> unlines [ "    putLine (I.toDecimal (" <> m <> " ()))" | (_, m) <- fine ]
            _ -> pure ()
    s <- readIORef stats
    putStrLn ("decls accepted " <> show (M.findWithDefault 0 "accepted" s) <> ", refused " <> show (M.findWithDefault 0 "refused" s))
    forM_ (take 25 (sortOn (negate . snd) [ x | x@(k, _) <- M.toList s, "no: " `isPrefixOf` k ])) $ \(k, n) -> putStrLn ("  " <> show n <> " " <> k)
    readIORef outs >>= print . M.toList

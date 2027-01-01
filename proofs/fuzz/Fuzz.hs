{-# LANGUAGE LambdaCase, OverloadedStrings #-}

-- | Random programs with arenas, for run.sh. Its arguments are the first seed, how many, a
-- directory for the faults, and native, to put there a program for each seed that makes all
-- of its calls that were fine, for native.sh.
module Main (main) where
import Oracle
import Quick
import Optimisation
import Pipeline
import Control.Exception
import Control.Monad
import Control.Monad.Trans.State.Strict
import Control.Monad.Trans.Class
import Control.Monad.Trans.Maybe
import Data.IORef
import Data.List
import Data.Maybe
import Data.Bits
import Data.Word
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map as M
import System.Environment
import System.Timeout
import System.IO
import System.IO.Unsafe

data T = I | B | C String [T] | F [(Bool, T)] T | V String deriving (Eq, Ord, Show)

type G = MaybeT (State Word64)
rnd :: Int -> G Int
rnd n = lift (state (\s0 -> let s1 = s0 `xor` (s0 `shiftL` 13); s2 = s1 `xor` (s1 `shiftR` 7); s3 = s2 `xor` (s2 `shiftL` 17) in (fromIntegral ((s3 * 2685821657736338717) `shiftR` 33) `mod` n, s3)))
pick :: [a] -> G a
pick [] = mzero
pick xs = (xs !!) <$> rnd (length xs)
chance :: Int -> G Bool
chance p = (< p) <$> rnd 100
-- try in random order by weight
weighted :: [(Int, G a)] -> G a
weighted [] = mzero
weighted ws = do
    let tot = sum (map fst ws)
    if tot <= 0 then mzero else do
        k <- rnd tot
        let go i ((w, g) : rest) j | j < w = (i, g) | otherwise = go (i + 1) rest (j - w)
            go i [] _ = (i, mzero)
            (ix, g0) = go (0 :: Int) ws k
        g0 `mplus` weighted (take ix ws <> drop (ix + 1) ws)

sh :: T -> String
sh = go False where
    go p = \case
        I -> "Int"; B -> "Bytes"; V v -> v
        C c [] -> c
        C c ts -> par p (unwords (c : map (go True) ts))
        F ps r -> par True (args ps <> " -> " <> go False r)
    par True s = "(" <> s <> ")"
    par False s = s
    args [] = "()"
    args [p] = arg p
    args ps = "(" <> intercalate ", " (map arg ps) <> ")"
    arg (True, t) = "view " <> go True t
    arg (False, t) = go False t

data Glob = Glob { gname :: String, gvars :: [String], gctx :: [(String, String)], gps :: [(Bool, T)], gret :: T }
data Env = Env { vars :: [(String, T)], arenas :: [String], tvs :: [String], ctxs :: [(String, String)], globs :: [Glob] }

con :: [(String, [String], [T])]
con = [ ("Nil", ["a"], []), ("Cons", ["a"], [V "a", C "List" [V "a"]]), ("Bx", ["a"], [V "a"]), ("Pr", ["a", "b"], [V "a", V "b"])
      , ("Tb", ["a"], [V "a", B]), ("Th", ["a"], [F [] (V "a")]), ("Fn", ["a", "b"], [F [(False, V "a")] (V "b")]), ("Vw", ["a", "b"], [F [(True, V "a")] (V "b")])
      , ("Se", ["a", "b"], [F [(False, F [(False, V "b"), (True, V "a")] (V "b")), (False, V "b")] (V "b")])
      , ("Sl", ["a"], [F [(False, I)] (V "a")])
      , ("Tk", [], [F [] B]), ("Fk", [], [F [(False, I)] I])
      , ("Tl", ["a"], [V "a", C "List" [B]])
      -- These are given what holds something, and their types go by that too: see conT.
      , ("Wr", ["a"], [C "List" [C "List" [V "a"]]]), ("Wf", ["a"], [C "Bx" [F [] (V "a")]]) ]
conT :: String -> String
conT = \case { "Nil" -> "List"; "Cons" -> "List"; "Wr" -> "Wr List"; "Wf" -> "Wf Bx"; c -> c }

base :: [Glob]
base =
    [ Glob "bang" [] [] [(False, B)] B
    , Glob "dup2" [] [] [(True, B), (True, B)] B
    , Glob "B.length" [] [] [(False, B)] I
    , Glob "L.reverse" ["a"] [] [(True, l a)] (l a)
    , Glob "L.append" ["a"] [] [(True, l a), (False, l a)] (l a)
    , Glob "L.foldl" ["a", "b"] [] [(False, F [(False, b), (False, a)] b), (False, b), (True, l a)] b
    , Glob "L.filter" ["a"] [] [(False, F [(False, a)] (C "Bool" [])), (True, l a)] (l a)
    , Glob "map" ["a", "b"] [] [(False, F [(False, a)] b), (False, l a)] (l b)
    , Glob "copyb" [] [] [(True, B)] B
    , Glob "shal" ["a"] [] [(True, C "Bx" [a])] (C "Bx" [a])
    , Glob "unbx" ["a"] [] [(True, C "Bx" [a])] a
    , Glob "untb" ["a"] [] [(True, C "Tb" [a])] a
    , Glob "sndtb" ["a"] [] [(False, C "Tb" [a])] B
    , Glob "fstpr" ["a", "b"] [] [(True, C "Pr" [a, b])] a
    , Glob "sndpr" ["a", "b"] [] [(False, C "Pr" [a, b])] b
    , Glob "unth" ["a"] [] [(False, C "Th" [a])] a
    , Glob "appfn" ["a", "b"] [] [(False, C "Fn" [a, b]), (False, a)] b
    , Glob "appvw" ["a", "b"] [] [(False, C "Vw" [a, b]), (True, a)] b
    , Glob "runse" ["a", "b"] [] [(False, C "Se" [a, b]), (False, F [(False, b), (True, a)] b), (False, b)] b
    , Glob "unsl" ["a"] [] [(False, C "Sl" [a])] a
    , Glob "unwr" ["a"] [] [(True, C "Wr List" [a])] (l (l a))
    , Glob "unwf" ["a"] [] [(True, C "Wf Bx" [a])] (C "Bx" [F [] a])
    , Glob "mix" ["a"] [("K", "a")] [(False, a), (False, B)] a
    , Glob "out" ["a"] [("K", "a")] [(False, a)] B
    , Glob "withf" ["a"] [("K", "a")] [(False, a), (False, F [(False, a)] I)] a
    ]
    where { a = V "a"; b = V "b"; l x = C "List" [x] }

sub :: M.Map String T -> T -> T
sub m = \case
    V v -> M.findWithDefault (V v) v m
    C c ts -> C c (map (sub m) ts)
    F ps r -> F [ (k, sub m p) | (k, p) <- ps ] (sub m r)
    t -> t

match1 :: M.Map String T -> T -> T -> Maybe (M.Map String T)
match1 m p t = case (p, t) of
    (V v, _) | Just t' <- M.lookup v m -> if t' == t then Just m else Nothing
             | "?" `isPrefixOf` v -> Just (M.insert v t m)
    (C c xs, C d ys) | c == d, length xs == length ys -> foldM (\m' (x, y) -> match1 m' x y) m (zip xs ys)
    (F ps r, F qs s) | map fst ps == map fst qs -> foldM (\m' (x, y) -> match1 m' x y) m (zip (map snd ps <> [r]) (map snd qs <> [s]))
    _ | p == t -> Just m
      | otherwise -> Nothing

fresh :: [String] -> T -> T
fresh vs = sub (M.fromList [ (v, V ('?' : v)) | v <- vs ])

ty :: Env -> Int -> G T
ty env d = weighted $
    [ (2, pure I), (6, pure B), (1, pure (C "Tk" [])), (1, pure (C "Fk" [])) ] <> [ (8, V <$> pick (tvs env)) | not (null (tvs env)) ]
    <> if d <= 0 then [] else
    [ (4, (\t -> C "List" [t]) <$> ty env (d - 1)), (3, (\t -> C "Bx" [t]) <$> ty env (d - 1)), (2, (\t -> C "Tb" [t]) <$> ty env (d - 1))
    , (2, (\t -> C "Th" [t]) <$> ty env (d - 1)), (1, (\t -> C "Tl" [t]) <$> ty env (d - 1)), (2, (\t u -> C "Pr" [t, u]) <$> ty env (d - 1) <*> ty env (d - 1))
    , (1, (\t u -> C "Fn" [t, u]) <$> ty env (d - 1) <*> ty env (d - 1)), (1, (\t u -> C "Vw" [t, u]) <$> ty env (d - 1) <*> ty env (d - 1))
    , (1, (\t u -> C "Se" [t, u]) <$> ty env (d - 1) <*> ty env (d - 1)), (3, fun env (d - 1)), (2, (\t -> C "Sl" [t]) <$> ty env (d - 1))
    , (2, (\t -> C "Wr List" [t]) <$> ty env (d - 1)), (2, (\t -> C "Wf Bx" [t]) <$> ty env (d - 1)) ]

fun :: Env -> Int -> G T
fun env d = do
    n <- rnd 3
    F <$> replicateM n (param env d) <*> ty env d
param :: Env -> Int -> G (Bool, T)
param env d = do
    t <- ty env d
    v <- chance 35
    pure (v && markable t, t)
markable :: T -> Bool
markable = \case { I -> False; F _ _ -> False; C "Bool" _ -> False; _ -> True }

-- | What the compiler writes a Copy for.
copyable :: T -> Bool
copyable = \case { B -> True; C c ts -> c `elem` ["List", "Bx", "Pr", "Tb", "Tl"] && all (\t -> t == I || copyable t) ts; _ -> False }

isF :: T -> Bool
isF = \case { F _ _ -> True; _ -> False }

at :: Env -> G String
at env = case arenas env of
    [] -> pure ""
    as -> chance 50 >>= \c -> if c then (\a -> " @" <> a) <$> pick as else pure ""

nm :: String -> G String
nm p = (\n -> p <> show n) <$> rnd 100000

-- | What a parameter's name starts with. One that's only viewed could be of either kind,
-- so it has to be matched with view.
viewed :: String -> Bool -> String
viewed p v = if v then "q" else p

expr :: Env -> Int -> T -> G String
expr env d t = weighted $
    [ (14, fst <$> pick vs) | not (null vs) ]
    <> [ (4, (\a e -> "(copy" <> a <> " " <> e <> ")") <$> at env <*> expr env (d - 1) t) | d > 0, copyable t ] <> [ (6, callVar) | d > 0 ] <> [ (12, callGlob) | d > 0 ]
    <> case t of
        I -> [ (2, show <$> rnd 9) ] <> [ (3, (\a b -> "(" <> a <> " + " <> b <> ")") <$> expr env (d - 1) I <*> expr env (d - 1) I) | d > 0 ]
        B -> [ (3, (\n -> show ("s" <> show n)) <$> rnd 9) ] <> [ (6, (\a e -> "(bang" <> a <> " " <> e <> ")") <$> at env <*> expr env (d - 1) B) | d > 0 ]
        C "Bool" [] -> [ (2, (\e -> "(" <> e <> " == 1)") <$> expr env (d - 1) I) ]
        F ps r -> [ (12, lambda ps r) ]
        C _ _ -> [ (if null fs then 1 else 10, build c fs) | (c, vs', fs) <- con, Just m <- [match1 M.empty (C (conT c) [ V ('?' : v) | v <- vs' ]) t]
                                 , let m' = M.fromList [ (drop 1 k, x) | (k, x) <- M.toList m ], fs <- [map (sub m') fs], null fs || d > 0 ]
        _ -> []
    where
    vs = [ x | x@(_, t') <- vars env, t' == t ]
    build c [] = pure c
    build c fs = do { a <- at env; es <- mapM (expr env (d - 1)) fs; pure ("(" <> unwords ((c <> a) : es) <> ")") }
    lambda ps r = do
        xs <- mapM (nm . viewed "x" . fst) ps
        e <- expr env { vars = zip xs (map snd ps) <> vars env } (d - 1) r
        pure ("(\\" <> unwords (if null xs then ["_"] else xs) <> ". " <> e <> ")")
    callVar = do
        (f, ps) <- pick [ (x, ps) | (x, f) <- vars env, F ps r <- [f], r == t ]
        a <- at env
        es <- mapM (expr env (d - 1) . snd) ps
        pure ("(" <> unwords ((f <> a) : if null es then ["()"] else es) <> ")")
    callGlob = do
        (g, m0) <- pick [ (g, m) | g <- globs env, Just m <- [match1 M.empty (fresh (gvars g) (gret g)) t] ]
        m <- foldM (\m v -> if M.member ('?' : v) m then pure m else do
                        t' <- if v `elem` map snd (gctx g) then kty else ty env 1
                        pure (M.insert ('?' : v) t' m)) m0 (gvars g)
        guard (and [ hasK (m M.! ('?' : v)) | (_, v) <- gctx g ])
        a <- at env
        es <- mapM (expr env (d - 1) . sub m . fresh (gvars g) . snd) (gps g)
        pure ("(" <> unwords ((gname g <> a) : if null es then ["()"] else es) <> ")")
    kty = weighted ([ (3, pure B), (2, (\x -> C "Bx" [x]) <$> ty env 0), (1, pure (C "Tk" [])), (1, pure (C "Fk" [])) ] <> [ (6, V <$> pick (map snd (ctxs env))) | not (null (ctxs env)) ])
    hasK = \case { B -> True; C "Bx" _ -> True; C "Tk" [] -> True; C "Fk" [] -> True; V v -> v `elem` map snd (ctxs env); _ -> False }

-- A call to something that takes a function, alone or in something else.
through :: Env -> T -> G String
through env t = do
    (g, m0) <- pick [ (g, m) | g <- globs env, null (gctx g), any (takes . snd) (gps g), Just m <- [match1 M.empty (fresh (gvars g) (gret g)) t] ]
    m <- foldM (\m v -> if M.member ('?' : v) m then pure m else (\t' -> M.insert ('?' : v) t' m) <$> ty env 0) m0 (gvars g)
    -- Its result is made in the arena if the call's there, and has to be refused.
    a <- chance 30 >>= \c -> if c then at env else pure ""
    es <- mapM (expr env 3 . sub m . fresh (gvars g) . snd) (gps g)
    pure ("(" <> unwords ((gname g <> a) : es) <> ")")
    where
    takes = \case { F _ _ -> True; C c _ | c `elem` ["Se", "Sl", "Th", "Fn", "Vw"] -> True; C _ ts -> any takes ts; _ -> False }

type Block = [String]
ind :: Block -> Block
ind = map ("    " <>)

block :: Env -> Int -> T -> G Block
block env d t = weighted $
    [ (4, (: []) <$> expr env 3 t) ]
    <> if d <= 0 then [] else
    [ (6, do { v <- nm "v"; t' <- ty env 2; e <- expr env 3 t'; rest <- block env { vars = (v, t') : vars env } (d - 1) t; pure (("let " <> v <> " = " <> e) : rest) })
    , (3, do { a <- nm "t"; rest <- block env { arenas = a : arenas env } (d - 1) t; pure (("@" <> a) : rest) })
    -- Something in an arena, and then a call that's likely to be given it by way of a
    -- function, for its result.
    , (3, do
        a <- nm "t"; v <- nm "v"; t' <- weighted [(3, pure B), (3, pure t), (1, ty env 1)]
        let env' = env { arenas = [a] }
        e <- weighted [ (if t' == B then 4 else 0, (\x -> "bang @" <> a <> " " <> x) <$> expr env' 1 B), (3, expr env' 3 t') ]
        r <- through env' { vars = replicate 6 (v, t') <> vars env } t
        pure ["@" <> a, "let " <> v <> " = " <> e, r])
    , (2, do { v <- nm "v"; t' <- ty env 2; b <- block env (d - 1) t'; rest <- block env { vars = (v, t') : vars env } (d - 1) t; pure (("let " <> v <> " =") : ind (ind b) <> rest) })
    , (2, do
        g <- nm "g"; k <- nm "k"; ps <- replicateM 2 (ty env 1); r <- ty env 1; xs <- mapM (const (nm "p")) ps
        let env' = env { vars = zip xs ps <> vars env }
        z <- expr env' 2 r
        es <- mapM (expr env' 2) ps
        let self = "(" <> unwords (g : ("(" <> k <> " - 1)") : es) <> ")"
        step <- chance 60 >>= \c -> if c then pure self else expr env' { vars = ("(" <> self <> ")", r) : ("(" <> self <> ")", r) : vars env' } 2 r
        rest <- block env { vars = (g, F ((False, I) : map ((,) False) ps) r) : vars env } (d - 1) t
        as <- mapM (expr env 2) ps
        rest' <- chance 50
        w <- nm "w"
        rest2 <- block env { vars = (w, r) : vars env } (d - 1) t
        let def = "let " <> unwords (g : k : xs) <> " = if " <> k <> " <= 0 then " <> z <> " else " <> step
        pure (def : if rest' then ("let " <> w <> " = " <> unwords (g : "2" : as)) : rest2 else [ if False then x else x | x <- rest ]))
    , (6, do
        (v, t') <- pick [ x | x@(_, C c _) <- vars env, c /= "Bool" ]
        let cs = [ (c, map (sub m') fs) | (c, vs, fs) <- con, Just m <- [match1 M.empty (C (conT c) [ V ('?' : x) | x <- vs ]) t'], let m' = M.fromList [ (drop 1 k, x) | (k, x) <- M.toList m ] ]
        alts <- forM cs $ \(c, fs) -> do
            xs <- mapM (const (nm "y")) fs
            b <- block env { vars = zip xs fs <> vars env } (d - 1) t
            pure ((unwords (c : xs) <> " ->") : ind b)
        looks <- if take 1 v == "q" then pure True else chance 30
        pure (((if looks then "view " else "case ") <> v <> " of") : ind (concat alts))) ]

preamble :: String
preamble = unlines
    [ "import Collections.List (List(..)) qualified as L", "import Core.Bytes qualified as B (append, copyRange, length)"
    , "newtype Bx a = Bx a", "data Pr a b = Pr a b", "data Tb a = Tb a Bytes", "newtype Th a = Th (() -> a)", "newtype Fn a b = Fn (a -> b)", "newtype Vw a b = Vw (view a -> b)"
    , "data Se a r = Se (((r, view a) -> r, r) -> r)", "data Tl a = Tl a (List Bytes)", "data Sl a = Sl (Int -> a)", "unsl : Sl a -> a", "unsl s = case s of", "    Sl g -> g 1"
    , "data Wr f a = Wr (f (List a))", "data Wf f a = Wf (f (() -> a))", "unwr : view Wr f a -> f (List a)", "unwr w = view w of", "    Wr x -> x", "unwf : view Wf f a -> f (() -> a)", "unwf w = view w of", "    Wf x -> x"
    , "bang : Bytes -> Bytes", "bang s = s <> \"!\"", "dup2 : (view Bytes, view Bytes) -> Bytes", "dup2 a b = B.append a b", "copyb : view Bytes -> Bytes", "copyb s = B.copyRange s 0 (B.length s)"
    , "shal : view Bx a -> Bx a", "shal b = view b of", "    Bx x -> Bx x", "unbx : view Bx a -> a", "unbx b = view b of", "    Bx x -> x"
    , "untb : view Tb a -> a", "untb b = view b of", "    Tb x _ -> x", "sndtb : Tb a -> Bytes", "sndtb b = case b of", "    Tb _ x -> x"
    , "fstpr : view Pr a b -> a", "fstpr b = view b of", "    Pr x _ -> x", "sndpr : Pr a b -> b", "sndpr b = case b of", "    Pr _ x -> x"
    , "unth : Th a -> a", "unth b = case b of", "    Th g -> g ()", "appfn : (Fn a b, a) -> b", "appfn f x = case f of", "    Fn g -> g x"
    , "appvw : (Vw a b, view a) -> b", "appvw f x = case f of", "    Vw g -> g x"
    , "runse : (Se a r, (r, view a) -> r, r) -> r", "runse s f z = case s of", "    Se g -> g f z"
    , "class K a", "    mix : (a, Bytes) -> a", "    out : a -> Bytes", "    withf : (a, a -> Int) -> a", ""
    , "instance K Bytes", "    mix x y = y", "    out x = x", "    withf x f = x", ""
    , "instance K (Bx a)", "    mix x y = x", "    out x = \"bx\"", "    withf x f = x", ""
    , "newtype Tk = Tk (() -> Bytes)", "unk : Tk -> Bytes", "unk t = case t of", "    Tk g -> g ()", "newtype Fk = Fk (Int -> Int)", "unfk : (Fk, Int) -> Int", "unfk t n = case t of", "    Fk g -> g n", "instance K Tk", "    mix x y = Tk (\\_. y)", "    out x = unk x", "    withf x f = Tk (\\_. if f x == 0 then unk x else \"n\")", ""
    , "instance K Fk", "    mix x y = Fk (\\n. n + B.length y)", "    out x = \"fn\"", "    withf x f = Fk (\\n. n + f x)", ""
    , "tList : (a -> Int, List a) -> Int", "tList f xs = L.foldl (\\n x. n + f x) 0 xs", "tBx : (a -> Int, Bx a) -> Int", "tBx f b = case b of", "    Bx x -> f x"
    , "tPr : (a -> Int, b -> Int, Pr a b) -> Int", "tPr f g b = case b of", "    Pr x y -> f x + g y", "tTb : (a -> Int, Tb a) -> Int", "tTb f b = case b of", "    Tb x y -> f x + B.length y"
    , "tTl : (a -> Int, Tl a) -> Int", "tTl f b = case b of", "    Tl x y -> f x + tList (\\s. B.length s) y"
    , "tTh : (a -> Int, Th a) -> Int", "tTh f b = case b of", "    Th g -> f (g ())", "" ]

-- An Int that needs all of a value.
touch :: Env -> T -> String -> G String
touch env t e = case t of
    I -> pure e
    B -> pure ("(B.length " <> e <> ")")
    C "Bool" [] -> pure ("(if " <> e <> " then 1 else 0)")
    C c [a] | c `elem` ["List", "Bx", "Tb", "Tl", "Th"] -> do { f <- lam a; pure ("(t" <> c <> " " <> f <> " " <> e <> ")") }
    C "Wr List" [a] -> touch env (C "List" [C "List" [a]]) ("(unwr " <> e <> ")")
    C "Wf Bx" [a] -> touch env (C "Bx" [F [] a]) ("(unwf " <> e <> ")")
    C "Sl" [a] -> touch env a ("(unsl " <> e <> ")")
    C "Tk" [] -> pure ("(B.length (unk " <> e <> "))")
    C "Fk" [] -> pure ("(unfk " <> e <> " 3)")
    C "Pr" [a, b] -> do { f <- lam a; g <- lam b; pure ("(tPr " <> f <> " " <> g <> " " <> e <> ")") }
    C "Fn" [a, b] -> do { x <- expr env 2 a; touch env b ("(appfn " <> e <> " " <> x <> ")") }
    C "Vw" [a, b] -> do { x <- expr env 2 a; touch env b ("(appvw " <> e <> " " <> x <> ")") }
    C "Se" [a, b] -> do { f <- expr env 2 (F [(False, b), (True, a)] b); z <- expr env 2 b; touch env b ("(runse " <> e <> " " <> f <> " " <> z <> ")") }
    F ps r -> do { xs <- mapM (expr env 2 . snd) ps; touch env r ("(" <> unwords (e : if null xs then ["()"] else xs) <> ")") }
    _ -> mzero
    where
    lam a = do { x <- nm "z"; b <- touch env a x; pure ("(\\" <> x <> ". " <> b <> ")") }

decl :: [Glob] -> String -> G (Glob, [String])
decl gs name = weighted [(15, opener gs name), (15, digger name), (15, escaper gs name), (70, decl' gs name)]

-- Gives what one of those gets, when it's called in an arena that's then freed.
escaper :: [Glob] -> String -> G (Glob, [String])
escaper gs name = do
    r <- pick [C "Bx" [B], C "List" [B], C "Pr" [I, I]]
    g <- pick [ g | g <- gs, gvars g == ["a"], gret g == V "a", [(False, t)] <- [gps g], isF t || made t ]
    let env = Env [] ["t"] [] [] gs
        t   = sub (M.fromList [("a", r)]) (snd (head (gps g)))
    outside <- chance 40
    keeps <- chance 50
    if keeps then keeper g else do
     e <- expr env { arenas = [], vars = [] } 5 t
     pure $ if outside
        then (Glob name [] [] [(False, t)] r, [name <> " : " <> init (drop 1 (sh (F [(False, t)] r))), name <> " o =", "    @t", "    " <> gname g <> " @t o"])
        else (Glob name [] [] [] r, [name <> " : () -> " <> sh r, name <> " () =", "    @t", "    " <> gname g <> " @t " <> e])
    where
    -- What it gets is made by a function that's given something from the arena.
    keeper g = do
        let a = V "a"
            t = sub (M.fromList [("a", a)]) (snd (head (gps g)))
            h = F [(False, B)] a
        e <- expr (Env (replicate 3 ("v", B) <> replicate 3 ("(h v)", a) <> [("h", h)]) [] ["a"] [] gs) 5 t
        pure (Glob name ["a"] [] [(False, h)] a, [name <> " : " <> init (drop 1 (sh (F [(False, h)] a))), name <> " h =", "    @t", "    let v = bang @t \"k\"", "    " <> gname g <> " " <> e])
    made = \case { C c _ -> c `elem` ["Th", "Sl", "Fn", "Bx"]; _ -> False }

-- Gets what a function makes out of what it's in, which can be in something else, or
-- be what another function gives.
digger :: String -> G (Glob, [String])
digger name = do
    (t, e) <- out 2 "o" (V "a")
    pure (Glob name ["a"] [] [(False, t)] (V "a"), [name <> " : " <> init (drop 1 (sh (F [(False, t)] (V "a")))), name <> " o = " <> e])
    where
    -- A type that has this in it, and how to get it from something of that type.
    out :: Int -> String -> T -> G (T, String)
    out d x r = do
        (t, get) <- pick $
            [ (C "Th" [r], \y -> "(unth " <> y <> ")"), (C "Sl" [r], \y -> "(unsl " <> y <> ")"), (F [(False, I)] r, \y -> "(" <> y <> " 1)")
            , (C "Fn" [I, r], \y -> "(appfn " <> y <> " 1)") ]
            <> [ (C "Bx" [r], \y -> "(unbx " <> y <> ")") | d < 2 ]
        more <- if d <= 0 then pure False else chance 60
        if more then (\(t', e) -> (t', get e)) <$> out (d - 1) x t else pure (t, get x)

-- Takes a function out of something, and gives what it does.
opener :: [Glob] -> String -> G (Glob, [String])
opener gs name = do
    r <- pick [B, C "List" [B], C "Bx" [B]]
    w <- pick ["List", "Bx", "Tb"]
    let t = C w [F [(False, I)] r]
        env = Env [("o", t)] [] [] [] gs
    alts <- case w of
        "List" -> (\e -> ["Cons g _ -> g 1", "Nil -> " <> e]) <$> expr env { vars = [] } 1 r
        "Bx" -> pure ["Bx g -> g 1"]
        _ -> pure ["Tb g _ -> g 1"]
    pure (Glob name [] [] [(False, t)] r, (name <> " : " <> init (drop 1 (sh (F [(False, t)] r)))) : (name <> " o = case o of") : ind alts)

decl' :: [Glob] -> String -> G (Glob, [String])
decl' gs name = do
    vs <- pick [[], [], ["a"], ["a"], ["a", "b"]]
    k <- chance 25
    let ctx = [ ("K", "a") | k, "a" `elem` vs ]
        env = Env [] [] vs ctx gs
    n <- (+ 1) <$> rnd 3
    -- What others give is likelier, for calls to them.
    r <- weighted [(2, ty env 2), (if null vs then 2 else 0, pick (map gret (filter (null . gvars) gs)))]
    -- One that takes a function, maybe out of something else, that gives what it does.
    giving <- chance 30
    first <- if not giving then param env 2 else do
        q <- weighted [(3, pure I), (1, ty env 0)]
        w <- weighted [(2, pure id), (3, (\c x -> C c [x]) <$> pick ["List", "Bx", "Tb"])]
        pure (False, w (F [(False, q)] r))
    ps <- (first :) <$> replicateM (n - 1) (param env 2)
    xs <- mapM (nm . viewed "a" . fst) ps
    b <- block env { vars = zip xs (map snd ps) } 4 r
    let sig = name <> " : " <> (if null ctx then "" else "K a => ") <> drop1 (sh (F ps r))
    guard (length (concat b) < 2500)
    pure (Glob name vs ctx ps r, sig : (unwords (name : xs) <> " =") : ind b)
    where drop1 s = if take 1 s == "(" then init (drop 1 s) else s

caller :: [Glob] -> [Glob] -> String -> G [String]
caller gs mine name = do
    g <- pick mine
    let env0 = Env [] [] [] [] gs
    m <- M.fromList <$> mapM (\v -> (,) v <$> if null (gctx g) then ty env0 1 else pick [B, C "Bx" [B], C "Tk" [], C "Fk" []]) (gvars g)
    es <- mapM (expr env0 3 . sub m . snd) (gps g)
    e <- touch env0 (sub m (gret g)) "r"
    let as = nub (concatMap (const []) es)
    pure ([name <> " : () -> Int", name <> " () =", "    let r = " <> unwords (gname g : es) <> as, "    " <> e])

gen :: Word64 -> G a -> (Maybe a, Word64)
gen s g = runState (runMaybeT g) s

program :: Lib -> IORef (Int, Int) -> Word64 -> IO (Maybe ([[String]], [String], Word64))
program lib stats s0 = (if dbg then _debug lib [] else pure ()) >> go s0 (0 :: Int) [] []
    where
    ok fs = case quick lib (C8.pack (preamble <> unlines (concat fs) <> "main () = ()\n")) of { Right _ -> True; Left _ -> False }
    go s i mine fs
        | i >= 26 = calls s (0 :: Int) (map fst mine) fs []
        | otherwise = do
            let (r, s') = gen s (decl (map fst mine <> map fst mine <> base) ("f" <> show i))
            case r of
                Nothing -> go s' (i + 1) mine fs
                Just (g, src) -> do
                    good <- evaluate (ok (fs <> [src])) `catch` \e -> do { hPutStrLn stderr ("CRASH " <> show (e :: ErrorCall) <> "\n" <> unlines src); pure False }
                    when (dbg && not good) $ do { hPutStrLn stderr (unlines src); _debug lib (fs <> [src]) }
                    modifyIORef' stats (\(a, b) -> (a + fromEnum good, b + 1))
                    if good then go s' (i + 1) ((g, ()) : mine) (fs <> [src]) else go s' (i + 1) mine fs
    calls s j mine fs cs
        | null mine = pure Nothing
        | j >= 30 = pure (Just (fs, map (head . words . head) cs, s)) >>= \x -> pure (fmap (\(a, b, c) -> (a <> cs, b, c)) x)
        | otherwise = do
            let (r, s') = gen s (caller (mine <> base) mine ("m" <> show j))
            case r of
                Nothing -> calls s' (j + 1) mine fs cs
                Just src -> if ok (fs <> [src]) then calls s' (j + 1) mine fs (cs <> [src]) else calls s' (j + 1) mine fs cs

{-# NOINLINE dbg #-}
dbg :: Bool
dbg = unsafePerformIO (isJust <$> lookupEnv "DBG")

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    args <- getArgs
    let from : count : dir : more = args
    lib <- prepare "import Collections.List (List(..)) qualified as L\nimport Core.Bytes qualified as B (length)\nimport Core.Int qualified as I (toDecimal)\nmain () = ()\n"
    stats <- newIORef (0, 0); outs <- newIORef M.empty
    forM_ [read from .. read from + read count - 1 :: Int] $ \seed -> do
        p <- timeout 60000000 (program lib stats (fromIntegral seed * 0x9E3779B97F4A7C15 + 12345))
        case join p of
            Nothing -> pure ()
            Just (fs, cs, _) -> do
                goods <- newIORef []
                -- each call as its own program, since one may stop
                forM_ cs $ \c -> do
                    fine <- newIORef []
                    let src = C8.pack ("import Core.Int qualified as I (toDecimal)\n" <> preamble <> unlines (concat fs) <> "main () = putLine (I.toDecimal (" <> c <> " ()))\n")
                    case quick lib src of
                        Left e -> hPutStrLn stderr ("main refused " <> C8.unpack e)
                        Right ck -> forM_ [mempty, allOptimisations] $ \o -> case compileChecked o ck of
                            Left e -> modifyIORef' outs (M.insertWith (+) ("nocompile " <> take 40 (C8.unpack e)) (1 :: Int))
                            Right prog -> do
                                r <- run 200000 prog
                                let tag = case r of { Fine _ -> "fine"; Fault _ -> "FAULT"; Stopped w -> "stopped " <> take 20 w; Timeout -> "timeout" }
                                modifyIORef' outs (M.insertWith (+) tag 1)
                                case r of
                                    Fine printed -> modifyIORef' fine (printed :)
                                    Fault w -> do { putStrLn ("FAULT seed " <> show seed <> " " <> c <> (if null o then "" else " opt") <> ": " <> w); C8.writeFile (dir <> "/fault" <> show seed <> c <> ".l3") src }
                                    _ -> pure ()
                    readIORef fine >>= \case
                        [inlined, [n]]
                            | inlined == [n] -> modifyIORef' goods (<> [(c, n)])
                            | otherwise -> do { putStrLn ("FAULT seed " <> show seed <> " " <> c <> ": inlining changes what it gives"); C8.writeFile (dir <> "/fault" <> show seed <> c <> ".l3") src }
                        _ -> pure ()
                good <- readIORef goods
                when ("native" `elem` more && not (null good)) $ do
                  C8.writeFile (dir <> "/native" <> show seed <> ".expected") (C8.unlines (concat [ [n, "0"] | (_, n) <- good ]))
                  writeFile (dir <> "/native" <> show seed <> ".l3") $
                    "import Core.Allocator qualified as A (linearHeld)\nimport Core.Int qualified as I (toDecimal)\n" <> preamble
                    <> unlines (concat fs) <> "main () =\n"
                    <> concat [ "    putLine (I.toDecimal (" <> c <> " ()))\n    putLine (I.toDecimal (A.linearHeld ()))\n" | (c, _) <- good ]
    readIORef stats >>= \(a, b) -> putStrLn ("decls accepted " <> show a <> "/" <> show b)
    readIORef outs >>= \m -> putStrLn (show (M.toList m))

_debug :: Lib -> [[String]] -> IO ()
_debug lib fs = either (C8.hPutStrLn stderr) (const (pure ())) (quick lib (C8.pack (preamble <> unlines (concat fs) <> "main () = ()\n")))

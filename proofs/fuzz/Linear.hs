{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- | Makes random programs with linear types. It keeps track of what's owned, viewed and used
-- up, so that most of what it makes is accepted. About half of its functions break a rule on
-- purpose, and only one each, as otherwise they'd be refused for another. If one of those is
-- accepted, running it shows whether it should have been: see 'Oracle'. If one that breaks none is
-- refused, that's REFUSED, unless it's for what this can't know: see 'excused'.
module Main (main) where
-- Its arguments are the first seed, how many, and where to put programs with a fault, or refused. Then
-- it can have the names of rules, to break only those; why, to say why each is refused; and
-- native, to put there a program for each seed that makes all of its calls that were fine,
-- and prints what each gives and how many linear cells there then are, which has to be none.
-- Interpreting stops short of the code generator.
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

-- | Ordinary, linear, or a view of either.
data Kind = O | L | E deriving (Eq, Ord, Show)
data T = I | B | File | D Kind String [T] | F [(Bool, T)] T | V String deriving (Eq, Ord, Show)
-- | What a signature says of a type variable.
data Cls = Plain | AnyC | AnyDrop | AnySh deriving (Eq, Show)

type G = MaybeT (State Word64)
rnd :: Int -> G Int
rnd n = lift (state (\s0 -> let s1 = s0 `xor` (s0 `shiftL` 13); s2 = s1 `xor` (s1 `shiftR` 7); s3 = s2 `xor` (s2 `shiftL` 17) in (fromIntegral ((s3 * 2685821657736338717) `shiftR` 33) `mod` n, s3)))
pick :: [a] -> G a
pick [] = mzero
pick xs = (xs !!) <$> rnd (length xs)
chance :: Int -> G Bool
chance p = (< p) <$> rnd 100
weighted :: [(Int, G a)] -> G a
weighted ws0 = case filter ((> 0) . fst) ws0 of
    [] -> mzero
    ws -> do
        k <- rnd (sum (map fst ws))
        let ix = length (takeWhile (<= k) (scanl1 (+) (map fst ws)))
        snd (ws !! ix) `mplus` weighted (take ix ws <> drop (ix + 1) ws)

-- | A rule that a function breaks.
data Rule
    = Again    -- ^ uses what's been used up
    | Viewed   -- ^ uses up what it only views
    | Forget   -- ^ leaves something
    | Branch   -- ^ uses something up on only one way through
    | Order    -- ^ has a call view what it's also given
    | Capture  -- ^ has something linear in an ordinary function
    | LetView  -- ^ uses up what a let view still views
    | NotAny   -- ^ gives something linear to what doesn't say Any
    | NotDrop  -- ^ drops what can't be
    | Contain  -- ^ puts something linear in something ordinary
    | Partial  -- ^ gives something linear to a call that isn't finished
    | Wild     -- ^ matches something linear with _
    | Marks    -- ^ gives a function that views to what wants one that uses up, or the other way
    | Leave    -- ^ gives what's in an arena that's freed, inside something linear
    deriving (Bounded, Enum, Eq, Show)

wrongly :: Env -> Rule -> G Bool
wrongly env r = if breaks env == Just r then chance 35 else pure False

data State' = Own | Vw | Gone | Loc deriving (Eq, Show)
data Slot = Slot { sn :: String, sty :: T, sst :: State' }
data Glob = Glob { gname :: String, gvars :: [(String, Cls)], gps :: [(Bool, T)], gret :: T }
-- | 'stops' is whether every way through can end in an error. What a block like that should have
-- used up is still there after it, as far as the checker goes.
data Env = Env { slots :: [Slot], arenas :: [String], tvs :: [(String, Cls)], globs :: [Glob], breaks :: Maybe Rule, stops :: Bool }

sh :: T -> String
sh = go False
    where
    go p = \case
        I -> "Int"; B -> "Bytes"; File -> "File"; V v -> v
        D k c ts -> par p ((if k == L then "linear " else "") <> unwords (c : map (go True) ts))
        F ps r -> par True (params ps <> " -> " <> go False r)
    par True s = "(" <> s <> ")"
    par False s = s

params :: [(Bool, T)] -> String
params = \case { [] -> "()"; [p] -> arg p; ps -> "(" <> intercalate ", " (map arg ps) <> ")" }
    where
    arg (True, t) = "view " <> sh t
    arg (False, t) = sh t

linear :: Env -> T -> Bool
linear env = \case { File -> True; D L _ _ -> True; D E _ _ -> True; V v -> cls env v /= Plain; _ -> False }

cls :: Env -> String -> Cls
cls env v = fromMaybe Plain (lookup v (tvs env))

droppable, shows' :: Env -> T -> Bool
droppable env = \case { File -> False; D L _ ts -> all (droppable env) ts; D E _ _ -> False; V v -> cls env v `elem` [Plain, AnyDrop]; _ -> True }
shows' env = \case { File -> True; I -> True; D L "List" [t] -> shows' env t; V v -> cls env v == AnySh; _ -> False }

cons :: Kind -> String -> [T] -> [(String, [T])]
cons k c ts = case (c, ts) of
    ("List", [a]) -> [("Nil", []), ("Cons", [a, D k c ts])]
    ("Bx", [a]) -> [("Bx", [a])]
    ("Du", [a, b]) -> [("Du", [a, b])]
    _ | Just (n, f, u) <- held c, [a] <- ts -> [(n, [D L f [u a]])]
    _ -> []

-- | The types that are given what holds something, as Wr (linear List) is, go by that whole
-- name: the constructor, what it's given, and what that holds.
held :: String -> Maybe (String, String, T -> T)
held c = lookup c [ (n <> " (linear " <> f <> ")", (n, f, \a -> D k "List" [a])) | (n, k) <- [("Wr", O), ("Wl", L)], f <- ["List", "Bx"] ]

ty :: Env -> Int -> G T
ty env d = weighted $ [ (3, pure I), (1, pure B), (4, pure File) ] <> [ (8, V . fst <$> pick (tvs env)) | not (null (tvs env)) ]
    <> if d <= 0 then [] else
    [ (5, (\t -> D L "List" [t]) <$> ty env (d - 1)), (3, (\t -> D L "Bx" [t]) <$> ty env (d - 1)), (3, (\t u -> D L "Du" [t, u]) <$> ty env (d - 1) <*> ty env (d - 1))
    , (2, (\t -> D O "List" [t]) <$> plain (ty env (d - 1))), (if breaks env == Just Contain then 4 else 1, (\t -> D O "Bx" [t]) <$> plain (ty env (d - 1)))
    , (3, (\f t -> D L ("Wr (linear " <> f <> ")") [t]) <$> pick ["List", "Bx"] <*> simple (ty env (d - 1))), (2, (\f t -> D L ("Wl (linear " <> f <> ")") [t]) <$> pick ["List", "Bx"] <*> ty env (d - 1)) ]
    where simple g = g >>= \t -> pure (if linear env t then I else t)
          plain g = g >>= \t -> if linear env t && breaks env /= Just Contain then pure I else pure t

param :: Env -> G (Bool, T)
param env = do
    t <- ty env 2
    v <- chance 45
    pure $ if not v then (False, t) else case t of { I -> (False, I); B -> (False, B) {- as a view of Bytes can be of linear ones -}; D O c ts -> (True, D E c ts); _ -> (True, t) }

nm :: String -> G String
nm p = (\n -> p <> show n) <$> rnd 100000

base :: [Glob]
base =
    [ g "mk" [] [(False, I)] File, g "close" [] [(False, File)] I, g "look" [] [(True, File)] I
    , g "count" [a'] [(True, D E "List" [a])] I
    , g "eat" [a'] [(True, F [(False, a)] I), (False, l a)] I
    , g "peekL" [a'] [(True, F [(True, a)] I), (True, D E "List" [a])] I
    , g "peek" [a'] [(True, F [(True, a)] I), (True, D E "Bx" [a])] I
    , g "mapL" [a', b'] [(True, F [(False, a)] b), (False, l a)] (l b)
    , g "lmap" [a', b'] [(False, F [(False, a)] b), (False, l a)] (l b)
    , g "unBx" [a'] [(False, D L "Bx" [a])] a
    , g "unWr" [("a", Plain)] [(False, D L "Wr (linear List)" [a])] (l (D O "List" [a])), g "unWr" [("a", Plain)] [(False, D L "Wr (linear Bx)" [a])] (D L "Bx" [D O "List" [a]])
    , g "swapD" [a', b'] [(False, D L "Du" [a, b])] (D L "Du" [b, a])
    , g "with" [a'] [(False, a), (True, F [(True, a)] I), (True, F [(False, a)] I)] I
    , g "late" [a'] [(False, a), (True, a), (True, F [(True, a)] I), (True, F [(False, a)] I)] I
    , g "app" [] [(True, F [(False, I)] I)] I
    , g "app2" [] [(True, F [(False, I)] I), (False, I)] I
    , g "keepF" [] [(False, F [(False, I)] I)] (F [(False, I)] I)
    , g "after" [a'] [(False, a), (False, I)] a
    , g "pushL" [a'] [(False, a), (False, l a)] (l a)
    , g "appendL" [a'] [(False, l a), (False, l a)] (l a)
    , g "firstOr" [("a", AnyDrop)] [(False, a), (False, l a)] a
    , g "dropB" [("a", AnyDrop)] [(False, a)] I
    , g "sh" [("a", AnySh)] [(True, a)] I, g "fin" [("a", AnySh)] [(False, a)] I
    , g "toO" [] [(False, l I)] (D O "List" [I]), g "fromO" [("a", Plain)] [(False, D O "List" [a])] (l a)
    , g "copyL" [] [(True, l I)] (l I)
    , g "dup" [("a", Plain)] [(False, a)] (D L "Du" [a, a]), g "bang" [] [(False, B)] B
    , g "same" [("a", Plain)] [(True, a)] a ]
    where
    g = Glob; a = V "a"; b = V "b"; a' = ("a", AnyC); b' = ("b", AnyC); l x = D L "List" [x]

preamble :: String
preamble = unlines
    [ "import Collections.List (List(..)) qualified as L", "import Core.Bytes qualified as B (length)"
    , "linear newtype File = File Int", "newtype Bx a = Bx a", "data Du a b = Du a b", "data Wr f a = Wr (f (List a))", "data Wl f a = Wl (f (linear List a))"
    -- Only for what's ordinary, as the other has a list of them that is.
    , "data Ix a = Ix (linear Ro a) Int", "data Ro a = Ro (List a)"
    , "mk : Int -> File", "mk n = File n", "close : File -> Int", "close f = open f of", "    File n -> n", "look : view File -> Int", "look f = view f of", "    File n -> n"
    , "count : Any a => view List a -> Int", "count xs = view xs of", "    Nil -> 0", "    Cons _ xt -> 1 + count xt"
    , "eat : Any a => (view (a -> Int), linear List a) -> Int", "eat f xs = open xs of", "    Nil -> 0", "    Cons x xt -> f x + eat f xt"
    , "eatBx : Any a => (view (a -> Int), linear Bx a) -> Int", "eatBx f b = open b of", "    Bx x -> f x"
    , "eatDu : (Any a, Any b) => (view (a -> Int), view (b -> Int), linear Du a b) -> Int", "eatDu f g d = open d of", "    Du x y -> f x + g y"
    , "peekL : Any a => (view (view a -> Int), view List a) -> Int", "peekL f xs = view xs of", "    Nil -> 0", "    Cons x xt -> f x + peekL f xt"
    , "peek : Any a => (view (view a -> Int), view Bx a) -> Int", "peek f b = view b of", "    Bx x -> f x"
    , "mapL : (Any a, Any b) => (view (a -> b), linear List a) -> linear List b", "mapL f xs = open xs of", "    Nil -> Nil", "    Cons x xt -> Cons (f x) (mapL f xt)"
    , "class Any f => LFunctor f", "    lmap : (Any a, Any b) => (a -> b, f a) -> f b", ""
    , "instance LFunctor (linear List)", "    lmap f xs = open xs of", "        Nil -> Nil", "        Cons x xt -> Cons (f x) (lmap f xt)", ""
    -- Nothing else says that one that's only made here is linear.
    , "isL : Any a => linear List a -> linear List a", "isL xs = xs"
    , "unBx : Any a => linear Bx a -> a", "unBx b = open b of", "    Bx x -> x"
    , "unWr : Any f => linear Wr f a -> f (List a)", "unWr w = open w of", "    Wr x -> x"
    , "eatWrList : (view (linear List (List a) -> Int), linear Wr (linear List) a) -> Int", "eatWrList f w = open w of", "    Wr x -> f x"
    , "eatWrBx : (view (linear Bx (List a) -> Int), linear Wr (linear Bx) a) -> Int", "eatWrBx f w = open w of", "    Wr x -> f x"
    , "eatWlList : Any a => (view (linear List (linear List a) -> Int), linear Wl (linear List) a) -> Int", "eatWlList f w = open w of", "    Wl x -> f x"
    , "eatWlBx : Any a => (view (linear Bx (linear List a) -> Int), linear Wl (linear Bx) a) -> Int", "eatWlBx f w = open w of", "    Wl x -> f x"
    , "swapD : (Any a, Any b) => linear Du a b -> linear Du b a", "swapD d = open d of", "    Du x y -> Du y x"
    , "with : Any a => (a, view (view a -> Int), view (a -> Int)) -> Int", "with r f k =", "    let n = f r", "    n + k r"
    -- Given the same thing twice, it would look at it when it's been used up.
    , "late : Any a => (a, view a, view (view a -> Int), view (a -> Int)) -> Int", "late x y f k =", "    let n = k x", "    n + f y"
    , "app : view (Int -> Int) -> Int", "app f = f 1 + f 2", "app2 : (view (Int -> Int), Int) -> Int", "app2 f n = f (f n)"
    , "keepF : (Int -> Int) -> (Int -> Int)", "keepF f = f"
    , "after : Any a => (a, Int) -> a", "after x n = x"
    , "pushL : Any a => (a, linear List a) -> linear List a", "pushL x xs = Cons x xs"
    , "appendL : Any a => (linear List a, linear List a) -> linear List a", "appendL xs ys = open xs of", "    Nil -> ys", "    Cons x xt -> Cons x (appendL xt ys)"
    , "firstOr : (Any a, Drop a) => (a, linear List a) -> a", "firstOr z xs = open xs of", "    Nil -> z", "    Cons x xt ->", "        drop z", "        drop xt", "        x"
    , "dropB : (Any a, Drop a) => a -> Int", "dropB x =", "    drop x", "    1"
    , "class Any a => Sh a", "    sh : view a -> Int", "    fin : a -> Int", ""
    , "instance Sh Int", "    sh n = n", "    fin n = n", "", "instance Sh File", "    sh f = look f", "    fin f = close f", ""
    , "instance (Any a, Sh a) => Sh (linear List a)", "    sh xs = view xs of", "        Nil -> 0", "        Cons x xt -> sh x + sh xt", "    fin xs = open xs of", "        Nil -> 0", "        Cons x xt -> fin x + fin xt", ""
    , "toO : linear List Int -> List Int", "toO xs = open xs of", "    Nil -> Nil", "    Cons x xt -> Cons x (toO xt)"
    , "fromO : List a -> linear List a", "fromO xs = case xs of", "    Nil -> Nil", "    Cons x xt -> Cons x (fromO xt)"
    , "copyL : view linear List Int -> linear List Int", "copyL xs = copy xs"
    , "dup : a -> linear Du a a", "dup x = Du x x", "bang : Bytes -> Bytes", "bang s = s <> \"!\"", "same : view a -> a", "same x = x", "" ]

-- * Matching types

type Su = M.Map String T

sub :: Su -> T -> T
sub m = \case { V v -> M.findWithDefault (V v) v m; D k c ts -> D k c (map (sub m) ts); F ps r -> F [ (k, sub m p) | (k, p) <- ps ] (sub m r); t -> t }

-- | The first has been given fresh variables, which start with a ?.
match1 :: Su -> T -> T -> Maybe Su
match1 m p t = case (p, t) of
    (V v@('?' : _), _) -> case M.lookup v m of { Just t' | t' == t -> Just m | otherwise -> Nothing; Nothing -> Just (M.insert v t m) }
    (D k c xs, D j d ys) | c == d, k == j || k == E, length xs == length ys -> foldM (\m' (x, y) -> match1 m' x y) m (zip xs ys)
    (F ps r, F qs s) | map fst ps == map fst qs -> foldM (\m' (x, y) -> match1 m' x y) m (zip (map snd ps <> [r]) (map snd qs <> [s]))
    _ | p == t -> Just m
      | otherwise -> Nothing

-- | A function's type at a use, whose result has this type, if it's given one.
instantiate :: Env -> Glob -> Maybe T -> G ([(Bool, T)], T)
instantiate env g want = do
    let fr = sub (M.fromList [ (v, V ('?' : v)) | (v, _) <- gvars g ])
    m0 <- maybe (pure M.empty) (maybe mzero pure . match1 M.empty (fr (gret g))) want
    -- What there is to give it says what the rest are.
    m1 <- foldM (\m (_, p) -> do
              let fits = [ m' | s <- slots env, sst s /= Gone, Just m' <- [match1 m (fr p) (sty s)], M.size m' > M.size m ]
              try <- chance 75
              if null fits || not try then pure m else pick fits) m0 (gps g)
    m2 <- foldM (\m (v, _) -> if M.member ('?' : v) m then pure m else (\t -> M.insert ('?' : v) t m) <$> ty env 1) m1 (gvars g)
    notAny <- wrongly env NotAny; notDrop <- wrongly env NotDrop
    let fine (v, c) = let t = m2 M.! ('?' : v) in case c of { Plain -> notAny || not (linear env t); AnyC -> True; AnyDrop -> notDrop || droppable env t; AnySh -> shows' env t }
    guard (all fine (gvars g))
    guard (and [ case t of { D E _ _ -> False; F _ _ -> False; _ -> True } | t <- M.elems m2 ])
    pure ([ (v, sub m2 (fr p)) | (v, p) <- gps g ], sub m2 (fr (gret g)))

-- | A function whose signature says a type that nothing else might, as Nil's or a local
-- function's parameter's. It's written where it's used, and 'helped' takes it out:
--
--     {fin x|(Any a, Sh a) => linear List a -> Int}
helper :: Env -> String -> (Bool, T) -> T -> String
helper env e p r = "{" <> e <> "|" <> context [ (v, c) | (v, c) <- tvs env, v `elem` vars (snd p) ] <> params [p] <> " -> " <> sh r <> "}"

vars :: T -> [String]
vars = \case { V v -> [v]; D _ _ ts -> concatMap vars ts; F ps r -> concatMap (vars . snd) ps <> vars r; _ -> [] }

context :: [(String, Cls)] -> String
context vs = case concat [ case c of { Plain -> []; AnyC -> ["Any " <> v]; AnyDrop -> ["Any " <> v, "Drop " <> v]; AnySh -> ["Any " <> v, "Sh " <> v] } | (v, c) <- vs ] of
    [] -> ""; [c] -> c <> " => "; cs -> "(" <> intercalate ", " cs <> ") => "

-- | With its helpers before it, named after it.
helped :: String -> [String] -> [String]
helped name ls = concat [ [n <> " : " <> t, n <> " x = " <> e] | (h, n) <- names, let (e, t) = drop 1 <$> break (== '|') h ] <> map go ls
    where
    names = zip (nub (concatMap found ls)) [ name <> "h" <> show i | i <- [0 :: Int ..] ]
    found l = case break (== '{') l of { (_, _ : r) -> let (h, r') = break (== '}') r in h : found (drop 1 r'); _ -> [] }
    go l = case break (== '{') l of { (a, _ : r) -> let (h, r') = break (== '}') r in a <> fromJust (lookup h names) <> go (drop 1 r'); _ -> l }

fins, shs :: Env -> T -> String
fins env t = helper env "fin x" (False, t) I
shs env t = helper env "sh x" (True, t) I

-- | What a let gives a name to, whose type its uses might not say.
pinned :: Env -> T -> String -> String
pinned env t e = case t of
    D L "List" _ | breaks env == Just Contain -> "isL " <> e
    D _ _ _ | breaks env /= Just Contain      -> helper env "x" (False, t) t <> " " <> e
    _ -> e

-- * Expressions, each with what's left after it

at :: Env -> G String
at env = if null (arenas env) then pure "" else chance 40 >>= \c -> if c then (" @" <>) <$> pick (arenas env) else pure ""

gone :: String -> Env -> Env
gone v env = env { slots = [ if sn s == v then s { sst = Gone } else s | s <- slots env ] }

add :: [Slot] -> Env -> Env
add ss env = env { slots = ss <> slots env }

owned :: Env -> [Slot]
owned env = [ s | s <- slots env, sst s == Own, linear env (sty s) ]

lend :: Env -> Env
lend env = env { slots = [ if sst s == Own && linear env (sty s) then s { sst = Vw } else s | s <- slots env ] }

-- | A parameter, as it is in its function's body.
slot :: Env -> String -> (Bool, T) -> Slot
slot env x (v, t) = Slot x t (case t of { F _ _ | v -> Loc; _ | v, linear env t -> Vw; _ -> Own })

expr :: Env -> Int -> T -> G (String, Env)
expr env d t = weighted $
    [ (14, var) ] <> [ (8, callVar) | d > 0 ] <> [ (9, callGlob) | d > 0 ]
    <> case t of
        I -> [ (3, (\n -> (show n, env)) <$> rnd 9), (if d > 0 then 6 else 0, looking) ]
             <> [ (4, do { (a, e1) <- expr env (d - 1) I; (b, e2) <- expr e1 (d - 1) I; pure ("(" <> a <> " + " <> b <> ")", e2) }) | d > 0 ]
        B -> [ (3, (\n -> (show ("s" <> show n), env)) <$> rnd 9) ]
        File -> [ (3, (\n -> ("(mk " <> show n <> ")", env)) <$> rnd 9) ]
        F ps r -> [ (12, (\e -> (e, env)) <$> lambda env False ps r), (marking 6, (\e -> (e, env)) <$> named env False ps r) ]
        D k c ts | k /= E -> [ (if null fs then 3 else 8, do { a <- at env; (es, e') <- args env (d - 1) (map ((,) False) fs); pure (if null fs then n else "(" <> unwords ((n <> a) : es) <> ")", e') })
                             | (n, fs) <- cons k c ts, null fs || d > 0 || k == L ]
        _ -> []
    where
    marking n = if breaks env == Just Marks then 60 else n
    var = do
        again <- wrongly env Again; viewed <- wrongly env Viewed
        s <- pick [ s | s <- slots env, sty s == t, if linear env t then sst s == (if again then Gone else if viewed then Vw else Own) else sst s /= Loc ]
        pure (sn s, if linear env t then gone (sn s) env else env)
    looking = do
        again <- wrongly env Again
        s <- pick [ s | s <- slots env, sst s `elem` (if again then [Gone] else [Own, Vw]), linear env (sty s) ]
        (\e -> (e, env)) <$> viewInt env (sty s) (sn s)
    callVar = do
        (f, ps) <- pick [ (sn s, ps) | s <- slots env, F ps r <- [sty s], r == t ]
        call f ps
    callGlob = do
        g <- pick [ g | g <- globs env, isJust (match1 M.empty (sub (M.fromList [ (v, V ('?' : v)) | (v, _) <- gvars g ]) (gret g)) t) ]
        (ps, _) <- instantiate env g (Just t)
        case (gname g, ps) of
            ("fin", [(_, u)]) -> call (fins env u) ps
            ("sh", [(_, u)])  -> call (shs env u) ps
            ("lmap", [p, q])  -> do
                (es, e') <- args env (d - 1) [p, q]
                pure ("(lmap " <> head es <> " (isL " <> es !! 1 <> "))", e')
            (n, _) -> call n ps
    call f ps = do
        a <- at env
        (es, e') <- args env (d - 1) ps
        pure ("(" <> unwords ((f <> a) : if null es then ["()"] else es) <> ")", e')

-- | What's owned is given away first, and then the rest is looked at.
args :: Env -> Int -> [(Bool, T)] -> G ([String], Env)
args env0 d ps = do
    (firsts, env1) <- foldM (\(done, env) p -> if later p then pure (done <> [Nothing], env) else (\(e, env') -> (done <> [Just e], env')) <$> expr env d (snd p)) ([], env0) ps
    es <- forM (zip ps firsts) $ \(p, first) -> maybe (look' env1 p) pure first
    pure (es, env1)
    where
    later (v, t) = v && case t of { F _ _ -> True; _ -> linear env0 t }
    look' env (_, t) = case t of
        F fs r -> weighted [ (3, sn <$> pick [ s | s <- slots env, sty s == t, sst s `elem` [Own, Loc] ]), (5, lambda env True fs r), (if breaks env == Just Marks then 30 else 3, named env True fs r) ]
        _ -> do
            order <- wrongly env Order
            sn <$> pick [ s | s <- slots env, isJust (match1 M.empty t (sty s)), sst s `elem` (if order then [Gone] else [Own, Vw]) ]

-- | A function that has a name already, and maybe the wrong marks.
named :: Env -> Bool -> [(Bool, T)] -> T -> G String
named env local ps r = do
    marks <- wrongly env Marks
    let fits qs s = s == r && map snd qs == map snd ps && (map fst qs == map fst ps) /= marks
    pick ([ gname g | g <- globs env, null (gvars g), fits (gps g) (gret g) ]
          <> concat [ replicate 3 (sn s) | s <- slots env, F qs u <- [sty s], fits qs u, sst s == Own || local && sst s == Loc ])

-- | What a function can have in it.
inside :: Env -> Bool -> G Env
inside env local = do
    capture <- wrongly env Capture
    pure $ if local || capture then lend env else env { slots = [ s | s <- slots env, not (linear env (sty s)), sst s /= Loc ] }

written :: (Bool, T) -> String -> G String
written (v, _) x = (\w -> if v && w then "(view " <> x <> ")" else x) <$> chance 30

lambda :: Env -> Bool -> [(Bool, T)] -> T -> G String
lambda env local ps r = do
    env' <- inside env local
    xs <- mapM (const (nm "y")) ps
    e <- closed (add (zipWith (slot env) xs ps) env') 2 r
    ws <- zipWithM written ps xs
    pure ("(\\" <> unwords (if null ws then ["_"] else ws) <> ". " <> e <> ")")

-- | On one line, using up all that's owned.
closed :: Env -> Int -> T -> G String
closed env d t = do
    (e, env') <- expr env d t
    skip <- wrongly env Forget
    foldM (\acc s -> (\c -> if t == I then "(" <> acc <> " + " <> c <> ")" else "(after " <> acc <> " " <> c <> ")") <$> consume env' (sty s) (sn s)) e (if skip then drop 1 (owned env') else owned env')

-- | An Int that uses it up.
consume :: Env -> T -> String -> G String
consume env t x = case t of
    I -> pure x
    B -> pure ("(B.length " <> x <> ")")
    File -> pick ["(close " <> x <> ")", "(" <> fins env t <> " " <> x <> ")"]
    V v | cls env v == AnySh -> pure ("(" <> fins env t <> " " <> x <> ")")
        | cls env v == AnyC -> (\s -> "(" <> sn s <> " " <> x <> ")") <$> pick [ s | s <- slots env, sty s == F [(False, t)] I ]
    -- This reads it, which finds what's been freed.
    D O "List" _ -> pick ["(count " <> x <> ")", "(count " <> x <> ")", "(dropB " <> x <> ")", "1"]
    D L c ts -> weighted $ [ (3, pure ("(dropB " <> x <> ")")) | droppable env t ] <> [ (3, pure ("(" <> fins env t <> " " <> x <> ")")) | shows' env t ]
        <> [ (6, do { y <- nm "z"; e <- consume env (D L f [u a]) y; pure ("(eat" <> n <> f <> " (\\" <> y <> ". " <> e <> ") " <> x <> ")") }) | Just (n, f, u) <- [held c], [a] <- [ts] ]
        <> [ (3, do { fs <- mapM (\u -> do { y <- nm "z"; e <- consume env u y; pure ("(\\" <> y <> ". " <> e <> ")") }) ts; pure ("(" <> unwords ((case c of { "List" -> "eat"; "Bx" -> "eatBx"; _ -> "eatDu" }) : fs <> [x]) <> ")") }) | isNothing (held c) ]
    _ | droppable env t -> pick (("(dropB " <> x <> ")") : [ "1" | not (linear env t) ])
    _ -> mzero

-- | An Int that looks at it.
viewInt :: Env -> T -> String -> G String
viewInt env t x = case t of
    I -> pure x
    B -> pure ("(B.length " <> x <> ")")
    File -> pick ["(look " <> x <> ")", "(" <> shs env t <> " " <> x <> ")"]
    V v | cls env v == AnySh -> pure ("(" <> shs env t <> " " <> x <> ")")
    D _ "List" [a] -> weighted [(2, pure ("(count " <> x <> ")")), (3, deeper "peekL" a)]
    D _ "Bx" [a] -> deeper "peek" a
    _ -> pure "1"
    where deeper f a = do { y <- nm "w"; e <- viewInt env a y; pure ("(" <> f <> " (\\" <> y <> ". " <> e <> ") " <> x <> ")") }

-- * Blocks, which use up all that's owned

type Block = [String]
ind :: Block -> Block
ind = map ("    " <>)

body :: Env -> Int -> T -> G Block
body env d t = weighted $ (5, finish) : if d <= 0 then [] else
    [ (7, do { v <- nm "v"; t' <- ty env 2; (e, env') <- expr env 3 t'; rest <- body (add [Slot v t' Own] env') (d - 1) t; pure (("let " <> v <> " = " <> pinned env t' e) : rest) })
    -- Uses up some of what's owned, and can only look at the rest.
    , (8, do
        v <- nm "v"; t' <- ty env 1; given <- mapM (\s -> (,) (sn s) <$> chance 30) (owned env)
        let takes = [ x | (x, True) <- given ]
            inner = env { stops = stops env && null takes, slots = [ if sst s == Own && linear env (sty s) && sn s `notElem` takes then s { sst = Vw } else s | s <- slots env ] }
        b <- body inner (d - 1) t'
        rest <- body (add [Slot v t' Own] (foldr gone env takes)) (d - 1) t
        pure (("let " <> v <> " =") : ind (ind b) <> rest))
    , (if t == I then 4 else 1, do { a <- nm "t"; rest <- body env { arenas = a : arenas env } (d - 1) t; pure (("@" <> a) : rest) })
    , (4, do { (c, env') <- expr env 1 I; x <- branch env' { stops = True }; y <- branch env'; pure (("case " <> c <> " <= 2 of") : ind (("True ->" : ind x) <> ("False ->" : ind y))) })
    , (9, do
        s <- pick [ s | s <- owned env, D L _ _ <- [sty s] ]
        matching "open" Own (gone (sn s) env) s)
    , (9, do
        again <- wrongly env Again
        s <- pick [ s | s <- slots env, D _ _ _ <- [sty s], sst s /= Loc, not (linear env (sty s)) || sst s == (if again then Gone else Vw) ]
        how <- if linear env (sty s) then pure "view" else pick ["view", "case"]
        matching how Vw env s)
    , (7, function True), (4, function False)
    , (if breaks env == Just Partial then 12 else 0, do
        g <- pick [ g | g <- globs env, length (gps g) > 1, not (fst (head (gps g))) ]
        ((_, p) : ps, r) <- instantiate env g Nothing
        guard (linear env p)
        (e, env') <- expr env 1 p
        h <- nm "h"
        rest <- body (add [Slot h (F ps r) Own, Slot h (F ps r) Own, Slot h (F ps r) Own] env') (d - 1) t
        pure (("let " <> h <> " = " <> gname g <> " " <> e) : rest))
    , (if breaks env == Just Order then 12 else 0, do
        s <- pick (owned env)
        n <- nm "n"; w <- nm "w"; z <- nm "z"
        e <- viewInt env (sty s) w
        c <- consume env (sty s) z
        rest <- body (gone (sn s) env) (d - 1) t
        pure (("let " <> n <> " = late " <> sn s <> " " <> sn s <> " (\\(view " <> w <> "). " <> e <> ") (\\" <> z <> ". " <> c <> ")") : rest))
    , (if breaks env == Just NotAny then 12 else 0, do
        -- Makes two of it.
        s <- pick (owned env)
        v <- nm "v"
        let two = D L "Du" [sty s, sty s]
        rest <- body (add [Slot v two Own] (gone (sn s) env)) (d - 1) t
        pure (("let " <> v <> " = " <> pinned env two ("(dup " <> sn s <> ")")) : rest))
    , (if breaks env == Just Leave then 30 else 0, do
        u <- pick [ u | D L c [x] <- [t], u <- case held c of { Just (_, _, f) -> [f x]; _ -> [x] } ]
        w <- pick [ w | D O "List" [w] <- [u] ]
        a <- nm "t"; v <- nm "v"
        (e, env') <- expr env 1 w
        rest <- body (add (replicate 6 (Slot v u Own)) env' { arenas = [a] }) 0 t
        pure (["@" <> a, "let " <> v <> " = Cons @" <> a <> " " <> e <> " Nil"] <> rest))
    , (if breaks env `elem` map Just [LetView, Capture] then 12 else 0, do
        -- Called when what it views has been used up.
        s <- pick (owned env)
        g <- nm "g"; a <- nm "a"; n <- nm "n"; m <- nm "n"
        e <- viewInt env (sty s) (sn s)
        c <- consume env (sty s) (sn s)
        rest <- body (gone (sn s) env) (d - 1) t
        pure ([ "let " <> (if breaks env == Just LetView then "view " else "") <> g <> " = \\" <> a <> ". " <> a <> " + " <> e
              , "let " <> n <> " = " <> c, "let " <> m <> " = " <> g <> " " <> n ] <> rest))
    , (if breaks env == Just Marks then 12 else 0, do
        -- What's given each of a list only views it, or uses it up when it's only viewed.
        (s, u) <- pick [ (s, u) | s <- slots env, sst s `elem` [Own, Vw], D _ "List" [u] <- [sty s], linear env u, linear env (sty s) ]
        g <- nm "g"; a <- nm "a"; n <- nm "n"
        let eats = sst s == Own
        e <- if eats then (\h -> h <> " " <> a) <$> pure (helper env (peeked u) (True, u) I) else consume env u a
        rest <- body (if eats then gone (sn s) env else env) (d - 1) t
        pure ([ "let " <> g <> " = \\" <> (if eats then "(view " <> a <> ")" else a) <> ". " <> e
              , "let " <> n <> " = " <> (if eats then "eat " else "peekL ") <> g <> " " <> sn s ] <> rest))
    , (if breaks env == Just Contain then 12 else 0, do
        -- Nothing uses it up, as if it needn't be.
        u <- ty env 1
        guard (linear env u)
        (e, env') <- expr env 2 u
        v <- nm "v"; n <- nm "n"
        c <- pick [ "(Bx " <> e <> ")", "(Cons " <> e <> " Nil)" ]
        rest <- body env' (d - 1) t
        pure ([ "let " <> v <> " = " <> c, "let " <> n <> " = " <> (if "(Bx" `isPrefixOf` c then "peek" else "peekL") <> " (\\_. 1) " <> v ] <> rest)) ]
    where
    peeked = \case { File -> "look x"; _ -> "1" }

    finish = do
        -- Some of it can go first, and what's left of that can't be used in the result.
        firsts <- filterM (const (chance 40)) (owned env)
        done <- mapM (\s -> (\n c -> "let " <> n <> " = " <> c) <$> nm "n" <*> consume env (sty s) (sn s)) firsts
        (done <>) <$> finishing (foldr (gone . sn) env firsts)
    finishing env0 = do
        (e, env') <- expr env0 3 t
        skip <- wrongly env Forget
        let left = if skip then drop 1 (owned env') else owned env'
        cs <- mapM (\s -> consume env' (sty s) (sn s)) left
        r <- nm "r"; ns <- mapM (const (nm "n")) cs
        early <- wrongly env Again
        let used = [ "let " <> n <> " = " <> c | (n, c) <- zip ns cs ]
        pure (if null cs then [e] else if early then used <> [e] else ("let " <> r <> " = " <> e) : used <> [r])

    branch env' = chance 3 >>= \c -> if c && stops env' then pure ["error \"stop\""] else do
        -- What this way through leaves is only looked at.
        lost <- wrongly env Branch
        one <- if lost && not (null (owned env')) then sn <$> pick (owned env') else pure ""
        body env' { slots = [ if sn s == one then s { sst = Vw } else s | s <- slots env' ] } (d - 1) t

    matching how st env' s = do
        let D k c ts = sty s
            ways = cons k c ts
        alts <- forM (zip [1 ..] ways) $ \(way, (n, fs)) -> do
            let env1 = env' { stops = stops env' || way < length ways }
            ps <- forM fs $ \f -> do
                nested <- chance 25
                wild <- wrongly env Wild
                case f of
                    _ | wild, linear env f, st == Own -> pure ("_", [])
                    D j c' us | nested, [(m, gs)] <- cons j c' us, j == k || st == Vw && j /= O -> do
                        ys <- mapM (const (nm "p")) gs
                        pure ("(" <> unwords (m : ys) <> ")", zipWith bind ys gs)
                    _ -> (\y -> (y, [bind y f])) <$> nm "p"
            b <- if n == "Nil" then branch env1 else branch (add (concatMap snd ps) env1)
            pure ((unwords (n : map fst ps) <> " ->") : ind b)
        pure ((how <> " " <> sn s <> " of") : ind (concat alts))
        where bind y f = Slot y f (if linear env f then st else Own)

    function local = do
        g <- nm "g"
        again <- chance 25
        ps <- if again then pure [(False, I)] else rnd 2 >>= \n -> replicateM (n + 1) (param env { tvs = tvs env } >>= \p -> pure (case p of { (True, D E _ us) -> (True, D L "List" (take 1 us)); _ -> p }))
        r <- weighted [(4, pure I), (1, ty env 1)]
        -- What's owned has to be used up by the end, so this can't view it.
        still <- wrongly env LetView
        env' <- if local && not still then pure env { slots = [ s | s <- slots env, not (linear env (sty s)) || sst s /= Own ] } else inside env local
        xs <- mapM (const (nm "a")) ps
        ws <- zipWithM (\p x -> pure (if fst p then "(view " <> x <> ")" else x)) ps xs
        let inner = add (zipWith (slot env) xs ps) env'
        b <- if again then (\e -> ["if " <> head xs <> " <= 0 then " <> e <> " else " <> g <> " (" <> head xs <> " - 1)"]) <$> closed inner 2 r
             else body inner (min 1 (d - 1)) r
        lam <- chance 50
        rest <- body (add [Slot g (F ps r) (if local then Loc else Own)] env) (d - 1) t
        pure (("let " <> (if local then "view " else "") <> (if lam then g <> " = \\" <> unwords ws <> "." else unwords (g : ws) <> " =")) : ind (ind b) <> rest)

-- * Programs

-- | Breaking one of these rules, or none.
decl :: [Rule] -> [Glob] -> String -> G (Glob, Maybe Rule, [String])
decl rules gs name = do
    n <- weighted [(4, pure 0), (4, pure 1), (1, pure 2)]
    vs0 <- mapM (\v -> (,) v <$> weighted [(1, pure Plain), (3, pure AnyC), (2, pure AnyDrop), (2, pure AnySh)]) (take n ["a", "b"])
    rule <- chance 55
    how <- pick rules
    let env0 = Env [] [] vs0 gs (if rule then Just how else Nothing) True
    k <- (+ 1) <$> rnd 3
    ps0 <- replicateM k (param env0)
    let leaving = pick [ D L c [x] | u <- I : [ V v | (v, Plain) <- vs0 ], (c, x) <- [("Wr (linear List)", u), ("Wr (linear Bx)", u), ("List", D O "List" [u])] ]
    r <- if breaks env0 == Just Leave then leaving else weighted [(2, pure I), (3, ty env0 2)]
    let vs  = [ v | v <- vs0, fst v `elem` concatMap vars (r : map snd ps0) ]
        env = env0 { tvs = vs }
    extra <- chance 25
    -- Something that might be a file can only be used up by what's given.
    ks <- forM [ v | (v, AnyC) <- vs ] $ \v -> (\l -> (l, F [(False, V v)] I)) <$> chance 60
    f <- (\l t -> (l, F [(False, I)] t)) <$> chance 60 <*> pure I
    let ps = ks <> [ f | extra ] <> ps0
    xs <- mapM (const (nm "x")) ps
    b <- body (add (zipWith (slot env) xs ps) env) 4 r
    guard (length (concat b) < 3000)
    pure (Glob name vs ps r, breaks env, helped name ((name <> " : " <> context vs <> params ps <> " -> " <> sh r) : (unwords (name : xs) <> " =") : ind b))

-- | A program that calls it, and uses up all that's left.
caller :: [Glob] -> Glob -> String -> G [String]
caller gs g name = do
    let env = Env [] [] [] gs Nothing True
    (ps, r) <- instantiate env g Nothing
    as <- forM ps $ \(v, t) -> case t of
        F fs u -> (\e -> (e, [], [])) <$> lambda env v fs u
        _ -> do
            t' <- case t of { D E c ts -> (\l -> D (if l || any (linear env) ts then L else O) c ts) <$> chance 60; _ -> pure t }
            x <- nm "v"; (e, _) <- expr env 3 t'
            pure (x, ["let " <> x <> " = " <> pinned env t' e], [ Slot x t' Own | v, linear env t' ])
    let left = concat [ s | (_, _, s) <- as ]
    cs <- mapM (\s -> consume env (sty s) (sn s)) left
    e <- consume env r "r"
    pure (helped name ([name <> " : () -> Int", name <> " () ="] <> ind (concat [ l | (_, l, _) <- as ] <> ["let r = " <> unwords (gname g : [ x | (x, _, _) <- as ])]
         <> [ "let n" <> show i <> " = " <> c | (i, c) <- zip [0 :: Int ..] cs ] <> [e])))

-- | Why the checker might refuse what breaks no rule. Types are made without saying which kind
-- they're of, so where nothing else says, they're ordinary, and can't have what's linear in them.
-- Nor might anything say what an instance is for. And what's made in an arena could be given back.
excused :: String -> Bool
excused e = any (`isInfixOf` e) ["what it's put in has to be too", "which is ambiguous", "freed when the block ends"] || ordinaryOutside
    where
    ordinaryOutside = or [ not (any (`isPrefixOf` t) ["linear ", "File"]) && "(linear " `isInfixOf` t | r <- tails e, why <- ["isn't used up, and it's linear: ", "so it has to be used up: "], Just t <- [stripPrefix why r] ]

gen :: Word64 -> G a -> (Maybe a, Word64)
gen s g = runState (runMaybeT g) s

main :: IO ()
main = do
    hSetBuffering stdout LineBuffering
    from : count : dir : more <- getArgs
    let rules = case [ r | r <- [minBound ..], show r `elem` more ] of { [] -> [minBound ..]; rs -> rs }
    lib <- prepare "import Collections.List (List(..)) qualified as L\nimport Core.Bytes qualified as B (length)\nimport Core.Int qualified as I (toDecimal)\nmain () = ()\n"
    outs <- newIORef M.empty; whys <- newIORef M.empty
    let tally ref k = modifyIORef' ref (M.insertWith (+) k (1 :: Int))
        check fs = quick lib (C8.pack (preamble <> unlines (concat fs) <> "main () = ()\n"))
    either (error . C8.unpack) (const (pure ())) (check [])
    forM_ [read from .. read from + read count - 1 :: Int] $ \seed -> timeout 30000000 $ do
        goods <- newIORef []
        let go s i mine fs
                | i >= (22 :: Int) = calls s (0 :: Int) mine fs
                | otherwise = case gen s (decl rules (mine <> mine <> base) ("f" <> show i)) of
                    (Nothing, s') -> tally outs "nothing made" >> go s' (i + 1) mine fs
                    (Just (g, rule, src), s') -> case check (fs <> [src]) of
                        Right _ -> tally outs "decls accepted" >> go s' (i + 1) (g : mine) (fs <> [src])
                        Left e -> do
                            tally outs "decls refused"
                            when (isNothing rule && not (excused (C8.unpack e))) $ do
                                tally outs "REFUSED"
                                putStrLn ("REFUSED seed " <> show seed <> " f" <> show i <> ": " <> C8.unpack e)
                                C8.writeFile (dir <> "/refused" <> show seed <> "-" <> show i <> ".l3") (C8.pack (preamble <> unlines (concat (fs <> [src])) <> "main () = ()\n"))
                            tally whys (take 60 (unwords (drop 3 (words (C8.unpack e)))))
                            when ("why" `elem` more) (putStrLn (unlines src <> C8.unpack e <> "\n"))
                            go s' (i + 1) mine fs
            calls s j mine fs
                | j >= 24 || null mine = when ("native" `elem` more) $ do
                    good <- readIORef goods
                    unless (null good) $ do
                      C8.writeFile (dir <> "/native" <> show seed <> ".expected") (C8.unlines (concat [ [n, "0"] | (_, _, n) <- good ]))
                      writeFile (dir <> "/native" <> show seed <> ".l3") $
                        "import Core.Allocator qualified as A (linearHeld)\nimport Core.Int qualified as I (toDecimal)\n" <> preamble
                        <> unlines (concat (fs <> [ src | (_, src, _) <- good ])) <> "main () =\n"
                        <> concat [ "    putLine (I.toDecimal (" <> m <> " ()))\n    putLine (I.toDecimal (A.linearHeld ()))\n" | (m, _, _) <- good ]
                | otherwise = let m = "m" <> show j in case gen s (pick mine >>= \g -> caller (mine <> base) g m) of
                    (Nothing, s') -> calls s' (j + 1) mine fs
                    (Just src, s') -> do
                        let whole = C8.pack ("import Core.Int qualified as I (toDecimal)\n" <> preamble <> unlines (concat (fs <> [src])) <> "main () = putLine (I.toDecimal (" <> m <> " ()))\n")
                        case quick lib whole of
                            Left _ -> tally outs "calls refused"
                            Right ck -> do
                              fine <- newIORef []
                              forM_ [mempty, allOptimisations] $ \o -> case compileChecked o ck of
                                Left e -> tally outs ("nocompile " <> take 60 (C8.unpack e))
                                Right prog -> run 100000 prog >>= \case
                                    Fine printed -> tally outs "fine" >> modifyIORef' fine (printed :)
                                    Stopped w -> tally outs ("stopped " <> take 20 w)
                                    Timeout -> tally outs "timeout"
                                    Fault w -> do
                                        tally outs "FAULT"
                                        putStrLn ("FAULT seed " <> show seed <> " call " <> show j <> (if null o then "" else " opt") <> ": " <> w)
                                        C8.writeFile (dir <> "/linear" <> show seed <> "-" <> show j <> ".l3") whole
                              readIORef fine >>= \case
                                [inlined, [n]]
                                    | inlined == [n] -> modifyIORef' goods (<> [(m, src, n)])
                                    | otherwise -> do
                                        putStrLn ("FAULT seed " <> show seed <> " call " <> show j <> ": inlining changes what it gives")
                                        C8.writeFile (dir <> "/linear" <> show seed <> "-" <> show j <> ".l3") whole
                                _ -> pure ()
                        calls s' (j + 1) mine fs
        go (fromIntegral seed * 0x9E3779B97F4A7C15 + 12345) 0 [] [] `catch` \e -> putStrLn ("CRASH seed " <> show seed <> " " <> show (e :: ErrorCall))
    readIORef outs >>= mapM_ (\(k, n) -> putStrLn (show n <> " " <> k)) . M.toList
    readIORef whys >>= mapM_ (\(k, n) -> putStrLn ("  " <> show n <> " " <> k)) . take 25 . sortOn (negate . snd) . M.toList

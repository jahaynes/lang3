{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- | Runs the compiler's ANF with every object's arena tracked, and every linear cell. Any
-- use of a freed object (matching on it, calling it, reading its bytes) is a fault, and so
-- is a linear cell that's left when the program ends, and a File that's dropped.
module Oracle (Outcome (..), run) where

import Core.Expression
import Core.Module (boolConstructor, startPoint)
import Transform.Anf
import TypeSystem.Types (MType (..))

import Control.Exception
import Control.Monad
import qualified Data.ByteString.Char8 as C8
import Data.ByteString (ByteString)
import qualified Data.ByteString as B
import Data.Foldable (toList)
import Data.IORef
import qualified Data.IntSet as IS
import qualified Data.Map.Lazy as M
import qualified Data.Set as S
import System.IO.Unsafe (unsafeInterleaveIO)
import System.IO

data Outcome = Fine [ByteString] | Fault String | Stopped String | Timeout deriving (Eq, Show)

data Stop = SFault String | SFail String | SFuel deriving Show
instance Exception Stop

data Loc = Static | Loc !Int   -- its arena
         | Cell !Int           -- a linear one, which is on its own
data V = VI !Int | VW !Word | VB Loc ByteString | VD ByteString Loc [V] | VF Loc (NFun0) (M.Map ByteString V) | VH ByteString
data NFun0 = NFun0 ByteString [ByteString] (NE)

run :: Int -> NModule (MType ByteString) ByteString -> IO Outcome
run fuel0 (NModule fs0) = do
    fuel <- newIORef fuel0; cur <- newIORef (0 :: Int); next <- newIORef (1 :: Int)
    deadA <- newIORef IS.empty; live <- newIORef IS.empty; cells <- newIORef (0 :: Int); out <- newIORef []
    let
      funs = M.fromList [ (n, (fvs, NFun0 n ps ((if "Core.Drop.drop" `B.isPrefixOf` n then finished else id) (strip b)))) | NFun n _ fvs ps b <- fs0 ]
      tick = do { k <- readIORef fuel; when (k <= 0) (throwIO SFuel); writeIORef fuel (k - 1) }
      new = do { a <- readIORef cur; alive "allocating" a; pure (Loc a) }
      alive what a = do { d <- readIORef deadA; when (a `IS.member` d) (throwIO (SFault (what <> " in a freed arena"))) }
      touch what = \case
          Static -> pure ()
          Loc a -> do
              da <- readIORef deadA
              when (a `IS.member` da) $ throwIO (SFault (what <> ": its arena was freed"))
          Cell c -> do
              cs <- readIORef live
              when (c `IS.notMember` cs) $ throwIO (SFault (what <> ": it was linear, and has been freed"))
      newCell = do { c <- readIORef cells; writeIORef cells (c + 1); modifyIORef' live (IS.insert c); pure (Cell c) }
      call tops (NFun0 n ps b) env args
          | length ps /= length args = throwIO (SFail ("arity " <> C8.unpack n))
          | otherwise = tick >> go tops (M.union (M.fromList (zip ps args)) env) b
      go tops env = \case
          Bad why -> throwIO (SFault why)
          A a -> pure (atom tops env a)
          L n e b -> do { v <- go tops env e; go tops (M.insert n v env) b }
          R bs b -> do
              ref <- newIORef M.empty
              final <- unsafeInterleaveIO (readIORef ref)
              vs <- forM bs (\(n, e) -> (,) n <$> do { let { env' = M.union (M.fromList [ (m, final M.! m) | (m, _) <- bs ]) env }; v <- go tops env' e; case (e, v) of { (C (Clo m _), VF _ f' c) | M.null m -> (\l -> VF l f' c) <$> new; _ -> pure v } })
              writeIORef ref (M.fromList vs)
              go tops (M.union (M.fromList vs) env) b
          C c -> comp tops env c
      comp tops env = \case
          Clo m f -> case M.lookup f funs of
              Just (_, fun) -> do { l <- if M.null m then pure Static else new; pure (VF l fun (M.map (\x -> look tops env x) m)) }
              Nothing -> throwIO (SFail "clo")
          Con lin c xs -> do { l <- if lin then newCell else new; pure (VD c l (map (atom tops env) xs)) }
          Bin op a b -> binop op (atom tops env a) (atom tops env b)
          App0 f xs -> do
              tick
              let xs' = map (atom tops env) xs
              case atom tops env f of
                  VF l fun e -> do { touch "calling" l; call tops fun e xs' }
                  VH h -> host h xs'
                  v | null xs -> pure v
                  _ -> throwIO (SFail "called a non-function")
          Case0 s alts -> do
              let v = atom tops env s
              pick v alts
              where
              pick _ [] = throwIO (SFail "no match")
              pick v ((p, e) : rest) = match p v >>= \case
                  Nothing -> pick v rest
                  Just (bs, opened) -> do
                      modifyIORef' live (`IS.difference` IS.fromList opened)
                      go tops (M.union (M.fromList bs) env) e
      -- What it binds, and the cells that it opens, which are freed once it's all matched.
      match p v = case p of
          PWild -> pure (Just ([], []))
          PVar x -> pure (Just ([(x, v)], []))
          PLitInt n | VI m <- v -> pure (if n == m then Just ([], []) else Nothing)
          PLitWord n | VW m <- v -> pure (if n == m then Just ([], []) else Nothing)
          PDataCon c ps -> con c ps v
          POpen c ps -> con c ps v >>= \r -> pure (case v of { VD _ (Cell k) _ -> (\(bs, os) -> (bs, k : os)) <$> r; _ -> r })
          _ -> pure Nothing
      con c ps = \case
          VD d l xs -> do
              touch "matching" l
              if c /= d || length ps /= length xs then pure Nothing else do
                  rs <- zipWithM match ps xs
                  pure (mconcat <$> sequence rs)
          _ -> throwIO (SFail "matched a non-constructor")
      bool b = pure (VD (boolConstructor b) Static [])
      binop op a b = case (a, b) of
          (VI x, VI y) -> arith VI x y
          (VW x, VW y) -> arith VW x y
          (VB l x, VB m y) -> touch "comparing" l >> touch "comparing" m >> cmp x y
          (VD c _ [], VD d _ []) -> cmp c d
          _ -> throwIO (SFail "operands")
          where
          arith :: Integral n => (n -> V) -> n -> n -> IO V
          arith k x y = case op of
              Plus -> pure (k (x + y)); Minus -> pure (k (x - y)); Times -> pure (k (x * y))
              Div | y == 0 -> throwIO (SFail "div") | otherwise -> pure (k (x `quot` y))
              _ -> cmp x y
          cmp :: Ord n => n -> n -> IO V
          cmp x y = case op of
              Equals -> bool (x == y); NotEquals -> bool (x /= y); Lt -> bool (x < y); LtEq -> bool (x <= y)
              Gt -> bool (x > y); GtEq -> bool (x >= y); _ -> throwIO (SFail "op")
      bytes s = (\l -> VB l s) <$> new
      unit = pure (VD "()" Static [])
      host h xs = case (h, xs) of
          ("Core.Word.toWord", [VI n]) -> pure (VW (fromIntegral n))
          ("Core.Word.toInt", [VW n]) -> pure (VI (fromIntegral n))
          ("Core.Error.fail", [VB l s]) -> touch "fail" l >> throwIO (SFail (C8.unpack s))
          ("Core.Bytes.append", [VB l a, VB m b]) -> touch "append" l >> touch "append" m >> bytes (a <> b)
          ("Core.Bytes.length", [VB l s]) -> touch "length" l >> pure (VI (B.length s))
          ("Core.Bytes.byteAt", [VB l s, VI k]) -> touch "byteAt" l >> maybe (throwIO (SFail "range")) (pure . VW . fromIntegral) (B.indexMaybe s k)
          ("Core.Bytes.copyRange", [VB l s, VI a, VI b])
              | 0 <= a, a <= b, b <= B.length s -> touch "copyRange" l >> bytes (B.take (b - a) (B.drop a s))
              | otherwise -> throwIO (SFail "range")
          ("Core.Allocator.arenaNew", _) -> do { k <- readIORef next; writeIORef next (k + 1); pure (VI k) }
          ("Core.Allocator.arenaEnter", [VI a]) -> do { alive "entering" a; old <- readIORef cur; writeIORef cur a; pure (VI old) }
          ("Core.Allocator.arenaLeave", [VI a]) -> writeIORef cur a >> unit
          ("Core.Allocator.arenaFree", [VI a]) -> do
              c <- readIORef cur
              when (c == a) $ throwIO (SFault "freed the arena in use")
              alive "freeing" a; modifyIORef' deadA (IS.insert a); unit
          ("Core.IO.putLine", [VB l s]) -> touch "putLine" l >> modifyIORef' out (s :) >> unit
          ("Core.IO.isEOF", _) -> bool True
          _ -> throwIO (SFail ("host " <> C8.unpack h))
      look tops env v = case M.lookup v env of
          Just x -> x
          Nothing -> case M.lookup v tops of
              Just x -> x
              Nothing -> VH v
      atom tops env = \case
          ACon _ c -> VD c Static []
          ATerm (LitInt n) -> VI n
          ATerm (LitWord n) -> VW n
          ATerm (LitString s) -> VB Static s
          ATerm (Var _ v) -> look tops env v
    -- Top-level values are made once, in the first allocator.
    tref <- newIORef M.empty
    lazyTops <- unsafeInterleaveIO (readIORef tref)
    ts <- forM [ (n, fvs, f) | (n, (fvs, f)) <- M.toList funs ] $ \(n, _, f@(NFun0 _ ps _)) ->
        if null ps && n /= startPoint
            then (,) n <$> unsafeInterleaveIO (do { old <- readIORef cur; writeIORef cur 0; v <- call lazyTops f M.empty []; writeIORef cur old; pure v })
            else pure (n, VF Static f M.empty)
    writeIORef tref (M.fromList ts)
    r <- try (case M.lookup startPoint funs of
                Just (_, f) -> call lazyTops f M.empty [] >>= evaluate >> pure ()
                Nothing -> throwIO (SFail "no start"))
    case r of
        Right () -> readIORef live >>= \cs -> if IS.null cs then Fine . reverse <$> readIORef out else pure (Fault ("never freed: " <> show (IS.size cs) <> " linear"))
        Left (SFault s) -> pure (Fault s)
        Left (SFail s) -> pure (Stopped s)
        Left SFuel -> pure Timeout

data NE = A (Atom () ByteString) | C CE | L ByteString NE NE | R [(ByteString, NE)] NE | Bad String
data CE = App0 (Atom () ByteString) [Atom () ByteString] | Clo (M.Map ByteString ByteString) ByteString | Con Bool ByteString [Atom () ByteString]
        | Case0 (Atom () ByteString) [(Pattern ByteString, NE)] | Bin Op (Atom () ByteString) (Atom () ByteString)

-- | What drop does, which can't be to open a File: that has to be closed.
finished :: NE -> NE
finished = \case
    L v e b -> L v (finished e) (finished b)
    C (Case0 s as) -> C (Case0 s [ (p, case p of { POpen "Main.File" _ -> Bad "dropped: a File"; _ -> finished e }) | (p, e) <- as ])
    e -> e

strip :: NExpr (MType ByteString) ByteString -> NE
strip = \case
    AExpr a -> A (at a)
    NTerminate a -> A (at a)
    NLet _ n e b -> L n (strip e) (strip b)
    NLetRec bs b -> R [ (n, strip e) | (_, n, e) <- bs ] (strip b)
    CExpr c -> C $ case c of
        CApp _ f xs -> App0 (at f) (map at xs)
        CMkClo _ m f -> Clo m f
        CDataCon t n xs -> Con (isLinear t) n (map at (toList xs))
        CCase _ s as -> Case0 (at s) [ (p, strip e) | (p, e) <- as ]
        CBinOp _ op a b -> Bin op (at a) (at b)
    where
    isLinear = \case
        MTyApp f _ -> isLinear f
        MTyArr _ r -> isLinear r
        MTyCon c   -> "linear " `B.isPrefixOf` c

    at :: Atom t ByteString -> Atom () ByteString
    at = \case
        ACon _ c -> ACon () c
        ATerm (Var _ v) -> ATerm (Var () v)
        ATerm (LitInt n) -> ATerm (LitInt n)
        ATerm (LitWord n) -> ATerm (LitWord n)
        ATerm (LitString s) -> ATerm (LitString s)

module Interpret.Core ( runCore
                      ) where

import Core.Expression  (Expr (..), Term (..), shortCircuitsOn, takesArguments)
import Core.Module      (Fun (..), Module (..), entryPoint, unitConstructor)
import Interpret.Common
import Interpret.Eval   (topLevelValue)
import Interpret.Host   (hostEnv)
import TypeSystem.Types (DataDefn (..), DCon (..), renderName)

import           Data.Map.Lazy           (Map)
import qualified Data.Map.Lazy as M
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

-- | The program's result, which is 0 if main gives (), as the program's start
-- does.
runCore :: (Ord s, IsString s, ByteSequence s, Show s) => Module (Expr t s) s -> Eval s (Value s)
runCore md =
    exitCode <$> (reference globals mempty entryPoint >>= \case
        f@VFun{} -> applyExact f [VData unitConstructor []]
        v        -> pure v)
    where
    exitCode = \case
        VData c [] | c == unitConstructor -> VInt 0
        v                                 -> v

    globals = M.map pure (hostEnv (getForeigns md))
              <> M.fromList [ (n, global n e) | Fun n e <- getFunDefns md ]

    -- Shared, so each is evaluated once.
    global n e
        | takesArguments e = eval arities globals mempty e
        | otherwise        = topLevelValue n (eval arities globals mempty e)

    arities = M.fromList [ (c, length ts)
                         | DataDefn _ _ cs <- getDataDefns md
                         , DCon c ts       <- cs ]

-- | A top-level value is evaluated when it's used, as in compiled code.
reference :: (Ord s, IsString s, Show s) => Map s (Eval s (Value s)) -> Env s -> s -> Eval s (Value s)
reference globals env v = maybe (M.findWithDefault (lookupVar env v) v globals) pure (M.lookup v env)

eval :: (Ord s, IsString s, Show s)
     => Map s Int
     -> Map s (Eval s (Value s))
     -> Env s
     -> Expr t s
     -> Eval s (Value s)
eval arities globals = go

    where
    go env = \case

        Term (Var _ v)     -> reference globals env v
        Term (LitInt n)    -> pure (VInt n)
        Term (LitWord n)   -> pure (VWord n)
        Term (LitString s) -> pure (VBytes s)

        App _ f xs -> do
            f'  <- go env f
            xs' <- traverse (go env) xs
            applyPartial f' xs'

        Lam _ [] body ->
            go env body

        Lam _ ps body ->
            pure . VFun (length ps) $ \args ->
                go (M.union (M.fromList (zip ps args)) env) body

        Let bs body -> do
            env' <- bindRec env [ (n, \e -> go e x) | (_, n, x) <- bs ]
            go env' body

        DataCon _ c xs -> do
            xs' <- traverse (go env) xs
            let have = length xs'
            case M.lookup c arities of
                Just n | have < n ->
                    pure . VFun (n - have) $ \rest -> pure (VData c (xs' <> rest))
                Just n | have > n ->
                    failWith [i|constructor #{renderName c} takes #{n} fields, given #{have}|]
                _ ->
                    pure (VData c xs')

        Case _ scrut alts -> do
            v           <- go env scrut
            (env', body) <- firstMatch env v alts
            go env' body

        BinOp _ op a b | Just stop <- shortCircuitsOn op -> do
            a' <- asBool =<< go env a
            if a' == stop then pure (vBool stop) else go env b

        BinOp _ op a b -> do
            a' <- go env a
            b' <- go env b
            evalOp op a' b'

applyPartial :: (IsString s, Show s) => Value s -> [Value s] -> Eval s (Value s)
applyPartial f []   = pure f
applyPartial f args =
    case f of
        VFun n k | length args < n ->
            pure . VFun (n - length args) $ \rest -> k (args <> rest)
        _ ->
            applyExact f args

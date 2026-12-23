module Interpret.Anf ( runAnf
                     ) where

import Core.Expression  (Term (..))
import Core.Module      (TypeSig, startPoint)
import Interpret.Common
import Interpret.Eval   (topLevelValue)
import Interpret.Host   (hostEnv)
import Transform.Anf    (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types (renderName)

import           Data.Map.Lazy           (Map)
import qualified Data.Map.Lazy as M
import qualified Data.Set as S
import           Data.Foldable           (toList)
import           Data.List               (intercalate)
import           Data.String             (IsString)
import           Data.String.Interpolate (i)

runAnf :: (Ord s, IsString s, ByteSequence s, Show s) => [TypeSig s] -> NModule t s -> Eval s (Value s)
runAnf foreigns (NModule fs) =
    case M.lookup startPoint (defined funs) of
        Nothing -> failWith "no start"
        Just f  -> call funs f M.empty []
    where
    funs = Funs (M.fromList [ (n, f) | f@(NFun n _ _ _ _) <- fs ]) (hostEnv foreigns) topValues

    -- Shared, so each is evaluated once.
    topValues = M.fromList [ (n, topLevelValue n (call funs f M.empty [])) | f@(NFun n _ fvs [] _) <- fs, S.null fvs, n /= startPoint ]

data Funs t s =
    Funs { defined :: !(Map s (NFun t s))
         , hosted  :: !(Env s)
         , values  :: Map s (Eval s (Value s))
         }

call :: (Ord s, IsString s, Show s)
     => Funs t s -> NFun t s -> Env s -> [Value s] -> Eval s (Value s)
call funs (NFun n _ fvs ps body) captured args

    | M.keysSet captured /= fvs =
        failWith [i|#{renderName n} captures {#{names fvs}}, given {#{names (M.keysSet captured)}}|]

    | length args /= length ps =
        failWith [i|#{renderName n} takes #{length ps} arguments, given #{length args}|]

    | otherwise =
        evalN funs (M.union (M.fromList (zip ps args)) captured) body

    where
    names = intercalate ", " . map renderName . S.toList

evalN :: (Ord s, IsString s, Show s)
      => Funs t s -> Env s -> NExpr t s -> Eval s (Value s)
evalN funs = go

    where
    go env = \case

        AExpr a -> atom funs env a

        CExpr c -> evalC funs env c

        NLet _ n e body -> do
            v <- go env e
            -- Not forced: it could be a recursive value that's being defined.
            go (M.insert n v env) body

        NLetRec bs body -> do
            env' <- bindRec env [ (n, \e -> go e x) | (_, n, x) <- bs ]
            go env' body

        NTerminate a -> atom funs env a

evalC :: (Ord s, IsString s, Show s)
      => Funs t s -> Env s -> CExpr t s -> Eval s (Value s)
evalC funs env = \case

    CApp _ (ATerm (Var _ f)) [] | Just _ <- global f, Just v <- M.lookup f (values funs) ->
        v

    CApp _ (ATerm (Var _ f)) xs | Just fun <- global f -> do
        xs' <- traverse (atom funs env) xs
        call funs fun M.empty xs'

    CApp _ f xs -> do
        f'  <- atom funs env f
        xs' <- traverse (atom funs env) xs
        applyExact f' xs'

    CMkClo _ captures f ->
        case M.lookup f (defined funs) of
            Nothing  -> failWith [i|mkclo of unknown function #{renderName f}|]
            Just fun -> do
                captured <- traverse (lookupVar env) captures
                pure (closure funs fun captured)

    CDataCon _ c xs ->
        VData c . toList <$> traverse (atom funs env) xs

    CCase _ scrut alts -> do
        v            <- atom funs env scrut
        (env', body) <- firstMatch env v alts
        evalN funs env' body

    CBinOp _ op a b -> do
        a' <- atom funs env a
        b' <- atom funs env b
        evalOp op a' b'

    where
    global f
        | M.member f env = Nothing
        | otherwise      = M.lookup f (defined funs)

atom :: (Ord s, IsString s, Show s)
     => Funs t s -> Env s -> Atom t s -> Eval s (Value s)
atom funs env = \case

    ACon _ c -> pure (VData c [])

    ATerm t -> term funs env t

term :: (Ord s, IsString s, Show s)
     => Funs t s -> Env s -> Term t s -> Eval s (Value s)
term funs env = \case

    LitInt n    -> pure (VInt n)
    LitWord n   -> pure (VWord n)
    LitString s -> pure (VBytes s)

    Var _ v
        | Just x <- M.lookup v env -> pure x
        | Just fun@(NFun _ _ fvs ps _) <- M.lookup v (defined funs) ->
            case () of
                _ | not (S.null fvs) ->
                      failWith [i|closure code #{renderName v} referenced without mkclo|]
                  | null ps   -> M.findWithDefault (call funs fun M.empty []) v (values funs)
                  | otherwise -> pure (closure funs fun M.empty)
        | Just x <- M.lookup v (hosted funs) -> pure x
        | otherwise ->
            failWith [i|unbound variable #{renderName v}|]

closure :: (Ord s, IsString s, Show s)
        => Funs t s -> NFun t s -> Env s -> Value s
closure funs fun@(NFun _ _ _ ps _) captured =
    VFun (length ps) (call funs fun captured)

module Transform.Anf ( Atom (..)
                     , CExpr (..)
                     , NExpr (..)
                     , NFun (..)
                     , NModule (..)
                     , anf
                     ) where

import Core.Expression (Op, Pattern (..), Term (..), patternVars, shortCircuitsOn)
import Core.Module     (boolConstructor)
import Transform.Hoist (HExpr (..), HFun (..), HModule (..))
import Transform.Names (anfTemp, renamed, withRenames)

import           Control.Monad.Trans.RWS.Strict (RWST, ask, evalRWST, get, gets, local, modify, put)
import           Data.List.NonEmpty             (NonEmpty (..))
import           Data.Map.Strict                (Map)
import qualified Data.Map.Strict as M
import           Data.Set                       (Set)
import qualified Data.Set as S
import           Data.String                    (IsString)

newtype NModule t s =
    NModule [NFun t s]
        deriving Show

data NFun t s =
    NFun !s !t !(Set s) ![s] !(NExpr t s)
        deriving (Eq, Show)

data Atom t s
    = ATerm !(Term t s)
    | ACon !t !s
        deriving (Eq, Show)

data NExpr t s
    = AExpr !(Atom t s)
    | CExpr !(CExpr t s)
    | NLet !t !s !(NExpr t s) !(NExpr t s)
    | NLetRec ![(t, s, NExpr t s)] !(NExpr t s)
    | NTerminate !(Atom t s)
        deriving (Eq, Show)

data CExpr t s
    = CApp !t !(Atom t s) ![Atom t s]
    | CMkClo !t !(Map s s) !s
    | CDataCon !t !s !(NonEmpty (Atom t s))
    | CCase !t !(Atom t s) ![(Pattern s, NExpr t s)]
    | CBinOp !t !Op !(Atom t s) !(Atom t s)
        deriving (Eq, Show)

data NState s =
    NState { _counter :: !Int
           , used     :: !(Set s)
           }

type Anf s m a =
    RWST (Map s s) () (NState s) m a

anf :: (Monad m, Ord s, IsString s) => HModule t s -> m (NModule t s)
anf (HModule fs) =
    NModule . fst <$> evalRWST (traverse (nFun globals) fs) M.empty (NState 0 S.empty)
    where
    globals = S.fromList [n | HFun n _ _ _ _ <- fs]

nFun :: (Monad m, Ord s, IsString s)
     => Set s -> HFun t s -> Anf s m (NFun t s)
nFun globals (HFun n t fvs vs expr) = do
    put $ NState 0 (S.unions [globals, fvs, S.fromList vs])
    NFun n t fvs vs <$> normalise expr

normalise :: (Monad m, Ord s, IsString s) => HExpr t s -> Anf s m (NExpr t s)
normalise expr = asAnfExpr expr (pure . valueExpr)

asAnfExpr :: (Monad m, Ord s, IsString s)
          => HExpr t s
          -> (Value t s -> Anf s m (NExpr t s))
          -> Anf s m (NExpr t s)
asAnfExpr expr k =

    case expr of

        HTerm (Var ty v) -> do
            v' <- renamed v
            k (Atomic . ATerm $ Var ty v')

        HTerm t ->
            k (Atomic (ATerm t))

        HApp ty f xs ->
            asAtomicExpr f $ \f' ->
                asAtomicExprs xs $ \xs' ->
                    k (Complex $ CApp ty f' xs')

        HMkClo ty fvs f -> do
            env <- M.fromList <$> traverse (\v -> (,) v <$> renamed v) (S.toList fvs)
            k (Complex $ CMkClo ty env f)

        HLet bs body -> do
            outer <- ask
            let k' v = local (const outer) (k v)
            asLet bs body k'

        HDataCon ty c [] ->
            k (Atomic (ACon ty c))

        HDataCon ty c (x:xs) ->
            asAtomicExpr x $ \x' ->
                asAtomicExprs xs $ \xs' ->
                    k (Complex $ CDataCon ty c (x' :| xs'))

        HCase ty scrut alts ->
            asAtomicExpr scrut $ \scrut' -> do
                alts' <- traverse nAlt alts
                k (Complex $ CCase ty scrut' alts')

        HBinOp ty op a b | Just stop <- shortCircuitsOn op ->
            asAnfExpr (HCase ty a [ (PDataCon (boolConstructor v) [], if v == stop then HDataCon ty (boolConstructor v) [] else b)
                                  | v <- [True, False] ]) k

        HBinOp ty op a b ->
            asAtomicExpr a $ \a' ->
                asAtomicExpr b $ \b' ->
                    k (Complex $ CBinOp ty op a' b')


nAlt :: (Monad m, Ord s, IsString s)
     => (Pattern s, HExpr t s)
     -> Anf s m (Pattern s, NExpr t s)
nAlt (pat, body) = do
    let vs = patternVars pat
    vs' <- traverse bind vs
    let rs = zip vs vs'
    withRenames rs $
        (,) (renamePattern (M.fromList rs) pat) <$> normalise body

renamePattern :: Ord s => Map s s -> Pattern s -> Pattern s
renamePattern rs = go
    where
    go = \case
        PVar v        -> PVar (M.findWithDefault v v rs)
        PDataCon c ps -> PDataCon c (map go ps)
        POpen c ps    -> POpen c (map go ps)
        PView c ps    -> PView c (map go ps)
        p             -> p

asLet :: (Monad m, Ord s, IsString s)
      => [(t, s, HExpr t s)]
      -> HExpr t s
      -> (Value t s -> Anf s m (NExpr t s))
      -> Anf s m (NExpr t s)
asLet bs body k

    | any (\(_, _, b) -> any (`mentionedIn` b) names) bs = do
        names' <- traverse bind names
        withRenames (zip names names') $ do
            bs' <- traverse (\((t, _, b), n') -> (,,) t n' <$> normalise b)
                            (zip bs names')
            NLetRec bs' <$> asAnfExpr body k

    | otherwise =
        nonRec bs []

    where
    names = [n | (_, n, _) <- bs]

    nonRec [] rs =
        withRenames rs (asAnfExpr body k)
    nonRec ((t, n, b) : rest) rs =
        asAnfExpr b $ \v -> do
            n' <- bind n
            NLet t n' (valueExpr v) <$> nonRec rest ((n, n') : rs)

asAtomicExpr :: (Monad m, Ord s, IsString s)
             => HExpr t s
             -> (Atom t s -> Anf s m (NExpr t s))
             -> Anf s m (NExpr t s)
asAtomicExpr expr k =
    asAnfExpr expr $ \case
        Atomic a  -> k a
        Complex c -> do
            s <- fresh
            let ty = cType c
            NLet ty s (CExpr c) <$> k (ATerm (Var ty s))

asAtomicExprs :: (Monad m, Ord s, IsString s)
              => [HExpr t s]
              -> ([Atom t s] -> Anf s m (NExpr t s))
              -> Anf s m (NExpr t s)
asAtomicExprs [] k = k []
asAtomicExprs (e:es) k =
    asAtomicExpr e $ \e' ->
        asAtomicExprs es $ \es' ->
            k (e':es')

bind :: (Monad m, Ord s, IsString s) => s -> Anf s m s
bind n = do
    taken <- gets (S.member n . used)
    if taken
        then fresh
        else n <$ modify (\st -> st { used = S.insert n (used st) })

fresh :: (Monad m, Ord s, IsString s) => Anf s m s
fresh = do
    NState n u <- get
    let s = anfTemp n
    put $ NState (n + 1) (S.insert s u)
    pure s

data Value t s
    = Atomic  !(Atom t s)
    | Complex !(CExpr t s)

valueExpr :: Value t s -> NExpr t s
valueExpr = \case
    Atomic a  -> AExpr a
    Complex c -> CExpr c

cType :: CExpr t s -> t
cType = \case
    CApp t _ _     -> t
    CMkClo t _ _   -> t
    CDataCon t _ _ -> t
    CCase t _ _    -> t
    CBinOp t _ _ _ -> t

mentionedIn :: Ord s => s -> HExpr t s -> Bool
mentionedIn a = go

    where
    go = \case
        HTerm (Var _ v) -> v == a
        HTerm _         -> False
        HApp _ f xs     -> any go (f : xs)
        HMkClo _ fvs _  -> a `S.member` fvs
        HLet bs body    -> a `notElem` [n | (_, n, _) <- bs]
                        && (any (\(_, _, b) -> go b) bs || go body)
        HDataCon _ _ xs -> any go xs
        HCase _ s alts  -> go s || any (\(p, b) -> a `notElem` patternVars p && go b) alts
        HBinOp _ _ x y  -> go x || go y

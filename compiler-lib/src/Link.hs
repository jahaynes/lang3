module Link ( link
            , linkBy
            , reachable
            , reachableFrom
            , references
            ) where

import Core.Expression  (Term (..), patternVars)
import Core.Module      (entryPoint)
import Transform.Anf    (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types (renderName)

import           Control.Monad           (foldM)
import qualified Data.Map.Strict as M
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

-- | Given the foreign functions, which the host defines.
link :: (Eq t, Ord s, Show s, IsString s) => Set s -> [NModule t s] -> Either s (NModule t s)
link foreigns ms = do
    funs <- linkBy funName [ fs | NModule fs <- ms ]
    let defined = S.fromList (map funName funs)
        known   = defined <> foreigns
    case [ (f, r) | f <- funs, r <- S.toList (references f), r `S.notMember` known ] of
        (f, r) : _ -> Left $ fromString [iii|#{renderName r}, used by #{renderName (funName f)}, is not defined|]
        []
            | entryPoint `S.member` defined -> pure (NModule funs)
            | otherwise -> Left $ fromString [iii|#{renderName (entryPoint :: String)} is not defined|]

linkBy :: (Eq a, Ord s, Show s, IsString s) => (a -> s) -> [[a]] -> Either s [a]
linkBy name = fmap (reverse . snd) . foldM add (M.empty, []) . concat
    where
    add (seen, acc) x =
        case M.lookup (name x) seen of
            Nothing -> pure (M.insert (name x) x seen, x : acc)
            Just x'
                | x == x'   -> pure (seen, acc)
                | otherwise -> Left $ fromString
                                   [iii|Internal error: two different definitions of #{renderName (name x)}|]

-- | The functions a program can use, starting from this one.
reachable :: Ord s => s -> [NFun t s] -> [NFun t s]
reachable root = reachableFrom [root]

reachableFrom :: Ord s => [s] -> [NFun t s] -> [NFun t s]
reachableFrom roots fs = filter ((`S.member` go S.empty roots) . funName) fs
    where
    uses = M.fromList [ (funName f, references f) | f <- fs ]

    go seen = \case
        []     -> seen
        n : ns
            | n `S.member` seen -> go seen ns
            | otherwise         -> go (S.insert n seen) (foldMap S.toList (M.lookup n uses) <> ns)

funName :: NFun t s -> s
funName (NFun n _ _ _ _) = n

references :: Ord s => NFun t s -> Set s
references (NFun _ _ fvs ps body) = go (fvs <> S.fromList ps) body
    where
    go bound = \case
        AExpr a         -> atom bound a
        CExpr c         -> cexpr bound c
        NLet _ n rhs b  -> go bound rhs <> go (S.insert n bound) b
        NLetRec bs b    ->
            let bound' = bound <> S.fromList [ n | (_, n, _) <- bs ]
            in foldMap (\(_, _, e) -> go bound' e) bs <> go bound' b
        NTerminate a    -> atom bound a

    cexpr bound = \case
        CApp _ f xs     -> foldMap (atom bound) (f : xs)
        CMkClo _ env f  -> S.insert f (foldMap (\v -> atom bound (ATerm (Var () v))) (M.elems env))
        CDataCon _ _ xs -> foldMap (atom bound) xs
        CCase _ s alts  -> atom bound s
                        <> foldMap (\(p, e) -> go (bound <> S.fromList (patternVars p)) e) alts
        CBinOp _ _ a b  -> atom bound a <> atom bound b

    atom :: Ord s => Set s -> Atom t s -> Set s
    atom bound = \case
        ATerm (Var _ v) | v `S.notMember` bound -> S.singleton v
        _                                       -> mempty

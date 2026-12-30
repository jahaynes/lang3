module TypeSystem.RecursiveValues ( checkRecursiveValues ) where

import Core.Expression  (Expr (..))
import Core.FreeVars    (freeVars)
import Core.Position    (Located (..), Pos)
import TypeSystem.Types (renderName)

import           Data.Foldable           (for_)
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

-- | Rejects a let that uses the value it's defining, unless it's written as a
-- function: let f x = .., or let f = \x. ..
--
-- Nothing in a function is evaluated until it's called, so by then it's been
-- defined. These aren't so sure of that, and are errors:
--
--     let xs = Cons 1 xs
--     let f = g (\y. f y)
--     let f = (let fs = Cons f Nil in \n. .. fs ..)
--
-- It's what's proved in proofs/core: HasTy.lam and HasTy.group.
checkRecursiveValues :: (IsString s, Ord s, Show s) => Expr Pos s -> Either (Located s) ()
checkRecursiveValues expr =
    for_ (letBindings expr) $ \(pos, n, e) ->
        if isLambda e || n `S.notMember` freeVars e
            then Right ()
            else Left . Located (Just pos) $ fromString [iii|
                     #{renderName n} is defined in terms of itself,
                     so it has to be written as a function: let f x = ..
                 |]
    where
    isLambda = \case
        Lam{} -> True
        _     -> False

letBindings :: Expr t s -> [(t, s, Expr t s)]
letBindings = \case
    Term _         -> []
    App _ f xs     -> concatMap letBindings (f : xs)
    Lam _ _ b      -> letBindings b
    Let bs b       -> concat [ x : letBindings e | x@(_, _, e) <- bs ] <> letBindings b
    DataCon _ _ xs -> concatMap letBindings xs
    Case _ s alts  -> letBindings s <> concatMap (letBindings . snd) alts
    BinOp _ _ a b  -> letBindings a <> letBindings b

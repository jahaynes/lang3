module TypeSystem.RecursiveValues ( checkRecursiveValues ) where

import Core.Expression  (Expr (..), Term (..), patternVars)
import Core.FreeVars    (freeVars)
import Core.Position    (Located (..), Pos)
import TypeSystem.Class (TypeOf (..))
import TypeSystem.Types (Type (..), renderName)

import           Data.Foldable           (for_)
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String             (IsString, fromString)
import           Data.String.Interpolate (iii)

-- | Rejects a let that uses the value it's defining before there is one.
--
-- A let that isn't a function, and refers to itself, is allocated before its
-- fields are evaluated, so that they can refer to it. Until they're written
-- all it has is an address, which can be stored, but not looked inside:
--
--     let xs = Cons 1 (Cons 2 xs)   is a cyclic list
--     let xs = Cons 1 (tail xs)     would read xs's tail to find xs's tail
--
-- Whether a function looks inside its argument, or calls one that does, isn't
-- known here, so it can't be given the value, or anything that has it.
--
-- A function that's defined in terms of itself is left alone: one that's
-- called too early stops the program.
--
-- This is given a definition before and after inference, which keeps its
-- shape: one has the positions, and the other the types.
checkRecursiveValues :: (IsString s, Ord s, Show s) => Expr Pos s -> Expr (Type s) s -> Either (Located s) ()
checkRecursiveValues untyped typed =
    for_ (zip (letBindings untyped) (letBindings typed)) $ \((pos, _, _), (_, n, e)) ->
        if isFunction (typeOf e) || n `S.notMember` freeVars e || builds (S.singleton n) e
            then Right ()
            else Left . Located (Just pos) $ fromString [iii|
                     #{renderName n} is defined in terms of itself, but isn't a function,
                     so it has to be a constructor that only stores #{renderName n}:
                     it can't be matched on, or given to a function, until it's defined
                 |]
    where
    isFunction = \case
        TyArr{} -> True
        _       -> False

letBindings :: Expr t s -> [(t, s, Expr t s)]
letBindings = \case
    Term _         -> []
    App _ f xs     -> concatMap letBindings (f : xs)
    Lam _ _ b      -> letBindings b
    Let bs b       -> concat [ x : letBindings e | x@(_, _, e) <- bs ] <> letBindings b
    DataCon _ _ xs -> concatMap letBindings xs
    Case _ s alts  -> letBindings s <> concatMap (letBindings . snd) alts
    BinOp _ _ a b  -> letBindings a <> letBindings b

-- | Whether it's a constructor, evaluating whose fields only stores these
-- names.
builds :: Ord s => Set s -> Expr t s -> Bool
builds names = \case
    DataCon _ _ xs              -> all (stores names) xs
    App _ (DataCon _ _ xs) ys   -> all (stores names) (xs <> ys)
    Let bs b                    -> storesIn names bs (`builds` b)
    _                           -> False

-- | Whether evaluating it does no more with these names than store them.
stores :: Ord s => Set s -> Expr t s -> Bool
stores names e
    | S.disjoint names (freeVars e) = True
    | otherwise = case e of
        Term (Var _ _) -> True
        Lam {}         -> True
        Let bs b       -> storesIn names bs (`stores` b)
        Case _ s alts  -> S.disjoint names (freeVars s)
                       && and [ stores (names S.\\ S.fromList (patternVars p)) b | (p, b) <- alts ]
        _              -> builds names e

-- | A variable bound to something that has one of the names is as good as one.
storesIn :: Ord s => Set s -> [(t, s, Expr t s)] -> (Set s -> Bool) -> Bool
storesIn names bs body = all (stores outer) es && body inner
    where
    bound = S.fromList [ n | (_, n, _) <- bs ]
    es    = [ e | (_, _, e) <- bs ]
    outer = names S.\\ bound

    inner | all (S.disjoint outer . freeVars) es = outer
          | otherwise                            = outer <> bound

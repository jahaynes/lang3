module Optimisation.Unwrap ( Wrappers
                           , unwrap
                           , wrappers
                           ) where

import Core.Expression   (Expr (..), Pattern (..), Term (..), takesArguments)
import Core.Module       (Fun (..), Module (..))
import Transform.Names   (unwrapped)
import TypeSystem.Common (mapExprType)
import TypeSystem.Types  (DCon (..), DataDefn (..), MType (..), Type (..), linearName)

import           Data.Graph      (SCC (..), stronglyConnComp)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Set        (Set)
import qualified Data.Set as S
import           Data.String     (IsString)

-- | The newtypes, which need no memory of their own: newtype Money = Money Int is an Int once
-- it's been checked.
data Wrappers s =
    Wrappers { wrapperTypes :: !(Map s ([s], Type s))
               -- ^ each one's variables and field, by the names of both of its kinds
             , wrapperCons  :: !(Set s)
             }

-- | Given the names of a whole program's newtypes, and its data types, so that every module
-- agrees on them.
--
-- One that's made from itself is left as it is, however far round that goes, as its type
-- without the wrapper would never end: newtype Rec = Rec (List Rec).
wrappers :: (IsString s, Ord s, Show s) => Set s -> [DataDefn s] -> Wrappers s
wrappers newtypes datas = Wrappers
    { wrapperTypes = M.fromList [ (n, (vs, f)) | (t, vs, _, f) <- unwrappable, n <- [t, linearName t] ]
    , wrapperCons  = S.fromList [ c | (_, _, c, _) <- unwrappable ] }
    where
    unwrappable = [ w | AcyclicSCC w <- stronglyConnComp [ (w, t, S.toList (mentions f)) | w@(t, _, _, f) <- single ] ]

    single = [ (t, vs, c, f) | DataDefn t vs [DCon c [f]] <- datas, t `S.member` newtypes ]

    mentions = \case
        TyCon c      -> S.singleton c
        TyKind _ c   -> S.singleton c
        TyApp f x    -> mentions f <> mentions x
        TyArr ps _ r -> foldMap mentions (r : ps)
        TyView t     -> mentions t
        _            -> S.empty

-- | Takes the wrappers off, in what's made and matched, and in every type, as those say how
-- values are compared: a Money's has to be Int, and a UserId's Bytes.
--
-- It's after checking, so a wrapper is still a type of its own, linear if it's declared so. An
-- open of one frees nothing, as there's no cell. Programs are strict, so taking one off
-- can't change what's evaluated.
--
-- It takes a saturated module (see 'Transform.EtaSaturate'), and gives one: every constructor
-- has its field.
unwrap :: (IsString s, Ord s, Show s) => Wrappers s -> Module (Expr (MType s) s) s -> Module (Expr (MType s) s) s
unwrap ws md = md { getFunDefns = map fun (getFunDefns md) }
    where
    -- A top-level value stays one, even if there's a function in it: it's evaluated once, and
    -- isn't given that function's arguments.
    fun (Fun n e)
        | takesArguments e' && not (takesArguments e), Lam t _ _ <- e' = Fun n (Let [(t, unwrapped, e')] (Term (Var t unwrapped)))
        | otherwise                                                   = Fun n e'
        where
        e' = expr (mapExprType (unwrapType ws) e)

    expr = \case
        Term t         -> Term t
        App t f xs     -> App t (expr f) (map expr xs)
        Lam t vs b     -> Lam t vs (expr b)
        Let bs b       -> Let [ (t, n, expr e) | (t, n, e) <- bs ] (expr b)
        DataCon t c xs -> case xs of
            [x] | c `S.member` wrapperCons ws -> expr x
            _                                 -> DataCon t c (map expr xs)
        Case t e alts  -> Case t (expr e) [ (pattern p, expr b) | (p, b) <- alts ]
        BinOp t op a b -> BinOp t op (expr a) (expr b)

    pattern = \case
        PDataCon c ps -> matching PDataCon c ps
        POpen c ps    -> matching POpen c ps
        PView c ps    -> matching PView c ps
        p             -> p

    matching con c = \case
        [p] | c `S.member` wrapperCons ws -> pattern p
        ps                                -> con c (map pattern ps)

unwrapType :: (IsString s, Ord s, Show s) => Wrappers s -> MType s -> MType s
unwrapType ws = go
    where
    go t = case spine [] t of
        (MTyCon c, args) | Just (vs, field) <- M.lookup c (wrapperTypes ws), length args >= length vs ->
            let (given, rest) = splitAt (length vs) args
            in go (foldl MTyApp (instantiate (M.fromList (zip vs given)) field) rest)
        _ -> case t of
            MTyCon c    -> MTyCon c
            MTyArr ps r -> MTyArr (map go ps) (go r)
            MTyApp f x  -> MTyApp (go f) (go x)

    spine args = \case
        MTyApp f x -> spine (x : args) f
        t          -> (t, args)

    -- As 'Transform.Monomorphise.Specialise.monoType' does it.
    instantiate given = \case
        TyVar v      -> M.findWithDefault (MTyCon v) v given
        TyCon c      -> MTyCon c
        TyArr ps _ r -> MTyArr (map (instantiate given) ps) (instantiate given r)
        TyApp f x    -> MTyApp (instantiate given f) (instantiate given x)
        TyEff _      -> MTyCon "{}"
        TyKind _ c   -> MTyCon (linearName c)
        TyView t     -> instantiate given t

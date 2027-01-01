-- | The compiler writes every instance of Copy, for as many types as their fields allow.
-- They're added as if they'd been written, so they're checked like any others.
module TypeSystem.Copies (withCopies) where

import Core.Expression    (Expr (..), Pattern (..), Term (..))
import Core.Module        (ClassDefn (..), Fun (..), InstanceDefn (..), Module (..), declaredInstance, instanceFunName)
import Core.Position      (Declared (..), Located (..), Pos (..))
import TypeSystem.Classes (ClassEnv (..), InstanceInfo (..))
import TypeSystem.Types   (DCon (..), DataDefn (..), Pred (..), Type (..), isLinearName, linear, linearName, renderType, splitTyCon, withItself)

import           Control.Monad           (forM_, unless)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Map.Strict         (Map)
import qualified Data.Map.Strict as M
import           Data.Set                (Set)
import qualified Data.Set as S
import           Data.String.Interpolate (i)

type Name = ByteString

-- | What a type's copy needs: its variables, and which of them need a Copy.
type Copyable = Map Name ([Name], Set Name)

copyClass, copyMethod :: Name
copyClass  = "Copy"
copyMethod = "Core.Copy.copy"

-- | Given the data types that the module can see, those that are declared linear, and the
-- classes. A type's instances go in its own module. The class's own module has those of
-- the types that it's made from, and it writes the ones for what isn't a data type.
withCopies :: Map Name (DataDefn Name) -> Set Name -> ClassEnv Name -> Module (Expr Pos Name) Name -> Either (Located Name) (Module (Expr Pos Name) Name)
withCopies datas linears env md
    | not (ownClass || copyClass `M.member` ceClasses env) = Right md
    | otherwise = do
        forM_ [ d | d@(InstanceDefn _ c t _) <- getInstances md, c == copyClass, not (ownClass && primitive t) ] $ \d@(InstanceDefn _ _ t _) ->
            Left (Located (M.lookup (declaredInstance d) (getPositions md))
                [i|the compiler writes every Copy, so #{renderType t} can't have one that's written by hand|])
        pure md { getInstances = getInstances md <> map fst made
                , getFunDefns  = getFunDefns md <> map snd made
                , getPositions = M.fromList (concat [ [(declaredInstance d, at), (Function f, at)] | (d@(InstanceDefn _ _ t _), Fun f _) <- made, Just at <- [place t] ]) <> getPositions md }
    where
    ownClass  = copyClass `elem` [ c | ClassDefn _ c _ _ <- getClasses md ]
    declared  = getLinears md <> linears
    own       = M.fromList [ (t, d) | d@(DataDefn t _ _) <- getDataDefns md ]
    primitive = maybe False ((`M.notMember` (own <> datas)) . fst) . splitTyCon

    -- Of each kind. What's declared linear has to be finished properly, so it has none.
    candidates = [ c | d@(DataDefn t _ dcs) <- M.elems (if ownClass then own <> datas else own), t `S.notMember` declared
                     , c <- (TyCon t, d) : [ (TyKind linear t, twin d) | any (\(DCon _ fs) -> not (null fs)) dcs ] ]

    twin (DataDefn t vs dcs) = DataDefn (linearName t) vs [ DCon c (map (withItself linear t) fs) | DCon c fs <- dcs ]

    known = M.fromList $ [ (k, (vs, S.fromList [ v | Pred _ (TyVar v) <- ctx ])) | ((c, k), InstanceInfo vs ctx _) <- M.toList (ceInstances env), c == copyClass ]
                      <> [ (k, ([], S.empty)) | InstanceDefn _ c t _ <- getInstances md, c == copyClass, Just (k, _) <- [splitTyCon t] ]

    -- All of them, less any that turn out to have something in them that has none.
    copyable = settle (known <> M.fromList [ (t, (vs, S.empty)) | (_, DataDefn t vs _) <- candidates ])

    settle can
        | again == can = can
        | otherwise    = settle again
        where
        -- What's ordinary can't have anything linear in it.
        field t f
            | isLinearName t || not (hasLinear f) = needs can f
            | otherwise                           = Nothing

        again = foldr (\(_, DataDefn t vs dcs) -> M.update (const ((,) vs . S.unions <$> traverse (field t) [ f | DCon _ fs <- dcs, f <- fs ])) t) can candidates

    made = [ (InstanceDefn ctx copyClass (foldl TyApp h (map TyVar vs)) [(copyMethod, f)], Fun f (copying at dcs))
           | (h, DataDefn t vs dcs) <- candidates, Just (_, asked) <- [M.lookup t copyable]
           , let ctx = concat [ [ Pred "Any" (TyVar v) | isTwin h, v `S.notMember` foldMap (inOrdinary plains) [ f | DCon _ fs <- dcs, f <- fs ] ] <> [Pred copyClass (TyVar v)] | v <- vs, v `S.member` asked ]
                 f   = instanceFunName copyClass t copyMethod
                 at  = maybe (Pos 1 1) id (place h) ]

    -- Which of each linear type's variables are inside something ordinary, however far in.
    plains = grow (M.map (const S.empty) twins)
        where
        twins = M.fromList [ (linearName t, twin d) | d@(DataDefn t _ _) <- M.elems (own <> datas) ]
        grow ps | again == ps = ps
                | otherwise   = grow again
            where again = M.map (\(DataDefn _ vs dcs) -> S.fromList [ k | (k, v) <- zip [0 ..] vs, v `S.member` foldMap (inOrdinary ps) [ f | DCon _ fs <- dcs, f <- fs ] ]) twins

    isTwin = \case
        TyKind _ _ -> True
        _          -> False

    place t = case t of
        TyApp f _  -> place f
        TyKind _ c -> M.lookup (DataType c) (getPositions md)
        TyCon c    -> M.lookup (DataType c) (getPositions md)
        _          -> Nothing

-- | Which variables need a Copy for this to have one, if it can.
needs :: Copyable -> Type Name -> Maybe (Set Name)
needs can = \case
    TyVar v -> Just (S.singleton v)
    t       -> do
        (k, args)   <- splitTyCon t
        (vs, asked) <- M.lookup k can
        unless (isLinearName k || not (any hasLinear args)) Nothing
        S.unions <$> traverse (needs can) [ a | (v, a) <- zip vs args, v `S.member` asked ]

-- | The variables that are inside something ordinary, so they can only be ordinary too, given which
-- of each linear type's own are.
inOrdinary :: Map Name (Set Int) -> Type Name -> Set Name
inOrdinary plains t = case splitTyCon t of
    Just (k, args) | isLinearName k -> S.unions [ if n `S.member` M.findWithDefault S.empty k plains then variables x else inOrdinary plains x | (n, x) <- zip [0 ..] args ]
                   | otherwise      -> foldMap variables args
    Nothing -> S.empty
    where
    variables = \case
        TyVar v   -> S.singleton v
        TyApp f x -> variables f <> variables x
        _         -> S.empty

hasLinear :: Type Name -> Bool
hasLinear = \case
    TyKind _ _  -> True
    TyApp f x   -> hasLinear f || hasLinear x
    TyArr ps _ r -> any hasLinear (r : ps)
    TyView t  -> hasLinear t
    _           -> False

copying :: Pos -> [DCon Name] -> Expr Pos Name
copying at dcs = Lam at ["x"] (Case at (var "x") [ (PView c (map PVar xs), DataCon at c [ App at (var copyMethod) [var x] | x <- xs ])
                                                 | DCon c fs <- dcs, let xs = [ "x" <> C8.pack (show k) | k <- [1 .. length fs] ] ])
    where
    var = Term . Var at

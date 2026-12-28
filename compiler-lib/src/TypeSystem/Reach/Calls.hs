module TypeSystem.Reach.Calls ( callWith
                              , keptBy
                              , parameter
                              ) where

import TypeSystem.Common      (Subst (..), substituteType, typeVarsInOrder)
import TypeSystem.Reach.Parts (Parts (..), everything, mayKeep, mentioned, partsOf, unkept)
import TypeSystem.Reach.Value
import TypeSystem.Signatures  (Name, Scheme (..), Signatures (..), Ty, arrowOf, isVar, matching, plain)
import TypeSystem.Types

import           Data.List       (partition)
import qualified Data.Map.Strict as M
import           Data.Maybe      (fromMaybe, isJust)
import           Data.Set        (Set)
import qualified Data.Set as S

-- What a call's result may hold, going by the called function's type, and what
-- it was given.

-- | What a call gives, when what it's given has been checked.
callWith :: Signatures -> Root -> Value -> Ty -> [Value] -> Value
callWith sigs caller f t xs = case calls f of
    Just Uncalled -> Value mempty (Just Uncalled)
    Just (Known ps c r) -> substituted (M.fromList (zip (map snd ps) xs)) c r
    Just (Global ctx d u) ->
        let su@(Subst m) = matching d u
            -- What a variable that takes types stands for is part of the type:
            -- a List's map gives new cells.
            higher = Subst (M.restrictKeys m (applied (plain d)))
        in flow sigs caller ctx False nothing (plain (substituteType higher d)) su xs
    Just (Typed d) -> flow sigs caller [] True f (plain d) (Subst mempty) xs
    Nothing        -> flow sigs caller [] True f (plain t) (Subst mempty) xs
    where
    substituted args c = go
        where
        go (Value hs g) = Value (S.unions (map one (S.toList hs))) (fmap within g)

        within = \case
            Known ps c' r -> Known ps c' (go r)
            g             -> g

        one (Held ty r was via deep)
            | r == c                    = S.singleton (Held ty caller was via' deep)
            | Just a <- M.lookup r args = S.map (\h -> h { heldVia = heldVia h <> via', heldIn = heldIn h || deep }) (typed was ty (gives caller a))
            | otherwise                 = S.singleton (Held ty r was via' deep)
            where
            via' = S.unions [ maybe (S.singleton v) (S.map heldRoot . holds) (M.lookup v args) | v <- S.toList via ]

        -- What the parameter had, as what it was given has it, and then as
        -- what it became.
        typed was ty = case (was, ty) of
            (Nothing, Nothing) -> id
            (Nothing, Just o)  -> turning (S.singleton o)
            (Just o, _)
                | was == ty    -> only (S.singleton o)
                | otherwise    -> S.map (\h -> h { heldType = ty }) . only (S.singleton o)

-- | Whether what a call gives could need anything of each of its arguments: a
-- view List a's elements could be, if an a could. That's for a function at a type,
-- given how it was declared, if it's a top level, and otherwise its marks.
keptBy :: Signatures -> Maybe Scheme -> Ty -> Ty -> [Bool]
keptBy sigs known t marks = [ root `S.member` roots | (root, _) <- args ] <> repeat True
    where
    f     = maybe (Typed marks) (\(Scheme ctx d) -> Global ctx d t) known
    args  = zip (map (Param 0) [0 ..]) (maybe [] fst (arrowOf =<< signature f))
    roots = S.map heldRoot (holds (callWith sigs (Caller 0) (Value mempty (Just f)) t [ parameter sigs root p | (root, p) <- args ]))

-- | A parameter, or a function that's only known by its type.
parameter :: Signatures -> Root -> Ty -> Value
parameter sigs r t =
    Value (S.fromList ([ held (Just o) r | o <- S.toList (direct parts) ] <> [ held Nothing r | opaque parts ]))
          (if isJust (arrowOf t) then Just (Typed t) else Nothing)
    where
    parts = partsOf sigs t

-- | What a function that's only known by its type may give. The type is as it
-- was declared, and the substitution is what it's used at: two of its type
-- variables are different types to the function, whatever they stand for. If it's
-- one that was itself given to the code being checked, the type is the only one
-- it has, but it could have been made from a more general one, or have things of
-- its own to give.
flow :: Signatures -> Root -> [Pred Name] -> Bool -> Value -> Ty -> Subst Name -> [Value] -> Value
flow sigs caller ctx unknown self d su args = Value (if opaque result then opened else closed) callable
    where
    (ps, r)  = fromMaybe ([], d) (arrowOf d)
    sealed   = case d of
                   TyMark Sealed _ -> True
                   _               -> False
    result   = partsOf sigs r
    used     = plain . substituteType su
    callable | isJust (arrowOf r) = Just (Typed (used r))
             | otherwise          = Nothing

    given' = zip ps args

    -- Of the objects that a declared type stands for, those that are held.
    at' = amongst only

    -- A function's type says nothing of what it holds.
    amongst how o hs
        | opaque (partsOf sigs (used o)) = hs
        | otherwise                      = how (atoms o) hs

    new' o = S.map (\t -> held (Just t) caller)
                   (if isVar o then direct (partsOf sigs (used o)) else S.singleton (used o))

    -- What the function has of each declared type, to call others with, and to
    -- give back.
    (toShow, toGive) = settle (start False, start True)

    -- These only grow, and there are only so many types and roots, so it ends.
    settle now
        | next == now = now
        | otherwise   = settle next
        where
        next = (add (fst now), add (snd now))
        add  = convert . M.unionWith (<>) (returned (fst now))

    start back = M.unionsWith (<>) (made : [ M.unionWith (<>) (contributed back p x) (converted back p x) | (p, x) <- given' ])

    -- A class's method can get anything out of what it's given, or make what
    -- it's given part of something of its own type.
    converted back p x = if converting then become (if back then kept p (holds x) else holds x) else mempty

    hidden a b = a == b || not (null (typeVarsInOrder a) && null (typeVarsInOrder b))

    convert has = if converting then M.unionWith (<>) has (become (S.unions (M.elems has))) else has

    converting = or [ converts sigs c | Pred c _ <- ctx ]

    -- What's of a type variable's type could have anything in it.
    become hs = M.fromList [ (o, enclosed (amongst (selecting hidden) o hs)) | o <- S.toList (S.unions (map (mentioned sigs) (r : ps))) ]

    -- New ones, and those of a class's methods.
    made = M.fromList $
        [ (o, new' o) | o <- S.toList (S.unions (map (everything . partsOf sigs) (r : ps))), not (isVar o) ]
        <> [ (TyVar v, new' (TyVar v)) | Pred c (TyVar v) <- ctx, makes sigs c ]

    atoms o | isVar o   = direct (partsOf sigs (used o))
            | otherwise = S.singleton (used o)

    contributed back p x = M.fromListWith (<>) $
        [ (o, at' o hs) | o <- S.toList (direct parts), not (isJust (arrowOf p)) ]
        <> [ (o, amongst turning o hs <> new' o) | not (isJust (arrowOf p))
                                                 , o <- S.toList (if back then given parts else given parts <> shown parts) ]
        <> [ (o, new' o) | not (isJust (arrowOf p)), o <- S.toList (fresh parts) ]
        where
        parts   = partsOf sigs p
        hs | back      = kept p (holds x)
           | otherwise = holds x

    -- Two of its types can be one type where it's used, and then what's kept of
    -- either is kept.
    kept p hs = case unkept sigs p of
        Nothing -> mempty
        Just ts -> S.filter (\h -> heldIn h || maybe True (`S.notMember` gone) (heldType h)) hs
            where
            gone = S.map used ts S.\\ foldMap (everything . partsOf sigs . used) ((everything (partsOf sigs p) S.\\ ts) <> mayKeep sigs p)

    -- What the functions it was given give it, when they're given what it has.
    returned has = M.unionWith (<>) (M.unionsWith (<>)
        [ M.fromListWith (<>) $ [ (o, at' o (holds v)) | o <- S.toList (everything (partsOf sigs b)) ]
                                -- and what the functions in that give, which could be anything
                                -- that they hold, or new.
                                <> [ (o, amongst turning o (holds v) <> new' o) | o <- S.toList (given (partsOf sigs b)) ]
                                <> [ (o, new' o) | o <- S.toList (fresh (partsOf sigs b)) ]
        | (p, x) <- given', Just (as, b) <- [arrowOf p]
        , let v = callWith sigs caller x (used (withoutMarks p)) (map (shownAs has) as) ])
        (M.unionsWith (<>)
        [ M.fromList [ (o, foldMap (back o) as) | o <- S.toList (everything (partsOf sigs b)) ]
        | f <- S.toList (S.unions [ arrows (partsOf sigs (maybe p snd (arrowOf p))) | p <- ps ]), Just (as, b) <- [arrowOf f] ])
        where
        -- A function that it gets from somewhere can give back what it's given,
        -- as what it's said to give, if those are one type where it's from.
        back o a = kept a $ if opaque (partsOf sigs (used o))
            then enclosed (S.unions (M.elems has))
            else S.unions [ (if o' == o then at' else amongst turning) o (M.findWithDefault mempty o' has)
                          | o' <- S.toList (everything (partsOf sigs (maybe a snd (arrowOf a)))) ]

    shownAs has a =
        let parts = partsOf sigs a
        in Value (if opaque parts then let hs = S.unions (M.elems has) in hs <> enclosed hs else S.unions [ M.findWithDefault mempty o has | o <- S.toList (direct parts) ]) Nothing

    own ts | not unknown = mempty
           | otherwise   = (if sealed then mempty else turning ts (holds self))
                           <> S.map (\t -> held (Just t) caller) ts
                           <> S.map (\h -> h { heldVia = heldVia h <> S.map heldRoot (holds self) })
                                    (turning ts (S.unions [ kept p (holds x) | (p, x) <- given' ]))

    closed = S.unions [ M.findWithDefault mempty o toGive | o <- S.toList (direct result) ] <> own (S.map used (direct result))

    -- It could have been given anything that it was given.
    opened = both <> enclosed both
        where
        both = S.unions (S.map (\t -> held (Just (used t)) caller) (direct result)
                       : [ kept p (holds x) | (p, x) <- given' ] <> M.elems (returned toShow) <> M.elems toGive)
             <> (if unknown && not sealed then holds self else mempty)

-- | The type variables that are given types, like the f of f a.
applied :: Ty -> Set Name
applied = \case
    TyApp f x    -> heads f <> applied x
    TyArr ps _ r -> foldMap applied (r : ps)
    TyMark _ t   -> applied t
    TyNoSlot t   -> applied t
    _            -> mempty
    where
    heads = \case
        TyVar v    -> S.singleton v
        TyMark _ t -> heads t
        t          -> applied t

-- * Classes

-- | Whether a class has a method that can make something of its type.
makes :: Signatures -> Name -> Bool
makes sigs c = case M.lookup c (sgClasses sigs) of
    Nothing            -> True
    Just (supers, v, ms) -> any (\t -> TyVar v `S.member` everything (partsOf sigs (maybe t snd (arrowOf (plain t))))) ms || any (makes sigs) supers

-- | Whether a class has a method that could get something of another type from
-- its own, or put it there, as a comparison can't. Something of a type that's
-- only a variable is no use to it, but something of any other could be held by a
-- function in what's of the class's. If that's an f of something, it's known by
-- its type that it could have a function: see 'partsOf'.
converts :: Signatures -> Name -> Bool
converts sigs c = case M.lookup c (sgClasses sigs) of
    Nothing              -> True
    Just (supers, v, ms) -> any (method v . plain) ms || any (converts sigs) supers
    where
    method v t = or [ w == TyVar v || vars o `S.isSubsetOf` vars w | w <- own, o <- others ]
        where
        (own, others) = partition ((== Just v) . headVar) (filter (`notElem` [ x | x@(TyVar u) <- types, u /= v ]) types)
        types         = S.toList (S.map withoutMarks (maybe mempty (\(ps, r) -> foldMap (mentioned sigs) (r : ps)) (arrowOf t)
                                                      <> maybe (mentioned sigs t) (const mempty) (arrowOf t)))

    vars = S.fromList . typeVarsInOrder

    headVar = \case
        TyVar v    -> Just v
        TyApp f _  -> headVar f
        TyMark _ t -> headVar t
        TyNoSlot t -> headVar t
        _          -> Nothing

module TypeSystem.Marks ( checkMarks ) where

import Core.Module
import Core.Position (Declared (..), Located (..))
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import           Data.Maybe      (catMaybes, listToMaybe)

-- | Refuse view, sealed or once where nothing would check it, or where it would do
-- nothing.
--
-- That's not only to be helpful. Whatever calls a function believes a sealed that's
-- inside another type, as in List (sealed (a -> b)), but nothing checks what's put
-- in the List.
checkMarks :: Module a ByteString -> Either (Located ByteString) ()
checkMarks md = maybe (Right ()) Left . listToMaybe $
    [ Located (position d) why | (d, Just why) <- signatures <> fields <> contexts ]
    where
    position d = M.lookup d (getPositions md)

    signatures = [ (Signature f, misplaced InSignature t) | TypeSig f _ t <- getTypeSigs md ]
              <> [ (Function f, misplaced InSignature t) | TypeSig f _ t <- getForeigns md <> getPrimitives md ]
              <> [ (Class c, misplaced InSignature t) | ClassDefn _ c _ ms <- getClasses md, (_, t) <- ms ]

    fields = [ (DataType t, misplaced InData f) | DataDefn t _ dcs <- getDataDefns md, DCon _ fs <- dcs, f <- fs ]

    contexts = [ (Signature f, inContext ctx) | TypeSig f ctx _ <- getTypeSigs md ]
            <> [ (Class c, inContext ctx) | ClassDefn ctx c _ _ <- getClasses md ]
            <> [ (declaredInstance ins, inContext ctx) | ins@(InstanceDefn ctx _ _ _) <- getInstances md ]

    inContext ctx
        | or [ t /= withoutMarks t | Pred _ t <- ctx ] = Just "marks go in the type, and not in what's before the =>"
        | otherwise                                    = Nothing

data Place = InSignature | InData
    deriving Eq

-- | What's wrong with a type's marks.
misplaced :: Place -> Type ByteString -> Maybe ByteString
misplaced place = result
    where
    result = \case
        TyMark m _ | looks m -> Just "view only goes on a function's parameter"
        t                    -> whole False t

    parameter = \case
        TyMark m t | looks m -> whole True t
        t                    -> whole True t

    whole given = \case
        TyMark Sealed t@TyArr {} -> whole given t
        TyMark Sealed _          -> Just "sealed only goes on a function's type: sealed (a -> b)"
        TyMark Once t            -> once t
        TyMark _ _               -> Just "view only goes on a parameter once"
        TyArr ps _ r             -> firstOf (result r : map parameter ps)
        TyApp f x                -> firstOf [bare f, bare x, whole given f, inside given x]
        _                        -> Nothing

    -- A type that another's given.
    inside given = \case
        TyMark ViewAll t | given -> inside False t
        TyMark Once t            -> once t
        TyMark Sealed _          -> Just "sealed can't go inside another type, as nothing would check it there"
        TyMark _ _               -> Just "view goes in front of a parameter, and inside one it only goes on a type variable: view List (List a), or List (view a)"
        TyArr ps _ r | any viewed ps -> Just "view is forgotten on a function inside another type, as in List (view a -> b): put the function in a data type of its own"
                     | otherwise     -> firstOf (map (inside False) (r : ps))
        TyApp f x                -> firstOf [bare f, bare x, inside given f, inside given x]
        _                        -> Nothing

    once = \case
        TyVar _ | place == InData -> Just "once doesn't go in a data type: it goes in the signatures of the functions that use it"
                | otherwise       -> Nothing
        _                         -> Just "once only goes on a type variable by itself: once a, or List (once a)"

    -- view once a is a view of a type variable named once, that's given an a.
    bare = \case
        TyVar v | v `elem` ["once", "sealed"] -> Just (v <> " needs brackets here, as in view (once a), or view (sealed (a -> b))")
        _                                     -> Nothing

    viewed = \case
        TyMark m _ -> looks m
        _          -> False

    looks m = m `elem` [View, ViewAll]

    firstOf = listToMaybe . catMaybes

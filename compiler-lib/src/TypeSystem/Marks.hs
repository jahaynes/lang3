module TypeSystem.Marks ( checkMarks ) where

import Core.Module
import Core.Position (Declared (..), Located (..))
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.Map.Strict as M
import           Data.Maybe      (catMaybes, listToMaybe)

-- | Refuse view where it would do nothing, or where nothing would check it.
checkMarks :: Module a ByteString -> Either (Located ByteString) ()
checkMarks md = maybe (Right ()) Left . listToMaybe $
    [ Located (position d) why | (d, Just why) <- signatures <> fields <> contexts ]
    where
    position d = M.lookup d (getPositions md)

    signatures = [ (Signature f, misplaced t) | TypeSig f _ t <- getTypeSigs md ]
              <> [ (Function f, misplaced t) | TypeSig f _ t <- getForeigns md <> getPrimitives md ]
              <> [ (Class c, misplaced t) | ClassDefn _ c _ ms <- getClasses md, TypeSig _ _ t <- ms ]

    fields = [ (DataType t, misplaced f) | DataDefn t _ dcs <- getDataDefns md, DCon _ fs <- dcs, f <- fs ]

    contexts = [ (Signature f, inContext ctx) | TypeSig f ctx _ <- getTypeSigs md ]
            <> [ (Class c, inContext (ctx <> concat [ asks | TypeSig _ asks _ <- ms ])) | ClassDefn ctx c _ ms <- getClasses md ]
            <> [ (declaredInstance ins, inContext ctx) | ins@(InstanceDefn ctx _ _ _) <- getInstances md ]

    inContext ctx
        | or [ t /= withoutMarks t | Pred _ t <- ctx ] = Just "marks go in the type, and not in what's before the =>"
        | otherwise                                    = Nothing

-- | What's wrong with where a type says view.
misplaced :: Type ByteString -> Maybe ByteString
misplaced = result
    where
    result = \case
        TyView _ -> Just "view only goes on a function's parameter"
        t        -> whole t

    parameter = \case
        TyView t -> whole t
        t        -> whole t

    whole = \case
        TyView _     -> Just "view only goes on a parameter once"
        TyArr ps _ r -> firstOf (result r : map parameter ps)
        TyApp f x    -> firstOf [whole f, inside x]
        _            -> Nothing

    -- A type that another's given.
    inside = \case
        TyView _ -> Just "view goes in front of a parameter, and not inside one: view List (List a)"
        TyArr ps _ r | any viewed ps -> Just "view is forgotten on a function inside another type, as in List (view a -> b): put the function in a data type of its own"
                     | otherwise     -> firstOf (map inside (r : ps))
        TyApp f x -> firstOf [inside f, inside x]
        _         -> Nothing

    viewed = \case
        TyView _ -> True
        _        -> False

    firstOf = listToMaybe . catMaybes

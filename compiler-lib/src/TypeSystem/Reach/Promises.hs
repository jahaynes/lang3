module TypeSystem.Reach.Promises ( Found (..)
                                 , M
                                 , complain
                                 , promise
                                 ) where

import Core.Position          (Located (..), Pos)
import TypeSystem.Reach.Parts (keepsAs, unkept)
import TypeSystem.Reach.Value
import TypeSystem.Signatures  (Name, Signatures, Ty, arrowOf, hasMarks)
import TypeSystem.Types

import           Control.Monad                    (forM_, when)
import           Control.Monad.Trans.State.Strict (State, modify')
import           Data.Map.Strict                  (Map)
import           Data.Maybe                       (fromMaybe, isJust, listToMaybe)
import           Data.Set                         (Set)
import qualified Data.Set as S
import           Data.String                      (fromString)
import           Data.String.Interpolate          (iii)

-- Whether a function does what its type's marks say: a view parameter isn't
-- kept by the result, and a sealed function gives nothing that it holds.

data Found =
    Found { foundErrors :: ![Located Name]
          , foundCalls  :: !(Map Int (Set Int))
          }

type M a = State Found a

complain :: Maybe Pos -> String -> M ()
complain pos why = modify' (\f -> f { foundErrors = Located pos (fromString why) : foundErrors f })

-- | Whether a value keeps the promises of the type it's needed at. For a
-- definition, what it says of its own parameters allows for the functions it
-- was given: whoever gives it one knows what that gives back.
promise :: Signatures -> Bool -> Maybe Pos -> Maybe Ty -> Value -> M ()
promise sigs definition pos expected v = case expected of
    _ | Just Uncalled <- calls v -> pure ()
    Just t | Just (ps, r) <- arrowOf t -> do
        when (sealedType t) checkSealed
        case calls v of
            Just (Known params _ res) -> do
                when (hasMarks t) $ forM_ (zip ps params) $ \(p, x) -> checkParam p x res
                promise sigs False pos (Just r) res
            _ -> mapM_ (complain pos) (listToMaybe (unfit sigs t (fromMaybe (withoutMarks t) (signature =<< calls v))))
    _ -> pure ()
    where
    ofType h = maybe "" (\o -> " of type " <> renderType o) (heldType h)

    checkSealed = case calls v of
        Just (Known params c r) ->
            let ours = c : map snd params
            in case [ h | h <- S.toList (holds r), heldRoot h `notElem` ours ] of
                []    -> pure ()
                h : _ -> complain pos [iii|
                             this function has to be sealed: what it gives can only come from what it's given,
                             but it may have something#{ofType h} that it holds
                         |]
        Just (Typed t) | sealedType t -> pure ()
        Just Global{} -> pure ()
        _ | S.null (holds v) -> pure ()
          | otherwise -> complain pos "this function has to be sealed: what it gives can only come from what it's given, but that isn't known here"

    checkParam p (x, root) res = case broken of
        []    -> pure ()
        h : _ -> complain pos [iii|
                     this function can only view #{named x}, but what it gives may keep
                     something#{ofType h} from there
                 |]
        where
        broken = [ h | h <- S.toList (holds res), heldRoot h == root, isKept (heldAs h), not (definition && viaOwn h) ]
        viaOwn h = not (S.disjoint (S.fromList (maybe [] knownRoots (calls v))) (heldVia h))
        isKept ty = case unkept sigs p of
            Nothing -> True
            Just ts -> not (S.null ts) && maybe True (`S.member` ts) ty

    knownRoots = \case
        Known params _ _ -> map snd params
        _                -> []

    named x | any (`elem` ("$" :: String)) (renderName x) = "its argument"
            | otherwise                                    = renderName x

sealedType :: Ty -> Bool
sealedType = \case
    TyMark Sealed _ -> True
    TyMark _ t      -> sealedType t
    _               -> False

-- | Why a function of one type can't be used as another, which differs only in
-- its marks. It has to view what it's needed to view, and can only need of the
-- functions that it's given what they're said to do.
unfit :: Signatures -> Ty -> Ty -> [String]
unfit sigs needed actual = case (arrowOf needed, arrowOf actual) of
    (Just (ps, r), Just (qs, r')) ->
        [ [iii|
              this function can only view its argument #{k}, but that isn't known here: its type would have to say so
          |] | (k, p, q) <- zip3 [1 :: Int ..] ps qs, not (nothingIn p || nothingIn r || keepsAs sigs p q) ]
        <> [ "this function relies on being given one that only views its argument, which isn't known here"
           | (p, q) <- zip ps qs, not (null (unfit sigs q p)) || sealedType q && isJust (arrowOf q) && not (sealedType p) ]
        <> [ "this function has to give one that's sealed, which isn't known here" | sealedType r, not (sealedType r') ]
        <> unfit sigs r r'
    _ -> []
    where
    nothingIn t = withoutMarks t `elem` [typeInt, typeWord, typeBool, typeUnit]

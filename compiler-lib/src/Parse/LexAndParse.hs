module Parse.LexAndParse ( Source
                         , runModule
                         , runModuleWithHeader
                         , runModuleWithImports
                         , runUntypedExpr
                         ) where

import Core.Expression
import Core.Module
import Core.Position
import Parse.Expression
import Parse.Lex
import Parse.Module
import Parse.Parser
import Parse.Token
import TypeSystem.Common (mapExprType)

import           Data.Bifunctor          (first)
import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Char               (isSpace)
import qualified Data.IntMap.Strict as IM
import           Data.IntSet             (IntSet)
import qualified Data.IntSet as IS
import           Data.String.Interpolate (i)
import           Data.Vector             (Vector, (!?))
import qualified Data.Vector as V
import           Data.Word               (Word8)

type Source = Expr Pos ByteString

runUntypedExpr :: ByteString -> Either ByteString (Expr () ByteString)
runUntypedExpr input = first renderLocated $ do
    parsed    <- lexAndParseWith parseExpr input
    (_, expr) <- orFailure parsed
    pure (unpositioned expr)

runModule :: ByteString -> Either ByteString (Module (Expr () ByteString) ByteString)
runModule input = do
    (imports, md) <- runModuleWithImports input
    case imports of
        []  -> pure md
        n:_ -> Left [i|Cannot import #{renderModuleName (importModule n)} here: imports need a loader|]

runModuleWithImports :: ByteString
                     -> Either ByteString ([Import ByteString], Module (Expr () ByteString) ByteString)
runModuleWithImports input = first renderLocated $ do
    (header, md) <- runModuleWithHeader input
    pure (headerImports header, (mapBodies unpositioned md) { getPositions = mempty })

unpositioned :: Source -> Expr () ByteString
unpositioned = mapExprType (const ())

runModuleWithHeader :: ByteString
                    -> Either (Located ByteString) (Header ByteString, Module Source ByteString)
runModuleWithHeader input = do
    parsed <- lexAndParseWith ((,) <$> parseHeader <*> parseDefns) input
    (parseState, ((header, positions), md)) <- orFailure parsed
    if ps_pos parseState == length (ps_tokens parseState)
        then pure (header, md { getPositions = positions <> getPositions md })
        else Left (parseError parsed)

data Parsed a = Parsed ParseState (Result ParseState a)

orFailure :: Parsed a -> Either (Located ByteString) (ParseState, a)
orFailure parsed@(Parsed _ (Result _ r)) = maybe (Left (parseError parsed)) Right r

-- | The furthest it failed, which might have been in something optional.
parseError :: Parsed a -> Located ByteString
parseError (Parsed start (Result (Failure at reasons) _)) =
    Located (ps_places start !? at) (renderFailure found reasons)
    where
    found = maybe "end of input" renderToken (ps_tokens start !? at)

lexAndParseWith :: Parser ParseState a -> ByteString -> Either (Located ByteString) (Parsed a)
lexAndParseWith p source = do
    let lineStarts = findLineStarts source
        place      = placeIn lineStarts
    (positions, tokens) <- first (\(at, e) -> Located (Just (place at)) e) (runLexer source)
    let places = V.map place positions `V.snoc` place (BS.length (C8.dropWhileEnd isSpace source))
        start  = ParseState { ps_tokens     = tokens
                            , ps_pos        = 0
                            , ps_positions  = positions
                            , ps_places     = places
                            , ps_lineStarts = lineStarts
                            , ps_blocks     = mempty
                            }
    checkLiterals (V.zip places tokens)
    pure (Parsed start (runParser p start))

placeIn :: IntSet -> Int -> Pos
placeIn lineStarts = \at -> case IM.lookupLE at numbered of
    Just (start, line) -> Pos line (at - start + 1)
    Nothing            -> Pos 1 (at + 1)
    where
    numbered = IM.fromDistinctAscList (zip (IS.toAscList lineStarts) [1 ..])

-- | The smallest Int has to follow its minus sign. The parser would reject an
-- Int that's too big, but couldn't say why.
checkLiterals :: Vector (Pos, Token) -> Either (Located ByteString) ()
checkLiterals tokens = V.zipWithM_ check (V.cons TEq (V.map snd tokens)) tokens
    where
    check :: Token -> (Pos, Token) -> Either (Located ByteString) ()
    check prev (pos, t) = locate (Just pos) . first unlocated $ case t of
        TLitInt n | n > largestAfter prev ->
            Left [i|Int literal #{n} is out of range: an Int is from #{minBound :: Int} to #{maxBound :: Int}|]
        TLitWord n | n > toInteger (maxBound :: Word) ->
            Left [i|Word literal #{n}w is out of range: a Word is from 0w to #{maxBound :: Word}w|]
        _ -> Right ()

    largestAfter prev
        | prev `elem` [TNegate, TMinus, TAmbiguous] = negate (toInteger (minBound :: Int))
        | otherwise                                 = toInteger (maxBound :: Int)

data LineState =
    LineState { newLines  :: ![Int]
              , _position :: !Int
              , _last     :: !Word8 }

findLineStarts :: ByteString -> IntSet
findLineStarts bs
    | BS.null bs = mempty
    | otherwise  = IS.fromList . newLines . BS.foldl' f (LineState [0] 0 0) $ bs
    where
    f :: LineState -> Word8 -> LineState
    f (LineState nl p l) x =
        let nl' = case l of
                      10 -> p : nl
                      13 -> case x of
                                10 -> nl
                                _  -> p : nl
                      _  -> nl
        in LineState nl' (p+1) x

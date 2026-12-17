module Parse.LexAndParse ( lexAndParseWith
                         , runModule
                         , runModuleWithHeader
                         , runModuleWithImports
                         , runUntypedExpr
                         ) where

import Core.Expression
import Core.Module
import Parse.Expression
import Parse.Lex
import Parse.Module
import Parse.Parser
import Parse.Token

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import           Data.IntSet             (IntSet)
import qualified Data.IntSet as IS
import           Data.String.Interpolate (i)
import           Data.Vector             (Vector)
import qualified Data.Vector as V
import           Data.Word               (Word8)

runUntypedExpr :: ByteString -> Either ByteString (Expr () ByteString)
runUntypedExpr input = do
    (_tokens, eExpr)    <- lexAndParseWith parseExpr input
    (_parseState, expr) <- eExpr
    pure expr

runModule :: ByteString -> Either ByteString (Module (Expr () ByteString) ByteString)
runModule input = do
    (imports, md) <- runModuleWithImports input
    case imports of
        []  -> pure md
        n:_ -> Left [i|Cannot import #{renderModuleName (importModule n)} here: imports need a loader|]

runModuleWithImports :: ByteString
                     -> Either ByteString ([Import ByteString], Module (Expr () ByteString) ByteString)
runModuleWithImports input = do
    (header, md) <- runModuleWithHeader input
    pure (headerImports header, md)

runModuleWithHeader :: ByteString
                    -> Either ByteString (Header ByteString, Module (Expr () ByteString) ByteString)
runModuleWithHeader input = do
    (tokens, eModule) <- lexAndParseWith ((,) <$> parseHeader <*> parseDefns) input
    (parseState, md)  <- eModule
    if ps_pos parseState == length tokens
        then pure md
        else Left [i|Unparsed input from token #{ps_pos parseState}: #{tokens V.! ps_pos parseState}|]

lexAndParseWith :: Parser ParseState a
                -> ByteString
                -> Either ByteString (Vector Token, Either ByteString (ParseState, a))
lexAndParseWith p source = do
    let lineStarts = findLineStarts source
    (positions, tokens) <- runLexer source
    checkLiterals tokens
    checkSymbols tokens
    let pr = runParser p $ ParseState { ps_tokens     = tokens
                                      , ps_pos        = 0
                                      , ps_positions  = positions
                                      , ps_lineStarts = lineStarts
                                      , ps_blocks     = mempty
                                      }
    pure (tokens, pr)

-- | The smallest Int has to follow its minus sign. The parser would reject an
-- Int that's too big, but couldn't say why.
checkLiterals :: Vector Token -> Either ByteString ()
checkLiterals tokens = mapM_ check (V.zip (V.cons TEq tokens) tokens)
    where
    check = \case
        (prev, TLitInt n) | n > largestAfter prev ->
            Left [i|Int literal #{n} is out of range: an Int is from #{minBound :: Int} to #{maxBound :: Int}|]
        (_, TLitWord n) | n > toInteger (maxBound :: Word) ->
            Left [i|Word literal #{n}w is out of range: a Word is from 0w to #{maxBound :: Word}w|]
        _ -> Right ()

    largestAfter prev
        | prev `elem` [TNegate, TMinus, TAmbiguous] = negate (toInteger (minBound :: Int))
        | otherwise                                 = toInteger (maxBound :: Int)

checkSymbols :: Vector Token -> Either ByteString ()
checkSymbols tokens =
    case [ s | TSymbol s <- V.toList tokens, s `notElem` knownSymbols ] of
        []    -> Right ()
        s : _ -> Left [i|Unknown symbol #{s}|]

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

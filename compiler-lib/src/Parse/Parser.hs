module Parse.Parser ( (<|>)
                    , Parser (..)
                    , ParseState (..)
                    , ColumnComparison (..)
                    , many
                    , parseAlternatives1
                    , parseLines1
                    , parseWhileColumns1
                    , satisfying
                    , startsBlockLine
                    ) where

import Parse.Token

import           Data.ByteString       (ByteString)
import           Data.Foldable         (toList)
import           Data.IntSet           (IntSet)
import qualified Data.IntSet as IS
import           Data.Vector           (Vector, (!?))
import           VectorBuilder.Builder (empty, singleton)
import           VectorBuilder.Vector  (build)

class Alternative f where
  (<|>) :: f a -> f a -> f a

newtype Parser s a =
    Parser { runParser :: s -> Either ByteString (s, a) }

instance Functor (Parser s) where
    fmap :: (a -> b) -> Parser s a -> Parser s b
    fmap f (Parser run) = Parser $ \s -> (\(s',a) -> (s', f a)) <$> run s

instance Applicative (Parser s) where

    pure :: a -> Parser s a
    pure x = Parser $ \s -> Right (s, x)

    (<*>) :: Parser s (a -> b) -> Parser s a -> Parser s b
    pf <*> px = Parser $ \s ->
        case runParser pf s of
            Left l        -> Left l
            Right (s', f) ->
                case runParser px s' of
                    Left l         -> Left l
                    Right (ss', a) -> Right (ss', f a)

instance Monad (Parser s) where
    return :: a -> Parser s a
    return = pure

    (>>=) :: Parser s a -> (a -> Parser s b) -> Parser s b
    ma >>= f = Parser $ \s ->
        case runParser ma s of
            Left l        -> Left l
            Right (s', a) -> runParser (f a) s'

instance Alternative (Parser s) where
    p1 <|> p2 = Parser $ \s ->
        case runParser p1 s of
            Right r -> Right r
            Left _  ->
                case runParser p2 s of
                    Right r -> Right r
                    Left _  -> Left "no alternatives left"

many :: Parser s a -> Parser s (Vector a)
many p = Parser $
    let loop acc s =
          case runParser p s of
            Left _        -> Right (s, build acc)
            Right (s', x) -> loop (acc <> singleton x) s'
    in loop empty

data ParseState =
    ParseState { ps_tokens     :: !(Vector Token)
               , ps_pos        :: !Int
               , ps_positions  :: !(Vector Int)
               , ps_lineStarts :: !IntSet
               , ps_blocks     :: !IntSet
               } deriving (Eq, Show)

data ColumnComparison = MoreRight
                      | NotLeft
                          deriving Eq

getColumn :: ParseState -> Maybe Int
getColumn ps = do
    tokenPos      <- ps_positions ps !? ps_pos ps
    prevLineStart <- IS.lookupLE tokenPos (ps_lineStarts ps)
    pure $ tokenPos - prevLineStart

parseColumn :: Parser ParseState Int
parseColumn = Parser $ \ps ->
    case getColumn ps of
        Nothing  -> Left "no more tokens for column"
        Just col -> Right (ps, col)

satisfying :: (ParseState -> Bool) -> Parser ParseState ()
satisfying p = Parser $ \ps ->
    if p ps
        then Right (ps, ())
        else Left "Not in position"

-- | Items placed relative to the first one's column.
parseWhileColumns1 :: ColumnComparison -> Parser ParseState a -> Parser ParseState (a, [a])
parseWhileColumns1 comparison p = do
    col <- parseColumn
    (,) <$> p <*> (toList <$> many (satisfying (any (inPlace col) . getColumn) *> p))

    where
    inPlace col = case comparison of
        MoreRight -> (> col)
        NotLeft   -> (>= col)

-- | Lines starting at the same column.
parseLines1 :: Parser ParseState a -> Parser ParseState (a, [a])
parseLines1 p = do
    col <- parseColumn
    inBlock col $ (,) <$> p <*> (toList <$> many (satisfying (startsLineAt col) *> p))

    where
    startsLineAt col ps = startsBlockLine ps && getColumn ps == Just col

-- | Items no further left than the first, whose column is a block's, so a line
-- there starts another rather than continuing the last.
parseAlternatives1 :: Parser ParseState a -> Parser ParseState (a, [a])
parseAlternatives1 p = do
    col <- parseColumn
    inBlock col (parseWhileColumns1 NotLeft p)

-- | A line further right than this block continues it, so can't start a line of
-- an enclosing one.
inBlock :: Int -> Parser ParseState a -> Parser ParseState a
inBlock col p = Parser $ \ps ->
    let enclosing = ps_blocks ps
        blocks    = IS.insert col (fst (IS.split col enclosing))
    in (\(ps', x) -> (ps' { ps_blocks = enclosing }, x)) <$> runParser p ps { ps_blocks = blocks }

-- | At the first token of a line, in the column of a block we're in.
startsBlockLine :: ParseState -> Bool
startsBlockLine ps = firstOnLine && any (`IS.member` ps_blocks ps) (getColumn ps)

    where
    firstOnLine = lineStart (ps_pos ps) /= lineStart (ps_pos ps - 1)
    lineStart n = ps_positions ps !? n >>= \pos -> IS.lookupLE pos (ps_lineStarts ps)

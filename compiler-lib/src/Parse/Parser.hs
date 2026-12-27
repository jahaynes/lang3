module Parse.Parser ( (<|>)
                    , (<?>)
                    , Failure (..)
                    , Input (..)
                    , Parser (..)
                    , ParseState (..)
                    , Reason (..)
                    , Result (..)
                    , ColumnComparison (..)
                    , because
                    , failure
                    , here
                    , getColumn
                    , many
                    , noMatch
                    , parseAlternatives1
                    , parseColumn
                    , parseLines1
                    , parseWhileColumns1
                    , renderFailure
                    , satisfying
                    , startsBlockLine
                    , success
                    ) where

import Core.Position (Pos)
import Parse.Token

import           Data.ByteString       (ByteString)
import           Data.Foldable         (toList)
import           Data.IntSet           (IntSet)
import qualified Data.IntSet as IS
import           Data.Set              (Set)
import qualified Data.Set as S
import           Data.Vector           (Vector, (!), (!?))
import           VectorBuilder.Builder (empty, singleton)
import           VectorBuilder.Vector  (build)

class Alternative f where
  (<|>) :: f a -> f a -> f a

-- | What a parser made of its input, and the furthest it failed, even if it
-- succeeded: the rest of the input might turn out not to parse because of it.
data Result s a = Result !Failure !(Maybe (s, a))

data Failure = Failure !Int (Set Reason)

data Reason = Because ByteString
            | Expected ByteString
                deriving (Eq, Ord, Show)

instance Semigroup Failure where
    f@(Failure at reasons) <> f'@(Failure at' reasons') =
        case compare at at' of
            GT -> f
            LT -> f'
            EQ -> Failure at (reasons <> reasons')

instance Monoid Failure where
    mempty = Failure (-1) mempty

class Input s where
    offset :: s -> Int

newtype Parser s a =
    Parser { runParser :: s -> Result s a }

instance Functor (Parser s) where
    fmap :: (a -> b) -> Parser s a -> Parser s b
    fmap f (Parser run) = Parser $ \s ->
        case run s of
            Result e r -> Result e (fmap f <$> r)

instance Applicative (Parser s) where

    pure :: a -> Parser s a
    pure x = Parser $ \s -> success s x

    (<*>) :: Parser s (a -> b) -> Parser s a -> Parser s b
    pf <*> px = pf >>= \f -> f <$> px

instance Monad (Parser s) where
    return :: a -> Parser s a
    return = pure

    (>>=) :: Parser s a -> (a -> Parser s b) -> Parser s b
    ma >>= f = Parser $ \s ->
        case runParser ma s of
            Result e Nothing        -> Result e Nothing
            Result e (Just (s', a)) -> runParser (f a) s' `after` e

instance Alternative (Parser s) where
    p1 <|> p2 = Parser $ \s ->
        case runParser p1 s of
            Result e Nothing -> runParser p2 s `after` e
            r                -> r

after :: Result s a -> Failure -> Result s a
after (Result e' r) e = Result (e <> e') r

success :: s -> a -> Result s a
success s x = Result mempty (Just (s, x))

failure :: Input s => [Reason] -> s -> Result s a
failure reasons s = Result (Failure (offset s) (S.fromList reasons)) Nothing

-- | Fail without saying what was expected.
noMatch :: Input s => Parser s a
noMatch = Parser (failure [])

because :: Input s => ByteString -> Parser s a
because why = Parser (failure [Because why])

-- | What was expected, if a parser fails at its first input.
(<?>) :: Input s => Parser s a -> ByteString -> Parser s a
p <?> what = Parser $ \s ->
    case runParser p s of
        Result (Failure at _) Nothing | at <= offset s -> failure [Expected what] s
        r                                              -> r

infixl 2 <?>

many :: Parser s a -> Parser s (Vector a)
many p = Parser $
    let loop acc e s =
          case runParser p s of
            Result e' Nothing        -> Result (e <> e') (Just (s, build acc))
            Result e' (Just (s', x)) -> loop (acc <> singleton x) (e <> e') s'
    in loop empty mempty

-- | Why a parse failed, with a description of what's where it did.
renderFailure :: ByteString -> Set Reason -> ByteString
renderFailure found reasons
    | why : _ <- [ w | Because w <- S.toList reasons ] = why
    | null expected                                    = unexpected
    | otherwise = unexpected <> ": expected " <> alternatives expected

    where
    unexpected = "unexpected " <> found
    expected   = [ w | Expected w <- S.toList reasons ]

    alternatives = \case
        a : as -> a <> foldMap (", " <>) (take (length as - 1) as) <> foldMap (" or " <>) (drop (length as - 1) as)
        []     -> ""

data ParseState =
    ParseState { ps_tokens     :: !(Vector Token)
               , ps_pos        :: !Int
               , ps_positions  :: !(Vector Int)
               , ps_places     :: !(Vector Pos)
                 -- ^ each token's, and then the end of the input's
               , ps_lineStarts :: !IntSet
               , ps_blocks     :: !IntSet
               } deriving (Eq, Show)

instance Input ParseState where
    offset = ps_pos

-- | Where the next token is.
here :: Parser ParseState Pos
here = Parser $ \ps -> success ps (ps_places ps ! ps_pos ps)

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
        Nothing  -> failure [] ps
        Just col -> success ps col

satisfying :: (ParseState -> Bool) -> Parser ParseState ()
satisfying p = Parser $ \ps ->
    if p ps
        then success ps ()
        else failure [] ps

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
    in case runParser p ps { ps_blocks = blocks } of
        Result e r -> Result e ((\(ps', x) -> (ps' { ps_blocks = enclosing }, x)) <$> r)

-- | At the first token of a line, in the column of a block we're in.
startsBlockLine :: ParseState -> Bool
startsBlockLine ps = firstOnLine && any (`IS.member` ps_blocks ps) (getColumn ps)

    where
    firstOnLine = lineStart (ps_pos ps) /= lineStart (ps_pos ps - 1)
    lineStart n = ps_positions ps !? n >>= \pos -> IS.lookupLE pos (ps_lineStarts ps)

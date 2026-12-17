module Parse.Lex ( runLexer
                 ) where

import Parse.Parser
import Parse.Token
import Transform.Names (isSymbolChar)

import           Data.ByteString             (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Char                   (isAlphaNum, isDigit, isLower, isSpace, isUpper)
import           Data.Foldable               (toList)
import           Data.Vector                 (Vector)
import qualified Data.Vector as V

data LexState =
    LexState { ls_source :: !ByteString
             , ls_pos    :: !Int
             } deriving Show

runLexer :: ByteString -> Either ByteString (Vector Int, Vector Token)
runLexer = runLexer' lexer

runLexer' :: Parser LexState a -> ByteString -> Either ByteString a
runLexer' p s =
    let ps = LexState { ls_source = s
                      , ls_pos    = 0
                      }
    in
    case runParser p ps of
        Left l -> Left l
        Right (s', x) | ls_pos s' == BS.length (ls_source s') -> Right x
                      | otherwise                             -> Left $ "Leftover input: " <> C8.pack (show s')

lexer :: Parser LexState (Vector Int, Vector Token)
lexer = do
    (positions, tokens) <- V.unzip <$> many nextPositionedToken
    whitespace
    pure (positions, disambiguateNegation tokens)

parseToken :: Parser LexState Token
parseToken = keyword
         <|> bracket
         <|> symbol
         <|> litWord
         <|> litInt
         <|> (TLitString <$> litString)
         <|> variable
         <|> qualifiedVariable
         <|> qualifiedSymbol
         <|> qualifiedConstructor
         <|> constructor

    where
    keyword :: Parser LexState Token
    keyword = positioned TImport   (string "import"   <* notFollowedBy isAlphaNum)
          <|> positioned TExport   (string "export"   <* notFollowedBy isAlphaNum)
          <|> positioned TForeign  (string "foreign"  <* notFollowedBy isAlphaNum)
          <|> positioned TClass    (string "class"    <* notFollowedBy isAlphaNum)
          <|> positioned TInstance (string "instance" <* notFollowedBy isAlphaNum)
          <|> positioned TLet      (string "let"      <* notFollowedBy isAlphaNum)
          <|> positioned TIn       (string "in"       <* notFollowedBy isAlphaNum)
          <|> positioned TIf       (string "if"       <* notFollowedBy isAlphaNum)
          <|> positioned TThen     (string "then"     <* notFollowedBy isAlphaNum)
          <|> positioned TElse     (string "else"     <* notFollowedBy isAlphaNum)
          <|> positioned TCase     (string "case"     <* notFollowedBy isAlphaNum)
          <|> positioned TOf       (string "of"       <* notFollowedBy isAlphaNum)
          <|> positioned TWild     (string "_"        <* notFollowedBy isAlphaNum)

    bracket :: Parser LexState Token
    bracket = positioned TComma  (string ",")
          <|> positioned TLambda (string "\\")
          <|> positioned TDot    (string ".")
          <|> positioned TLParen (string "(")
          <|> positioned TRParen (string ")")
          <|> positioned TLBrace (string "{")
          <|> positioned TRBrace (string "}")

    symbol :: Parser LexState Token
    symbol = classify <$> symbolRun

    classify = \case
        "="  -> TEq
        ":"  -> TColon
        "|"  -> TPipe
        "->" -> TArr
        "=>" -> TFatArr
        "-"  -> TMinus
        run  -> TSymbol run

    litWord :: Parser LexState Token
    litWord = TLitWord <$> integer <* string "w" <* notFollowedBy isAlphaNum

    litInt :: Parser LexState Token
    litInt = TLitInt <$> integer -- TODO not followed by ., etc.

    variable :: Parser LexState Token
    variable = TLowerStart <$> lowerStart

    constructor :: Parser LexState Token
    constructor = TUpperStart <$> upperStart

    qualifiedVariable :: Parser LexState Token
    qualifiedVariable = TQualLower <$> qualified lowerStart

    qualifiedSymbol :: Parser LexState Token
    qualifiedSymbol = TQualSymbol <$> qualified symbolName

    symbolName = symbolRun >>= \run -> case classify run of
        TSymbol s -> pure s
        _         -> Parser (const (Left "syntax, not a symbol"))

    qualifiedConstructor :: Parser LexState Token
    qualifiedConstructor = TQualUpper <$> qualified upperStart

nextPositionedToken :: Parser LexState (Int, Token)
nextPositionedToken = do
    whitespace
    pos <- getPosition
    t   <- parseToken
    pure (pos, t)

whitespace :: Parser LexState ()
whitespace = spaces <* many (comment *> spaces)

    where
    spaces  = pDropWhile isSpace
    comment = string "--" *> pDropWhile (`notElem` ("\r\n" :: String))

getPosition :: Parser LexState Int
getPosition = Parser $ \ps -> Right (ps, ls_pos ps)

-- | Whether each minus subtracts or negates, from the token before it.
disambiguateNegation :: Vector Token -> Vector Token
disambiguateNegation tokens = V.zipWith minus (V.cons TAmbiguous tokens) tokens

    where
    minus prev = \case
        TMinus | endsExpression prev   -> TMinus
               | beforeExpression prev -> TNegate
               | otherwise             -> TAmbiguous
        t                              -> t

    endsExpression = \case
        TRParen       -> True
        TLitInt _     -> True
        TLitWord _    -> True
        TLitString _  -> True
        TLowerStart _ -> True
        TUpperStart _ -> True
        TQualLower _  -> True
        TQualUpper _  -> True
        TWild         -> True
        _             -> False

    beforeExpression = \case
        TSymbol _     -> True
        TQualSymbol _ -> True
        t             -> t `elem` [TMinus, TEq, TArr, TDot, TLParen, TComma, TIn, TIf, TThen, TElse, TCase, TOf]

pDropWhile :: (Char -> Bool) -> Parser LexState ()
pDropWhile p = Parser $ \ls -> f ls (ls_pos ls)
    where
    f ls pos
        | pos >= BS.length (ls_source ls) = Right (ls {ls_pos = pos}, ())
        | p (C8.index (ls_source ls) pos) = f ls (pos + 1)
        | otherwise                       = Right (ls {ls_pos = pos}, ())

notFollowedBy :: (Char -> Bool) -> Parser LexState ()
notFollowedBy p = Parser $ \ls ->
    let source = ls_source ls
        pos    = ls_pos ls
    in
    if pos >= BS.length source
        then pure (ls, ())
        else if p (C8.index source pos)
                 then Left "was followed by predicate"
                 else pure (ls, ())

string :: ByteString -> Parser LexState ()
string bs = Parser $ \ps ->
    let len  = BS.length bs
        pos' = ls_pos ps + len
        some = BS.take len . BS.drop (ls_pos ps) . ls_source $ ps
    in
    if pos' > BS.length (ls_source ps)
        then Left "Insufficient input"
        else if bs == some
                 then Right (ps { ls_pos = pos' }, ())
                 else Left "String mismatch"

positioned :: Functor f => b -> f a -> f b
positioned t s = t <$ s

alphaNumStartWith :: (Char -> Bool) -> Parser LexState ByteString
alphaNumStartWith p = Parser $ \ls ->
    let some = C8.takeWhile isAlphaNum . BS.drop (ls_pos ls) $ ls_source ls
        len  = C8.length some
    in if len == 0
           then Left "Expected alphaNum for alphaNumStartWith"
           else
               if p (C8.head some)
                   then Right (ls { ls_pos = ls_pos ls + len }, some)
                   else Left "Unexpected alphaNumStartWith"

litString :: Parser LexState ByteString
litString = BS.concat . toList <$> (string "\"" *> many (escape <|> plain)) <* string "\""

    where
    plain = takeWhile1 "string characters" (`notElem` ("\"\\" :: String))

    escape = ("\"" <$ string "\\\"")
         <|> ("\\" <$ string "\\\\")
         <|> ("\n" <$ string "\\n")
         <|> ("\t" <$ string "\\t")
         <|> ("\r" <$ string "\\r")

qualified :: Parser LexState ByteString -> Parser LexState ByteString
qualified name = (\m n -> m <> "." <> n) <$> upperStart <* string "." <*> (qualified name <|> name)

lowerStart :: Parser LexState ByteString
lowerStart = alphaNumStartWith isLower

upperStart :: Parser LexState ByteString
upperStart = alphaNumStartWith isUpper

integer :: Parser LexState Integer
integer = read . C8.unpack <$> digits

digits :: Parser LexState ByteString
digits = takeWhile1 "digits" isDigit

-- | All the symbol characters in a row, except that a longer run can't end
-- with a minus, so x=-1 is x = -1, or have a comment in it.
symbolRun :: Parser LexState ByteString
symbolRun = takeSome "a symbol" (C8.dropWhileEnd (== '-') . fst . BS.breakSubstring "--" . C8.takeWhile isSymbolChar)
        <|> ("-" <$ string "-")

takeWhile1 :: ByteString -> (Char -> Bool) -> Parser LexState ByteString
takeWhile1 what p = takeSome what (C8.takeWhile p)

-- | What a function takes from the start of the remaining input.
takeSome :: ByteString -> (ByteString -> ByteString) -> Parser LexState ByteString
takeSome what start = Parser $ \ls ->
    let some = start . BS.drop (ls_pos ls) $ ls_source ls
    in
    if BS.null some
        then Left ("Expected " <> what)
        else Right (ls { ls_pos = ls_pos ls + BS.length some }, some)

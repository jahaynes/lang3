module Parse.Lex ( runLexer
                 ) where

import Parse.Parser
import Parse.Token
import Transform.Names (isSymbolChar)

import           Data.ByteString             (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import           Data.Char                   (isAlphaNum, isDigit, isLower, isSpace, isUpper, ord)
import           Data.Foldable               (toList)
import           Data.Vector                 (Vector)
import qualified Data.Vector as V
import           Numeric                     (showHex)

data LexState =
    LexState { ls_source :: !ByteString
             , ls_pos    :: !Int
             } deriving Show

instance Input LexState where
    offset = ls_pos

-- | Each token's position and the tokens, or where the lexer stopped, and why.
runLexer :: ByteString -> Either (Int, ByteString) (Vector Int, Vector Token)
runLexer source =
    case runParser lexer (LexState source 0) of
        Result _ (Just (s, x)) | ls_pos s == BS.length source -> Right x
        Result (Failure at reasons) _                         -> Left (at, renderFailure (found at) reasons)

    where
    found at = case C8.uncons (BS.drop at source) of
        Nothing                         -> "end of input"
        Just (c, _) | c < '\DEL'        -> "character " <> C8.pack (show c)
                    | otherwise         -> "byte 0x" <> C8.pack (showHex (ord c) "")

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
          <|> positioned TView     (string "view"     <* notFollowedBy isAlphaNum)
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
        "@"  -> TAt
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
        _         -> noMatch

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
getPosition = Parser $ \ls -> success ls (ls_pos ls)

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
        t             -> t `elem` [TMinus, TEq, TArr, TDot, TLParen, TComma, TIn, TIf, TThen, TElse, TCase, TView, TOf]

pDropWhile :: (Char -> Bool) -> Parser LexState ()
pDropWhile p = Parser $ \ls -> f ls (ls_pos ls)
    where
    f ls pos
        | pos >= BS.length (ls_source ls) = success ls { ls_pos = pos } ()
        | p (C8.index (ls_source ls) pos) = f ls (pos + 1)
        | otherwise                       = success ls { ls_pos = pos } ()

notFollowedBy :: (Char -> Bool) -> Parser LexState ()
notFollowedBy p = Parser $ \ls ->
    let source = ls_source ls
        pos    = ls_pos ls
    in
    if pos >= BS.length source
        then success ls ()
        else if p (C8.index source pos)
                 then failure [] ls
                 else success ls ()

string :: ByteString -> Parser LexState ()
string bs = Parser $ \ps ->
    let len  = BS.length bs
        pos' = ls_pos ps + len
        some = BS.take len . BS.drop (ls_pos ps) . ls_source $ ps
    in
    if pos' > BS.length (ls_source ps)
        then failure [] ps
        else if bs == some
                 then success ps { ls_pos = pos' } ()
                 else failure [] ps

positioned :: Functor f => b -> f a -> f b
positioned t s = t <$ s

alphaNumStartWith :: (Char -> Bool) -> Parser LexState ByteString
alphaNumStartWith p = Parser $ \ls ->
    let some = C8.takeWhile isAlphaNum . BS.drop (ls_pos ls) $ ls_source ls
        len  = C8.length some
    in if len == 0
           then failure [] ls
           else
               if p (C8.head some)
                   then success ls { ls_pos = ls_pos ls + len } some
                   else failure [] ls

litString :: Parser LexState ByteString
litString = BS.concat . toList <$> (string "\"" *> many (escape <|> plain)) <* (string "\"" <?> "\" to end the string")

    where
    plain = takeWhile1 (`notElem` ("\"\\" :: String))

    escape = ("\"" <$ string "\\\"")
         <|> ("\\" <$ string "\\\\")
         <|> ("\n" <$ string "\\n")
         <|> ("\t" <$ string "\\t")
         <|> ("\r" <$ string "\\r")
         <|> unknownEscape

    unknownEscape = Parser $ \ls -> case runParser (string "\\") ls of
        Result e Nothing -> Result e Nothing
        _                -> failure [Because "unknown escape in a string: there's \\\", \\\\, \\n, \\t and \\r"] ls

qualified :: Parser LexState ByteString -> Parser LexState ByteString
qualified name = (\m n -> m <> "." <> n) <$> upperStart <* string "." <*> (qualified name <|> name)

lowerStart :: Parser LexState ByteString
lowerStart = alphaNumStartWith isLower

upperStart :: Parser LexState ByteString
upperStart = alphaNumStartWith isUpper

integer :: Parser LexState Integer
integer = read . C8.unpack <$> digits

digits :: Parser LexState ByteString
digits = takeWhile1 isDigit

-- | All the symbol characters in a row, except that a longer run can't end
-- with a minus, so x=-1 is x = -1, or have a comment in it.
symbolRun :: Parser LexState ByteString
symbolRun = takeSome (C8.dropWhileEnd (== '-') . fst . BS.breakSubstring "--" . C8.takeWhile isSymbolChar)
        <|> ("-" <$ string "-")

takeWhile1 :: (Char -> Bool) -> Parser LexState ByteString
takeWhile1 p = takeSome (C8.takeWhile p)

-- | What a function takes from the start of the remaining input.
takeSome :: (ByteString -> ByteString) -> Parser LexState ByteString
takeSome start = Parser $ \ls ->
    let some = start . BS.drop (ls_pos ls) $ ls_source ls
    in
    if BS.null some
        then failure [] ls
        else success ls { ls_pos = ls_pos ls + BS.length some } some

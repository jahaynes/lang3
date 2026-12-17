module Parse.Expression ( parseBlock
                        , parseExpr
                        , parseFunctionName
                        , parseConName
                        , parseLowerStart
                        , parseNamed
                        , parseSatisfy
                        , parseUpperStart
                        , parseUnit
                        , parseVarName
                        , parameters
                        , token
                        ) where

import Core.Expression
import Core.Module     (boolConstructor, builtin, unitConstructor)
import Parse.Parser
import Parse.Token
import Transform.Names (ignoredParam, unitParam)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Foldable         (toList)
import           Data.Functor ((<&>))
import           Data.Maybe            (isJust)
import           Data.Vector           ((!?))

data Line = Bare (Expr () ByteString)
          | Binding (Expr () ByteString -> Expr () ByteString)

parseBlock :: Parser ParseState (Expr () ByteString)
parseBlock = parseLines1 parseLine >>= \(l, ls) -> block (l:ls)

    where
    block = \case
        [Bare e]          -> pure e
        Bare e       : ls -> andThen (PDataCon (builtin unitConstructor) []) e <$> block ls
        Binding bind : ls -> bind <$> block ls
        []                -> Parser (const (Left "a block must end in an expression"))

parseLine :: Parser ParseState Line
parseLine = letLine <|> (Bare <$> parseExpr)

    where
    letLine = do
        bind <- token TLet *> parseBinding
        letIn bind <|> pure (Binding bind)

    letIn bind = Bare . bind <$> (token TIn *> parseExpr)

andThen :: Pattern ByteString -> Expr () ByteString -> Expr () ByteString -> Expr () ByteString
andThen p e rest = Case () e [(p, rest)]

-- | How tightly a symbol binds, loosest first, which is up to its first
-- character, or two for <>. Comparisons don't chain.
data Level = Disjunction | Conjunction | Comparison | Other | Joining | Addition | Multiplication | Power
    deriving Eq

level :: ByteString -> Level
level s
    | s `elem` ["==", "/=", "<", "<=", ">", ">="] = Comparison
    | "<>" `C8.isPrefixOf` s = Joining
    | otherwise = case C8.take 1 s of
        "|" -> Disjunction
        "&" -> Conjunction
        "+" -> Addition
        "-" -> Addition
        "*" -> Multiplication
        "/" -> Multiplication
        "%" -> Multiplication
        "^" -> Power
        _   -> Other

parseExpr :: Parser ParseState (Expr () ByteString)
parseExpr = disjunction

    where
    disjunction    = leftAssoc conjunction    (parseInfix Disjunction)
    conjunction    = leftAssoc comparison     (parseInfix Conjunction)
    other          = leftAssoc joining        (parseInfix Other)
    joining        = rightAssoc addition      (parseInfix Joining)
    addition       = leftAssoc multiplication (parseInfix Addition <|> minus)
    multiplication = leftAssoc power          (parseInfix Multiplication)
    power          = rightAssoc parseApply    (parseInfix Power)

    comparison = do
        x <- other
        (parseInfix Comparison <*> pure x <*> other) <|> pure x

    minus = BinOp () Minus <$ satisfying (not . startsBlockLine) <* token TMinus

type Infix = Expr () ByteString -> Expr () ByteString -> Expr () ByteString

parseInfix :: Level -> Parser ParseState Infix
parseInfix l = infixCall <$> parseSymbolWhere ((== l) . level . snd . C8.breakEnd (== '.'))

-- | x == y is (==) x y, unless the symbol is built in.
infixCall :: ByteString -> Infix
infixCall s = case lookup s builtinSymbols of
    Just op -> BinOp () op
    Nothing -> \x y -> App () (Term (Var () s)) [x, y]

parseSymbolWhere :: (ByteString -> Bool) -> Parser ParseState ByteString
parseSymbolWhere p = parseSatisfy "symbol" $ \case
    TSymbol s     | p s -> Just s
    TQualSymbol s | p s -> Just s
    _                   -> Nothing

leftAssoc :: Parser ParseState (Expr () ByteString)
          -> Parser ParseState Infix
          -> Parser ParseState (Expr () ByteString)
leftAssoc operand symbol = do
    x  <- operand
    ys <- many ((,) <$> symbol <*> operand)
    pure $ foldl' (\e (f, y) -> f e y) x ys

rightAssoc :: Parser ParseState (Expr () ByteString)
           -> Parser ParseState Infix
           -> Parser ParseState (Expr () ByteString)
rightAssoc operand symbol = do
    x <- operand
    (symbol <*> pure x <*> rightAssoc operand symbol) <|> pure x

parseApply :: Parser ParseState (Expr () ByteString)
parseApply = parseCase <|> parseApp

    where
    parseApp =
        parseWhileColumns1 MoreRight parseNonApply <&>
            \(f, xs) ->
                case (f, xs) of
                    (_, [])              -> f
                    (DataCon () c [], _) -> DataCon () c xs
                    _                    -> App () f xs

parseCase :: Parser ParseState (Expr () ByteString)
parseCase = do
    scrut     <- token TCase *> parseExpr <* token TOf
    (a, alts) <- parseAlternatives1 parseAlt
    pure $ Case () scrut (a : alts)

    where
    parseAlt = do
        p <- parsePattern
        e <- token TArr *> parseBlock
        pure (p, e)

parsePattern :: Parser ParseState (Pattern ByteString)
parsePattern = conApp <|> parseAtomicPattern
    where
    conApp = do
        c  <- parseConName
        ps <- many parseAtomicPattern
        pure $ PDataCon c (toList ps)

parseAtomicPattern :: Parser ParseState (Pattern ByteString)
parseAtomicPattern = wild
                 <|> (PVar <$> parseLowerStart)
                 <|> (PDataCon <$> parseConName <*> pure [])
                 <|> (PDataCon (builtin unitConstructor) [] <$ parseUnit)
                 <|> literal
                 <|> (token TLParen *> parsePattern <* token TRParen)
    where
    wild = PWild <$ token TWild

    literal = do
        lit <- parseLiteral
        case lit of
            Term (LitInt n)  -> pure (PLitInt n)
            Term (LitWord n) -> pure (PLitWord n)
            _                -> Parser (const (Left "not a pattern literal"))

parseNonApply :: Parser ParseState (Expr () ByteString)
parseNonApply = parseLet
            <|> parseIf
            <|> parseLambda
            <|> parseTerm
            <|> parseParen

parseLet :: Parser ParseState (Expr () ByteString)
parseLet = token TLet *> parseBinding <*> (token TIn *> parseExpr)

parseBinding :: Parser ParseState (Expr () ByteString -> Expr () ByteString)
parseBinding = discard <|> named

    where
    discard = andThen PWild <$> (token TWild *> token TEq *> parseBlock)

    named = do
        (f, xs) <- parseNamed
        _       <- if isJust (lookup f builtinSymbols) then Parser (const (Left "built in")) else pure ()
        e       <- token TEq *> parseBlock
        pure $ Let [((), f, parameters xs e)]

parseIf :: Parser ParseState (Expr () ByteString)
parseIf = do
    c <- token TIf   *> parseExpr
    a <- token TThen *> parseBlock
    b <- token TElse *> parseBlock
    pure $ Case () c [ (PDataCon (builtin (boolConstructor True)) [], a)
                     , (PDataCon (builtin (boolConstructor False)) [], b) ]

parseLambda :: Parser ParseState (Expr () ByteString)
parseLambda = do
    (p, ps) <- token TLambda *> parseWhileColumns1 NotLeft parseParam
    body    <- token TDot    *> parseBlock
    pure $ parameters (p:ps) body

data Param = Named ByteString
           | Symbolic ByteString
           | Unit
           | Ignored

parseParam :: Parser ParseState Param
parseParam = (Named <$> parseLowerStart)
         <|> (Unit <$ parseUnit)
         <|> (Ignored <$ token TWild)

-- | A name being defined, and its parameters.
parseNamed :: Parser ParseState (ByteString, [Param])
parseNamed = parseWhileColumns1 MoreRight (parseParam <|> (Symbolic <$> parseSymbolName)) >>= \case
    (_, ps) | not (null [ s | Symbolic s <- ps ]) -> Parser (const (Left "a parameter can't be a symbol"))
    (Named f, ps)    -> pure (f, ps)
    (Symbolic f, ps) -> pure (f, ps)
    (Unit, _)        -> Parser (const (Left "() can't be defined"))
    (Ignored, _)     -> Parser (const (Left "_ can't be defined"))

-- | A function's name where it's defined: f, or (==).
parseFunctionName :: Parser ParseState ByteString
parseFunctionName = parseLowerStart <|> parseSymbolName

parseSymbolName :: Parser ParseState ByteString
parseSymbolName = token TLParen *> parseSatisfy "symbol" name <* token TRParen
    where
    name = \case
        TSymbol s -> Just s
        _         -> Nothing

-- | A () parameter is matched against (), so that's its type.
parameters :: [Param] -> Expr () ByteString -> Expr () ByteString
parameters [] body = body
parameters ps body = Lam () (zipWith name [0 ..] ps) (foldr match body (zip [0 ..] ps))

    where
    name n = \case
        Named v    -> v
        Symbolic v -> v
        Unit       -> unitParam n
        Ignored    -> ignoredParam n

    match (n, Unit) e = Case () (Term (Var () (unitParam n))) [(PDataCon (builtin unitConstructor) [], e)]
    match _         e = e

parseTerm :: Parser ParseState (Expr () ByteString)
parseTerm = parseLiteral <|> parseVariable <|> parseConstructor <|> parseHole

parseLiteral :: Parser ParseState (Expr () ByteString)
parseLiteral = Term <$> parseLitString
                    <|> parseLitWord
                    <|> parseLitInt

    where
    parseLitString :: Parser ParseState (Term () ByteString)
    parseLitString = parseSatisfy "string" f
        where
        f (TLitString s) = Just (LitString s)
        f _              = Nothing

    parseLitWord :: Parser ParseState (Term () ByteString)
    parseLitWord = parseSatisfy "word" $ \case
        TLitWord n -> Just (LitWord (fromIntegral n))
        _          -> Nothing

    parseLitInt :: Parser ParseState (Term () ByteString)
    parseLitInt = pos <|> neg

        where
        pos = parseSatisfy "integer" (literal id)
        neg = parseNegate *> parseSatisfy "integer" (literal negate)

        -- The smallest Int is only in range once it's negated.
        literal sign = \case
            TLitInt n | inRange (sign n) -> Just (LitInt (fromInteger (sign n)))
            _                            -> Nothing

        inRange n = n >= toInteger (minBound :: Int) && n <= toInteger (maxBound :: Int)

        parseNegate :: Parser ParseState ()
        parseNegate = token TNegate
                  <|> (satisfying startsBlockLine *> (token TMinus <|> token TAmbiguous))

parseVariable :: Parser ParseState (Expr () ByteString)
parseVariable = (Term . Var () <$> parseVarName)
            <|> (token TLParen *> symbol <* token TRParen)

    where
    symbol = (function <$> parseSymbolWhere (const True))
         <|> (wrap (BinOp () Minus) <$ token TNegate)

    function s | isJust (lookup s builtinSymbols) = wrap (infixCall s)
               | otherwise                        = Term (Var () s)

    -- A built in symbol isn't a function until it's made one.
    wrap f = Lam () ["x", "y"] (f (Term (Var () "x")) (Term (Var () "y")))

-- | Before an arrow it's the next alternative's pattern.
parseHole :: Parser ParseState (Expr () ByteString)
parseHole = Term (Var () hole) <$ token TWild <* satisfying (\ps -> ps_tokens ps !? ps_pos ps /= Just TArr)

parseConstructor :: Parser ParseState (Expr () ByteString)
parseConstructor = (\c -> DataCon () c []) <$> (parseConName <|> (builtin unitConstructor <$ parseUnit))

parseParen :: Parser ParseState (Expr () ByteString)
parseParen = token TLParen *> parseExpr <* token TRParen

parseLowerStart :: Parser ParseState ByteString
parseLowerStart = parseSatisfy "lowerStart" f
    where
    f (TLowerStart x) = Just x
    f               _ = Nothing

parseUpperStart :: Parser ParseState ByteString
parseUpperStart = parseSatisfy "upperStart" f
    where
    f (TUpperStart x) = Just x
    f               _ = Nothing

parseUnit :: Parser ParseState ()
parseUnit = token TLParen *> token TRParen

parseVarName :: Parser ParseState ByteString
parseVarName = parseSatisfy "variable" $ \case
    TLowerStart x -> Just x
    TQualLower x  -> Just x
    _             -> Nothing

parseConName :: Parser ParseState ByteString
parseConName = parseSatisfy "constructor" $ \case
    TUpperStart x -> Just x
    TQualUpper x  -> Just x
    _             -> Nothing

parseSatisfy :: ByteString
             -> (Token -> Maybe a)
             -> Parser ParseState a
parseSatisfy n p = Parser f
    where
    f ps@ParseState { ps_tokens = tokens, ps_pos = pos }

        | pos == length tokens =
            Left $ "no more tokens for " <> n

        | otherwise =
            case tokens !? pos of
                Nothing -> Left "Failed index"
                Just t  ->
                    case p t of
                        Nothing -> Left $ "Not a " <> n
                        Just r  -> Right (ps {ps_pos = pos + 1}, r)

token :: Token -> Parser ParseState ()
token tok =
    parseSatisfy (C8.pack $ show tok) $ \t ->
        if t == tok
            then Just ()
            else Nothing

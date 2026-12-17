module Parse.Expression ( knownSymbols
                        , parseBlock
                        , parseExpr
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

parseExpr :: Parser ParseState (Expr () ByteString)
parseExpr = parseBoolOr

parseBoolOr :: Parser ParseState (Expr () ByteString)
parseBoolOr = leftAssoc parseBoolAnd (parseSymbol disjunction)

parseBoolAnd :: Parser ParseState (Expr () ByteString)
parseBoolAnd = leftAssoc parseComp (parseSymbol conjunction)

parseComp :: Parser ParseState (Expr () ByteString)
parseComp = do
    x <- parseSum
    (BinOp () <$> parseSymbol comparison <*> pure x <*> parseSum) <|> pure x

parseSum :: Parser ParseState (Expr () ByteString)
parseSum = leftAssoc parseProduct (parseSymbol addition <|> minus)

    where
    minus = Minus <$ satisfying (not . startsBlockLine) <* token TMinus

parseProduct :: Parser ParseState (Expr () ByteString)
parseProduct = leftAssoc parseApply (parseSymbol multiplication)

disjunction, conjunction, comparison, addition, multiplication :: [(ByteString, Op)]
disjunction    = [("||", Or)]
conjunction    = [("&&", And)]
comparison     = [("==", Equals), ("/=", NotEquals), ("<", Lt), ("<=", LtEq), (">", Gt), (">=", GtEq)]
addition       = [("+", Plus)]
multiplication = [("*", Times), ("/", Div)]

knownSymbols :: [ByteString]
knownSymbols = map fst (concat [disjunction, conjunction, comparison, addition, multiplication])

parseSymbol :: [(ByteString, Op)] -> Parser ParseState Op
parseSymbol symbols = parseSatisfy "symbol" $ \case
    TSymbol s -> lookup s symbols
    _         -> Nothing

leftAssoc :: Parser ParseState (Expr () ByteString)
          -> Parser ParseState Op
          -> Parser ParseState (Expr () ByteString)
leftAssoc operand op = do
    x  <- operand
    ys <- many ((,) <$> op <*> operand)
    pure $ foldl' (\e (o, y) -> BinOp () o e y) x ys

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
           | Unit
           | Ignored

parseParam :: Parser ParseState Param
parseParam = (Named <$> parseLowerStart)
         <|> (Unit <$ parseUnit)
         <|> (Ignored <$ token TWild)

-- | A name being defined, and its parameters.
parseNamed :: Parser ParseState (ByteString, [Param])
parseNamed = parseWhileColumns1 MoreRight parseParam >>= \case
    (Named f, ps) -> pure (f, ps)
    (Unit, _)     -> Parser (const (Left "() can't be defined"))
    (Ignored, _)  -> Parser (const (Left "_ can't be defined"))

-- | A () parameter is matched against (), so that's its type.
parameters :: [Param] -> Expr () ByteString -> Expr () ByteString
parameters [] body = body
parameters ps body = Lam () (zipWith name [0 ..] ps) (foldr match body (zip [0 ..] ps))

    where
    name n = \case
        Named v -> v
        Unit    -> unitParam n
        Ignored -> ignoredParam n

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
parseVariable = Term . Var () <$> parseVarName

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

module Parse.Expression ( parseExpr
                        , parseConName
                        , parseLowerStart
                        , parseSatisfy
                        , parseUpperStart
                        , parseVarName
                        , token
                        ) where

import Core.Expression
import Parse.Parser
import Parse.Token

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Foldable         (toList)
import           Data.Functor ((<&>))
import           Data.Vector           ((!?))

parseExpr :: Parser ParseState (Expr () ByteString)
parseExpr = parseBoolOr

parseBoolOr :: Parser ParseState (Expr () ByteString)
parseBoolOr = do
    x  <- parseBoolAnd
    ys <- many $ do op <- boolOr
                    y  <- parseBoolAnd
                    pure (op, y)
    pure $ foldl' (\e (o, y) -> BinOp () o e y) x ys

    where
    boolOr :: Parser ParseState Op
    boolOr = parseSatisfy "boolOr" $ \case
                 TOr -> Just Or
                 _   -> Nothing

parseBoolAnd :: Parser ParseState (Expr () ByteString)
parseBoolAnd = do
    x  <- parseComp
    ys <- many $ do op <- boolAnd
                    y  <- parseComp
                    pure (op, y)
    pure $ foldl' (\e (o, y) -> BinOp () o e y) x ys

    where
    boolAnd :: Parser ParseState Op
    boolAnd = parseSatisfy "boolAnd" $ \case
                  TAnd -> Just And
                  _    -> Nothing

parseComp :: Parser ParseState (Expr () ByteString)
parseComp = sumExpr <|> parseSum
    where
    sumExpr = do
        x <- parseSum
        o <- compOp
        y <- parseComp
        pure $ BinOp () o x y

    compOp :: Parser ParseState Op
    compOp = parseSatisfy "compOp" $ \case
                 TEqEq  -> Just Equals
                 TNotEq -> Just NotEquals
                 TLt    -> Just Lt
                 TLtEq  -> Just LtEq
                 TGt    -> Just Gt
                 TGtEq  -> Just GtEq
                 _      -> Nothing

parseSum :: Parser ParseState (Expr () ByteString)
parseSum = do
    x  <- parseProduct
    ys <- many $ do op <- sumOp
                    y  <- parseProduct
                    pure (op, y)
    pure $ foldl' (\e (o, y) -> BinOp () o e y) x ys

    where
    sumOp :: Parser ParseState Op
    sumOp = parseSatisfy "sumOp" $ \case
                TPlus  -> Just Plus
                TMinus -> Just Minus
                _      -> Nothing

parseProduct :: Parser ParseState (Expr () ByteString)
parseProduct = do
    x  <- parseApply
    ys <- many $ do op <- mulOp
                    y  <- parseApply
                    pure (op, y)
    pure $ foldl' (\e (o, y) -> BinOp () o e y) x ys

    where
    mulOp :: Parser ParseState Op
    mulOp = parseSatisfy "mulOp" $ \case
                TMul -> Just Times
                TDiv -> Just Div
                _    -> Nothing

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
    (a, alts) <- parseWhileColumns1 NotLeft parseAlt
    pure $ Case () scrut (a : alts)

    where
    parseAlt = do
        p <- parsePattern
        e <- token TArr *> parseExpr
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
                 <|> literal
                 <|> (token TLParen *> parsePattern <* token TRParen)
    where
    wild = PWild <$ token TWild

    literal = do
        lit <- parseLiteral
        case lit of
            Term (LitInt n)  -> pure (PLitInt n)
            _                -> Parser (const (Left "not a pattern literal"))

parseNonApply :: Parser ParseState (Expr () ByteString)
parseNonApply = parseLet
            <|> parseIf
            <|> parseLambda
            <|> parseTerm
            <|> parseParen

parseLet :: Parser ParseState (Expr () ByteString)
parseLet = do
    (f,xs) <- token TLet *> parseWhileColumns1 MoreRight parseLowerStart
    e1     <- token TEq  *> parseExpr
    e2     <- token TIn  *> parseExpr
    pure $ case xs of
        [] -> Let [((), f,           e1)] e2
        _  -> Let [((), f, Lam () xs e1)] e2

parseIf :: Parser ParseState (Expr () ByteString)
parseIf = do
    c <- token TIf   *> parseExpr
    a <- token TThen *> parseExpr
    b <- token TElse *> parseExpr
    pure $ Case () c [ (PDataCon "Core.True"  [], a)
                     , (PDataCon "Core.False" [], b) ]

parseLambda :: Parser ParseState (Expr () ByteString)
parseLambda = do
    (v, vs) <- token TLambda *> parseWhileColumns1 NotLeft parseLowerStart
    body    <- token TDot    *> parseExpr
    pure $ Lam () (v:vs) body

parseTerm :: Parser ParseState (Expr () ByteString)
parseTerm = parseLiteral <|> parseVariable <|> parseConstructor

parseLiteral :: Parser ParseState (Expr () ByteString)
parseLiteral = Term <$> parseLitString
                    <|> parseLitInt

    where
    parseLitString :: Parser ParseState (Term () ByteString)
    parseLitString = parseSatisfy "string" f
        where
        f (TLitString s) = Just (LitString s)
        f _              = Nothing

    parseLitInt :: Parser ParseState (Term () ByteString)
    parseLitInt = pos <|> neg

        where
        pos = parseSatisfy "integer" isInt
        neg = do
            parseNegate
            ji <- parseSatisfy "integer" isInt
            case ji of
                LitInt i -> pure $ LitInt (-i)
                _        -> error "isInt returned non-int"

        isInt (TLitInt i) = Just (LitInt $ fromIntegral i)  -- TODO - right place for cast?
        isInt           _ = Nothing

        parseNegate :: Parser ParseState ()
        parseNegate = parseSatisfy "negate" f
            where
            f TNegate = Just ()
            f       _ = Nothing

parseVariable :: Parser ParseState (Expr () ByteString)
parseVariable = Term . Var () <$> parseVarName

parseConstructor :: Parser ParseState (Expr () ByteString)
parseConstructor = (\c -> DataCon () c []) <$> parseConName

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
    f ps@(ParseState tokens pos _ _)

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

module Parse.Expression ( parseBlock
                        , parseExpr
                        , parseFunctionName
                        , parseConName
                        , parseLowerStart
                        , parseNamed
                        , parseSatisfy
                        , parseUpperStart
                        , parseTupleName
                        , parseUnit
                        , parseVarName
                        , parameters
                        , token
                        ) where

import Core.Expression
import Core.Module     (arenaAt, arenaNew, boolConstructor, builtin, tupleConstructor, unitConstructor)
import Core.Position   (Pos)
import Parse.Parser
import Parse.Token
import Transform.Names (ignoredParam, unitParam)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Foldable         (toList)
import           Data.Maybe            (isJust)
import           Data.Vector           ((!?))

data Line = Bare Pos (Expr Pos ByteString)
          | Binding (Expr Pos ByteString -> Expr Pos ByteString)

parseBlock :: Parser ParseState (Expr Pos ByteString)
parseBlock = parseLines1 parseLine >>= \(l, ls) -> block (l:ls)

    where
    block = \case
        [Bare _ e]        -> pure e
        Bare p e     : ls -> andThen p (PDataCon (builtin unitConstructor) []) e <$> block ls
        Binding bind : ls -> bind <$> block ls
        []                -> because "a block must end in an expression"

parseLine :: Parser ParseState Line
parseLine = letLine <|> allocatorLine <|> (Bare <$> here <*> parseExpr)

    where
    -- @tmp, for the rest of the block.
    allocatorLine = do
        col      <- parseColumn
        (p, tmp) <- parseAt
        let new = App p (Term (Var p (builtin arenaNew))) [DataCon p (builtin unitConstructor) []]
        (satisfying (any (> col) . getColumn) *> parseNonApply
                *> because "`@` at the start of a line makes an allocator, so it has to be on a line of its own")
            <|> pure (Binding (Let [(p, tmp, new)]))

    letLine = do
        p    <- here
        bind <- token TLet *> parseBinding
        letIn p bind <|> pure (Binding bind)

    letIn p bind = Bare p . bind <$> (token TIn *> parseExpr)

andThen :: Pos -> Pattern ByteString -> Expr Pos ByteString -> Expr Pos ByteString -> Expr Pos ByteString
andThen pos p e rest = Case pos e [(p, rest)]

-- | How tightly a symbol binds, loosest first, which is up to its first
-- character, or two for <>. >>= is as loose as |>, so that they chain from
-- left to right. Comparisons don't chain.
data Level = Disjunction | Conjunction | Comparison | Other | Joining | Addition | Multiplication | Power
    deriving Eq

level :: ByteString -> Level
level s
    | s `elem` ["==", "/=", "<", "<=", ">", ">="] = Comparison
    | "<>" `C8.isPrefixOf` s = Joining
    | s == ">>=" = Disjunction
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

parseExpr :: Parser ParseState (Expr Pos ByteString)
parseExpr = disjunction

    where
    disjunction    = leftAssoc conjunction    (parseInfix Disjunction)
    conjunction    = leftAssoc comparison     (parseInfix Conjunction)
    other          = leftAssoc joining        (parseInfix Other)
    joining        = rightAssoc addition      (parseInfix Joining)
    addition       = leftAssoc multiplication (parseInfix Addition <|> minus <?> "an operator")
    multiplication = leftAssoc power          (parseInfix Multiplication)
    power          = rightAssoc parseApply    (parseInfix Power)

    comparison = do
        x <- other
        (parseInfix Comparison <*> pure x <*> other) <|> pure x

    minus = (`BinOp` Minus) <$> here <* satisfying (not . startsBlockLine) <* token TMinus

type Infix = Expr Pos ByteString -> Expr Pos ByteString -> Expr Pos ByteString

parseInfix :: Level -> Parser ParseState Infix
parseInfix l = infixCall <$> here <*> parseSymbolWhere ((== l) . level . snd . C8.breakEnd (== '.'))

-- | x == y is (==) x y, unless the symbol is built in.
infixCall :: Pos -> ByteString -> Infix
infixCall p s = case lookup s builtinSymbols of
    Just op -> BinOp p op
    Nothing -> \x y -> App p (Term (Var p s)) [x, y]

parseSymbolWhere :: (ByteString -> Bool) -> Parser ParseState ByteString
parseSymbolWhere p = parseSatisfy "an operator" $ \case
    TSymbol s     | p s -> Just s
    TQualSymbol s | p s -> Just s
    _                   -> Nothing

leftAssoc :: Parser ParseState (Expr Pos ByteString)
          -> Parser ParseState Infix
          -> Parser ParseState (Expr Pos ByteString)
leftAssoc operand symbol = do
    x  <- operand
    ys <- many ((,) <$> symbol <*> operand)
    pure $ foldl' (\e (f, y) -> f e y) x ys

rightAssoc :: Parser ParseState (Expr Pos ByteString)
           -> Parser ParseState Infix
           -> Parser ParseState (Expr Pos ByteString)
rightAssoc operand symbol = do
    x <- operand
    (symbol <*> pure x <*> rightAssoc operand symbol) <|> pure x

parseApply :: Parser ParseState (Expr Pos ByteString)
parseApply = parseCase <|> parseView <|> parseOpen <|> parseApp <?> "an expression"

    where
    parseApp = do
        p       <- here
        (f, xs) <- parseWhileColumns1 MoreRight ((Left <$> parseAt) <|> (Right <$> parseNonApply))
        case (f, xs) of
            (Left _, _)                 -> because "`@` goes after the function it's for, or on a line of its own to make an allocator"
            (Right g, Left (q, a) : ys) -> marked p q a g <$> traverse argument ys
            (Right g, _)                -> call p g <$> traverse argument xs

    call p f xs = case (f, xs) of
        (_, [])             -> f
        (DataCon _ c [], _) -> DataCon p c xs
        _                   -> App p f xs

    -- f @tmp x is (at tmp f) x: see 'TypeSystem.Reach'.
    marked p q a f xs =
        let f' = App q (Term (Var q (builtin arenaAt))) [Term (Var q a), f]
        in if null xs then f' else App p f' xs

    argument = \case
        Right x -> pure x
        Left _  -> because "`@` goes just after the function it's for, before its arguments"

-- | @tmp, and where its name is.
parseAt :: Parser ParseState (Pos, ByteString)
parseAt = (,) <$> here <*> (token TAt *> parseLowerStart)

parseAlt :: Parser ParseState (Pattern ByteString, Expr Pos ByteString)
parseAlt = do
    p <- parsePattern
    e <- token TArr *> parseBlock
    pure (p, e)

parseCase :: Parser ParseState (Expr Pos ByteString)
parseCase = do
    pos       <- here
    scrut     <- token TCase *> parseExpr <* token TOf
    (a, alts) <- parseAlternatives1 parseAlt
    pure $ Case pos scrut (a : alts)

-- | view e of ... leaves e as it is, whichever kind of data it is.
parseView :: Parser ParseState (Expr Pos ByteString)
parseView = matching (token TView) PView "view"

-- | open e of ... uses up something linear. It's an ordinary name anywhere else.
parseOpen :: Parser ParseState (Expr Pos ByteString)
parseOpen = matching (token (TLowerStart "open")) POpen "open"

-- | How it's matched goes all the way down.
matching :: Parser ParseState () -> (ByteString -> [Pattern ByteString] -> Pattern ByteString) -> ByteString -> Parser ParseState (Expr Pos ByteString)
matching keyword constructor name = do
    pos       <- here
    scrut     <- keyword *> parseExpr <* token TOf
    (a, alts) <- parseAlternatives1 parseAlt
    if any (isCon . fst) (a : alts)
        then pure (Case pos scrut [ (whole p, e) | (p, e) <- a : alts ])
        else because (name <> " has to have a pattern with a constructor")
    where
    whole = \case
        PDataCon c ps -> constructor c (map whole ps)
        p             -> p

    isCon = \case
        PDataCon _ _ -> True
        _            -> False

parsePattern :: Parser ParseState (Pattern ByteString)
parsePattern = conApp <|> parseAtomicPattern <?> "a pattern"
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
                 <|> (tuple <$> (token TLParen *> parsePattern) <*> many (token TComma *> parsePattern) <* token TRParen)
                 <?> "a pattern"
    where
    wild = PWild <$ token TWild

    tuple p ps = case toList ps of
        []  -> p
        ps' -> PDataCon (builtin (tupleConstructor (1 + length ps'))) (p : ps')

    literal = do
        lit <- parseLiteral
        case lit of
            Term (LitInt n)  -> pure (PLitInt n)
            Term (LitWord n) -> pure (PLitWord n)
            _                -> because "not a pattern literal"

parseNonApply :: Parser ParseState (Expr Pos ByteString)
parseNonApply = parseLet
            <|> parseIf
            <|> parseLambda
            <|> parseTerm
            <|> parseParen
            <?> "an expression"

parseLet :: Parser ParseState (Expr Pos ByteString)
parseLet = token TLet *> parseBinding <*> (token TIn *> parseExpr)

parseBinding :: Parser ParseState (Expr Pos ByteString -> Expr Pos ByteString)
parseBinding = discard <|> viewing <|> named

    where
    discard = (`andThen` PWild) <$> here <*> (token TWild *> token TEq *> parseBlock)

    -- A function that can have views in it, and that can only be viewed itself.
    viewing = do
        bind <- token TView *> named
        case bind (Term (LitInt 0)) of
            Let [(pos, f, Lam {})] _ -> pure (\body -> bind (Case pos (Term (Var pos f)) [(PViewed, body)]))
            _ -> because "let view is only for a function, which can have views in it: let view f = \\x. ..."

    named = do
        pos     <- here
        (f, xs) <- parseNamed
        _       <- if isJust (lookup f builtinSymbols) then because (f <> " is built in, so it can't be defined") else pure ()
        e       <- token TEq *> parseBlock
        pure $ Let [(pos, f, parameters pos xs e)]

parseIf :: Parser ParseState (Expr Pos ByteString)
parseIf = do
    p <- here
    c <- token TIf   *> parseExpr
    a <- token TThen *> parseBlock
    b <- token TElse *> parseBlock
    pure $ Case p c [ (PDataCon (builtin (boolConstructor True)) [], a)
                     , (PDataCon (builtin (boolConstructor False)) [], b) ]

parseLambda :: Parser ParseState (Expr Pos ByteString)
parseLambda = do
    pos     <- here
    (p, ps) <- token TLambda *> parseWhileColumns1 NotLeft parseParam
    body    <- token TDot    *> parseBlock
    pure $ parameters pos (p:ps) body

data Param = Named ByteString
           | Symbolic ByteString
           | Unit
           | Ignored
           | Viewed Param

parseParam :: Parser ParseState Param
parseParam = named
         <|> (Unit <$ parseUnit)
         <|> ignored
         <|> (Viewed <$> (token TLParen *> token TView *> (named <|> ignored) <* token TRParen))
         <?> "a parameter"
    where
    named   = Named <$> parseLowerStart
    ignored = Ignored <$ token TWild

-- | A name being defined, and its parameters.
parseNamed :: Parser ParseState (ByteString, [Param])
parseNamed = parseWhileColumns1 MoreRight (parseParam <|> (Symbolic <$> parseSymbolName)) >>= \case
    (_, ps) | not (null [ s | Symbolic s <- ps ]) -> because "a parameter can't be a symbol"
    (Named f, ps)    -> pure (f, ps)
    (Symbolic f, ps) -> pure (f, ps)
    (Unit, _)        -> because "() can't be defined"
    (Ignored, _)     -> because "_ can't be defined"
    (Viewed _, _)    -> because "view goes on a parameter, and not on what's being defined"

-- | A function's name where it's defined: f, or (==).
parseFunctionName :: Parser ParseState ByteString
parseFunctionName = parseLowerStart <|> parseSymbolName

parseSymbolName :: Parser ParseState ByteString
parseSymbolName = token TLParen *> parseSatisfy "an operator" name <* token TRParen
    where
    name = \case
        TSymbol s -> Just s
        _         -> Nothing

-- | A () parameter is matched against (), so that's its type. One with a view is matched
-- against 'PViewed', to say so.
parameters :: Pos -> [Param] -> Expr Pos ByteString -> Expr Pos ByteString
parameters _ [] body = body
parameters p ps body = Lam p (zipWith name [0 ..] ps) (foldr match body (zip [0 ..] ps))

    where
    name n = \case
        Named v    -> v
        Symbolic v -> v
        Unit       -> unitParam n
        Ignored    -> ignoredParam n
        Viewed v   -> name n v

    match (n, Unit) e = Case p (Term (Var p (unitParam n))) [(PDataCon (builtin unitConstructor) [], e)]
    match (n, Viewed v) e = Case p (Term (Var p (name n v))) [(PViewed, e)]
    match _         e = e

parseTerm :: Parser ParseState (Expr Pos ByteString)
parseTerm = parseLiteral <|> parseVariable <|> parseConstructor <|> parseHole

parseLiteral :: Parser ParseState (Expr Pos ByteString)
parseLiteral = Term <$> parseLitString
                    <|> parseLitWord
                    <|> parseLitInt

    where
    parseLitString :: Parser ParseState (Term Pos ByteString)
    parseLitString = parseSatisfy "a string" f
        where
        f (TLitString s) = Just (LitString s)
        f _              = Nothing

    parseLitWord :: Parser ParseState (Term Pos ByteString)
    parseLitWord = parseSatisfy "a word" $ \case
        TLitWord n -> Just (LitWord (fromIntegral n))
        _          -> Nothing

    parseLitInt :: Parser ParseState (Term Pos ByteString)
    parseLitInt = pos <|> neg

        where
        pos = parseSatisfy "an integer" (literal id)
        neg = parseNegate *> parseSatisfy "an integer" (literal negate)

        -- The smallest Int is only in range once it's negated.
        literal sign = \case
            TLitInt n | inRange (sign n) -> Just (LitInt (fromInteger (sign n)))
            _                            -> Nothing

        inRange n = n >= toInteger (minBound :: Int) && n <= toInteger (maxBound :: Int)

        parseNegate :: Parser ParseState ()
        parseNegate = token TNegate
                  <|> (satisfying startsBlockLine *> (token TMinus <|> token TAmbiguous))

parseVariable :: Parser ParseState (Expr Pos ByteString)
parseVariable = (var <$> here <*> parseVarName)
            <|> (token TLParen *> symbol <* token TRParen)

    where
    var p = Term . Var p

    symbol = (function <$> here <*> parseSymbolWhere (const True))
         <|> ((\p -> wrap p (BinOp p Minus)) <$> here <* token TNegate)

    function p s | isJust (lookup s builtinSymbols) = wrap p (infixCall p s)
                 | otherwise                        = var p s

    -- A built in symbol isn't a function until it's made one.
    wrap p f = Lam p ["x", "y"] (f (var p "x") (var p "y"))

-- | Before an arrow it's the next alternative's pattern.
parseHole :: Parser ParseState (Expr Pos ByteString)
parseHole = (\p -> Term (Var p hole)) <$> here <* token TWild <* satisfying (\ps -> ps_tokens ps !? ps_pos ps /= Just TArr)

parseConstructor :: Parser ParseState (Expr Pos ByteString)
parseConstructor = (\p c -> DataCon p c []) <$> here <*> (parseConName <|> (builtin unitConstructor <$ parseUnit) <|> (builtin <$> parseTupleName))

parseParen :: Parser ParseState (Expr Pos ByteString)
parseParen = tuple <$> here <*> (token TLParen *> parseExpr) <*> many (token TComma *> parseExpr) <* token TRParen
    where
    tuple p e es = case toList es of
        []  -> e
        es' -> DataCon p (builtin (tupleConstructor (1 + length es'))) (e : es')

parseLowerStart :: Parser ParseState ByteString
parseLowerStart = parseSatisfy "a name" f
    where
    f (TLowerStart x) = Just x
    f               _ = Nothing

parseUpperStart :: Parser ParseState ByteString
parseUpperStart = parseSatisfy "a capitalised name" f
    where
    f (TUpperStart x) = Just x
    f               _ = Nothing

parseUnit :: Parser ParseState ()
parseUnit = token TLParen *> token TRParen

-- | (,), which is what makes a pair, or its type.
parseTupleName :: Parser ParseState ByteString
parseTupleName = (\cs -> tupleConstructor (2 + length cs)) <$> (token TLParen *> token TComma *> many (token TComma)) <* token TRParen

parseVarName :: Parser ParseState ByteString
parseVarName = parseSatisfy "a variable" $ \case
    TLowerStart x -> Just x
    TQualLower x  -> Just x
    _             -> Nothing

parseConName :: Parser ParseState ByteString
parseConName = parseSatisfy "a constructor" $ \case
    TUpperStart x -> Just x
    TQualUpper x  -> Just x
    _             -> Nothing

parseSatisfy :: ByteString
             -> (Token -> Maybe a)
             -> Parser ParseState a
parseSatisfy what p = Parser $ \ps ->
    case ps_tokens ps !? ps_pos ps >>= p of
        Nothing -> failure [Expected what] ps
        Just r  -> success ps { ps_pos = ps_pos ps + 1 } r

token :: Token -> Parser ParseState ()
token tok = parseSatisfy (renderToken tok) $ \t -> if t == tok then Just () else Nothing

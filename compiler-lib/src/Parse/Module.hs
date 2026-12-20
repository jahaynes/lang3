module Parse.Module ( parseClassDefn
                    , parseDataDefn
                    , parseDefns
                    , parseForeign
                    , parseFunDefn
                    , parseHeader
                    , parseImports
                    , parseInstanceDefn
                    , parseTypeSig
                    ) where

import Core.Expression
import Core.Module
import Parse.Expression
import Parse.Parser
import Parse.Token
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Foldable   (fold)
import qualified Data.IntSet as IS
import qualified Data.Set as S
import qualified Data.Vector as V
import           Data.Vector     ((!?))

data ModuleElement s = ModuleDataDefn (DataDefn s)
                     | ModuleForeign (TypeSig s)
                     | ModulePrimitive (TypeSig s)
                     | ModuleTypeSig (TypeSig s)
                     | ModuleFunDefn (Fun (Expr () s) s)
                     | ModuleClass (ClassDefn s)
                     | ModuleInstance (InstanceDefn s) [Fun (Expr () s) s]

parseDefns :: Parser ParseState (Module (Expr () ByteString) ByteString)
parseDefns = foldMap element . V.toList <$> many parseDefn

    where
    element = \case
        ModuleDataDefn dd    -> mempty { getDataDefns = [dd] }
        ModuleForeign ts     -> mempty { getForeigns = [ts] }
        ModulePrimitive ts   -> mempty { getPrimitives = [ts] }
        ModuleTypeSig ts     -> mempty { getTypeSigs = [ts] }
        ModuleFunDefn fd     -> mempty { getFunDefns = [fd] }
        ModuleClass cd       -> mempty { getClasses = [cd] }
        ModuleInstance i fds -> mempty { getInstances = [i], getFunDefns = fds }

parseImports :: Parser ParseState [Import ByteString]
parseImports = V.toList <$> many (atLineStart (token TImport) *> (onlyQualified <|> parseImport))

    where
    onlyQualified = do
        m <- word "qualified" *> parseModuleName
        Import m (Just []) . Just <$> qualifier m

    parseImport = do
        m    <- parseModuleName
        bare <- optional parseImportList
        qual <- optional (word "qualified" *> qualifier m)
        pure $ case (bare, qual) of
            (Nothing, Nothing) -> wholeModule m
            (Nothing, Just _)  -> Import m (Just []) qual
            _                  -> Import m bare qual

    qualifier m = (,) <$> ((word "as" *> parseModuleName) <|> pure m) <*> optional parseImportList

    -- These are only keywords here.
    word = notAtLineStart . token . TLowerStart

    optional p = (Just <$> p) <|> pure Nothing

parseModuleName :: Parser ParseState ModuleName
parseModuleName = notAtLineStart . parseSatisfy "module name" $ \case
    TUpperStart x -> Just (ModuleName [x])
    TQualUpper x  -> Just (ModuleName (C8.split '.' x))
    _             -> Nothing

parseImportList :: Parser ParseState [Export ByteString]
parseImportList = notAtLineStart (token TLParen) *> (names <|> pure []) <* token TRParen

    where
    names = (:) <$> parseExport <*> (V.toList <$> many (token TComma *> parseExport))

parseHeader :: Parser ParseState (Header ByteString)
parseHeader = do
    imports <- parseImports
    exports <- V.toList <$> many (atLineStart (token TExport) *> parseImportList)
    pure $ Header imports (if null exports then Nothing else Just (concat exports))

parseExport :: Parser ParseState (Export ByteString)
parseExport = (ExportFun <$> parseFunctionName)
          <|> (ExportTypeAll "()" <$ parseUnit)
          <|> (do t <- parseUpperStart
                  (token TLParen *> members t <* token TRParen) <|> pure (ExportType t))

    where
    members t = (ExportTypeAll t <$ (token TDot *> token TDot))
            <|> (ExportTypeWith t <$> ((:) <$> member <*> (V.toList <$> many (token TComma *> member))))

    member = parseUpperStart <|> parseFunctionName

parseDefn :: Parser ParseState (ModuleElement ByteString)
parseDefn = atLineStart $ (ModuleClass    <$> parseClassDefn)
                      <|> (uncurry ModuleInstance <$> parseInstanceDefn)
                      <|> (ModuleForeign  <$> parseForeign)
                      <|> (ModulePrimitive <$> parsePrimitive)
                      <|> (ModuleDataDefn <$> parseDataDefn)
                      <|> (ModuleTypeSig  <$> parseTypeSig)
                      <|> (ModuleFunDefn  <$> parseFunDefn)

parseClassDefn :: Parser ParseState (ClassDefn ByteString)
parseClassDefn = do
    ctx  <- token TClass *> (parseContext <|> pure [])
    name <- notAtLineStart parseUpperStart
    var  <- notAtLineStart parseLowerStart
    ClassDefn ctx name var <$> indented (notAtLineStart parseMethodSig)

    where
    parseMethodSig = (,) <$> parseFunctionName <* token TColon <*> parseType

parseInstanceDefn :: Parser ParseState (InstanceDefn ByteString, [Fun (Expr () ByteString) ByteString])
parseInstanceDefn = do
    ctx     <- token TInstance *> (parseContext <|> pure [])
    cls     <- notAtLineStart parseConName
    ty      <- parseAtomicType
    methods <- indented (notAtLineStart parseFunDefn)
    let named = [ (m, instanceFunName cls (maybe "?" fst (splitTyCon ty)) m, e) | Fun m e <- methods ]
    pure ( InstanceDefn ctx cls ty [ (m, f) | (m, f, _) <- named ]
         , [ Fun f e | (_, f, e) <- named ] )

indented :: Parser ParseState a -> Parser ParseState [a]
indented p = (uncurry (:) <$> parseWhileColumns1 NotLeft p) <|> pure []

parseContext :: Parser ParseState [Pred ByteString]
parseContext = (preds <|> fmap pure parsePred) <* notAtLineStart (token TFatArr)
    where
    preds = token TLParen *> ((:) <$> parsePred <*> many' (token TComma *> parsePred)) <* token TRParen
    many' = fmap V.toList . many

parsePred :: Parser ParseState (Pred ByteString)
parsePred = Pred <$> notAtLineStart parseConName <*> parseAtomicType

parseFunDefn :: Parser ParseState (Fun (Expr () ByteString) ByteString)
parseFunDefn = do
    (name, params) <- parseNamed
    token TEq
    expr <- parseBlock
    pure $ Fun name (parameters params expr)

parseDataDefn :: Parser ParseState (DataDefn ByteString)
parseDataDefn = do
    name   <- atLineStart parseDefinedName
    tyVars <- notAtLineStarts parseLowerStart
    _      <- notAtLineStart (token TEq)
    dc1    <- notAtLineStart parseDataConstructor
    dcs    <- V.toList <$> many (notAtLineStart (token TPipe) *> notAtLineStart parseDataConstructor)
    pure $ DataDefn name tyVars (dc1:dcs)

    where
    parseDataConstructor :: Parser ParseState (DCon ByteString)
    parseDataConstructor = DCon <$> parseDefinedName
                                <*> notAtLineStarts parseAtomicType

    -- () = (), in the prelude
    parseDefinedName = parseUpperStart <|> ("()" <$ parseUnit)

parseForeign :: Parser ParseState (TypeSig ByteString)
parseForeign = token TForeign *> notAtLineStart parseSignature

-- | Not a keyword anywhere else.
parsePrimitive :: Parser ParseState (TypeSig ByteString)
parsePrimitive = atLineStart (token (TLowerStart "primitive")) *> notAtLineStart parseSignature

parseTypeSig :: Parser ParseState (TypeSig ByteString)
parseTypeSig = atLineStart parseSignature

parseSignature :: Parser ParseState (TypeSig ByteString)
parseSignature = do
    name <- parseFunctionName
    _    <- notAtLineStart (token TColon)
    TypeSig name <$> (parseContext <|> pure []) <*> parseType

-- | Bracketed parameters are only an arrow's: (a, b) -> c.
parseType :: Parser ParseState (Type ByteString)
parseType = parseWhileColumns1 MoreRight parseTypeAtom >>= \case
    (Params ps, []) -> parseArrow ps
    (a, as)         -> foldl TyApp <$> single a <*> traverse single as >>= \t -> parseArrow [t] <|> pure t

-- | An arrow from some parameters, and its result. A single effect can go
-- without braces if it touches the arrow: a ->IO b, but a -> List b.
parseArrow :: [Type ByteString] -> Parser ParseState (Type ByteString)
parseArrow ps = notAtLineStart (token TArr) *> (to (touchingArrow effect) <|> to braced <|> to (pure mempty))

    where
    to e    = TyArr ps <$> e <*> parseType
    braced  = token TLBrace *> (effects <|> pure mempty) <* token TRBrace
    effects = (\e es -> e <> fold es) <$> effect <*> many (token TComma *> effect)
    effect  = ((\n -> Effect (S.singleton n) mempty) <$> parseUpperStart)
          <|> ((\v -> Effect mempty (S.singleton v)) <$> parseLowerStart)

touchingArrow :: Parser ParseState a -> Parser ParseState a
touchingArrow p = Parser $ \ps ->
    let position n = ps_positions ps !? n
    in if position (ps_pos ps) == fmap (+ C8.length "->") (position (ps_pos ps - 1))
        then runParser p ps
        else Left "Not touching the arrow"

data TypeAtom = One (Type ByteString)
              | Params [Type ByteString]

-- | A bracket is parsed once, whether it turns out to be parameters or a
-- type.
parseTypeAtom :: Parser ParseState TypeAtom
parseTypeAtom = notAtLineStart $
        (One . TyVar <$> parseLowerStart)
    <|> (One . TyCon <$> parseConName)
    <|> (One (TyCon (builtin unitConstructor)) <$ parseUnit)
    <|> (bracketed <$> (token TLParen *> parseType) <*> many (token TComma *> parseType) <* token TRParen)

    where
    bracketed t ts
        | null ts   = One t
        | otherwise = Params (t : V.toList ts)

parseAtomicType :: Parser ParseState (Type ByteString)
parseAtomicType = parseTypeAtom >>= single

single :: TypeAtom -> Parser ParseState (Type ByteString)
single = \case
    One t    -> pure t
    Params _ -> Parser (const (Left "bracketed types are an arrow's parameters"))

atLineStart :: Parser ParseState a -> Parser ParseState a
atLineStart p = Parser $ \ps ->
    if isAtLineStart ps
        then runParser p ps
        else Left "Not at line start"

notAtLineStart :: Parser ParseState a -> Parser ParseState a
notAtLineStart p = Parser $ \ps ->
    if isAtLineStart ps
        then Left "At line start"
        else runParser p ps

notAtLineStarts :: Parser ParseState a -> Parser ParseState [a]
notAtLineStarts p = V.toList <$> many (notAtLineStart p)

isAtLineStart :: ParseState -> Bool
isAtLineStart ps =
    case ps_positions ps !? ps_pos ps of
        Nothing -> False
        Just x  -> x `IS.member` ps_lineStarts ps

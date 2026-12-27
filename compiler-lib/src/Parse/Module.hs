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
import Core.Position
import Parse.Expression
import Parse.Parser
import Parse.Token
import TypeSystem.Types

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Foldable   (fold)
import qualified Data.IntSet as IS
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import qualified Data.Vector as V
import           Data.Vector     ((!?))

data ModuleElement s = ModuleDataDefn (DataDefn s)
                     | ModuleLinear (DataDefn s)
                     | ModuleForeign (TypeSig s)
                     | ModulePrimitive (TypeSig s)
                     | ModuleTypeSig (TypeSig s)
                     | ModuleFunDefn (Fun (Expr Pos s) s)
                     | ModuleClass (ClassDefn s)
                     | ModuleInstance (InstanceDefn s) [(Pos, Fun (Expr Pos s) s)]

parseDefns :: Parser ParseState (Module (Expr Pos ByteString) ByteString)
parseDefns = foldMap (uncurry element) . V.toList <$> many ((,) <$> here <*> parseDefn)

    where
    element pos = \case
        ModuleDataDefn dd@(DataDefn t _ _) -> (at (DataType t)) { getDataDefns = [dd] }
        ModuleLinear dd@(DataDefn t _ _)   -> (at (DataType t)) { getDataDefns = [dd], getLinear = [t] }
        ModuleForeign ts@(TypeSig f _ _)   -> (at (Function f)) { getForeigns = [ts] }
        ModulePrimitive ts@(TypeSig f _ _) -> (at (Function f) <> at (Signature f)) { getPrimitives = [ts] }
        ModuleTypeSig ts@(TypeSig f _ _)   -> (at (Signature f)) { getTypeSigs = [ts] }
        ModuleFunDefn fd                   -> function pos fd
        ModuleClass cd@(ClassDefn _ c _ _) -> (at (Class c)) { getClasses = [cd] }
        ModuleInstance ins fds             -> (at (declaredInstance ins)) { getInstances = [ins] }
                                              <> foldMap (uncurry function) fds
        where
        at d = mempty { getPositions = M.singleton d pos }

    function pos fd@(Fun f _) = mempty { getFunDefns = [fd], getPositions = M.singleton (Function f) pos }

parseImports :: Parser ParseState [(Pos, Import ByteString)]
parseImports = V.toList <$> many ((,) <$> here <* atLineStart (token TImport) <*> (onlyQualified <|> parseImport))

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
parseModuleName = notAtLineStart . parseSatisfy "a module name" $ \case
    TUpperStart x -> Just (ModuleName [x])
    TQualUpper x  -> Just (ModuleName (C8.split '.' x))
    _             -> Nothing

parseImportList :: Parser ParseState [Export ByteString]
parseImportList = notAtLineStart (token TLParen) *> (names <|> pure []) <* token TRParen

    where
    names = (:) <$> parseExport <*> (V.toList <$> many (token TComma *> parseExport))

parseHeader :: Parser ParseState (Header ByteString, Positions ByteString)
parseHeader = do
    imports <- parseImports
    exports <- V.toList <$> many ((,) <$> here <* atLineStart (token TExport) <*> parseImportList)
    pure ( Header (map snd imports) (if null exports then Nothing else Just (concatMap snd exports))
         , M.fromList $ zip (map ImportNumber [0 ..]) (map fst imports)
                     <> [ (ExportList, pos) | (pos, _) <- take 1 exports ] )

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
parseDefn = atLineStart definition <?> "a definition at the start of a line"

    where
    definition = (ModuleClass <$> parseClassDefn)
             <|> (uncurry ModuleInstance <$> parseInstanceDefn)
             <|> (ModuleForeign <$> parseForeign)
             <|> (ModulePrimitive <$> parsePrimitive)
             <|> (ModuleLinear <$> parseLinearDefn)
             <|> (ModuleDataDefn <$> parseDataDefn)
             <|> (ModuleTypeSig <$> parseTypeSig)
             <|> (ModuleFunDefn <$> parseFunDefn)

parseClassDefn :: Parser ParseState (ClassDefn ByteString)
parseClassDefn = do
    ctx  <- token TClass *> (parseContext <|> pure [])
    name <- notAtLineStart parseUpperStart
    var  <- notAtLineStart parseLowerStart
    ClassDefn ctx name var <$> indented (notAtLineStart parseMethodSig)

    where
    parseMethodSig = (,) <$> parseFunctionName <* token TColon <*> parseType

parseInstanceDefn :: Parser ParseState (InstanceDefn ByteString, [(Pos, Fun (Expr Pos ByteString) ByteString)])
parseInstanceDefn = do
    ctx     <- token TInstance *> (parseContext <|> pure [])
    cls     <- notAtLineStart parseConName
    ty      <- parseAtomicType >>= marksIn
    methods <- indented (notAtLineStart ((,) <$> here <*> parseFunDefn))
    let named = [ (m, instanceFunName cls (instanceHead ty) m, (p, e)) | (p, Fun m e) <- methods ]
    pure ( InstanceDefn ctx cls ty [ (m, f) | (m, f, _) <- named ]
         , [ (p, Fun f e) | (_, f, (p, e)) <- named ] )

    where
    -- Stream (once r)
    marksIn t | any wrong (parts t) = because "the only mark that an instance's head can have is once, on one of its type variables"
              | otherwise           = pure t

    parts t = maybe [TyMark View t | t /= withoutMarks t] snd (splitTyCon t)

    wrong = \case
        TyMark Once (TyVar _) -> False
        t                     -> t /= withoutMarks t

indented :: Parser ParseState a -> Parser ParseState [a]
indented p = (uncurry (:) <$> parseWhileColumns1 NotLeft p) <|> pure []

parseContext :: Parser ParseState [Pred ByteString]
parseContext = (preds <|> fmap pure parsePred) <* notAtLineStart (token TFatArr)
    where
    preds = token TLParen *> ((:) <$> parsePred <*> many' (token TComma *> parsePred)) <* token TRParen
    many' = fmap V.toList . many

parsePred :: Parser ParseState (Pred ByteString)
parsePred = Pred <$> notAtLineStart parseConName <*> parseAtomicType

parseFunDefn :: Parser ParseState (Fun (Expr Pos ByteString) ByteString)
parseFunDefn = do
    pos            <- here
    (name, params) <- parseNamed
    token TEq
    expr <- parseBlock
    pure $ Fun name (parameters pos params expr)

parseDataDefn :: Parser ParseState (DataDefn ByteString)
parseDataDefn = parseDataDefnOf (atLineStart parseDefinedName)

-- | linear T a = ... It isn't a keyword anywhere else.
parseLinearDefn :: Parser ParseState (DataDefn ByteString)
parseLinearDefn = atLineStart (token (TLowerStart "linear")) *> parseDataDefnOf (notAtLineStart parseUpperStart)

-- | () = (), in the prelude
parseDefinedName :: Parser ParseState ByteString
parseDefinedName = parseUpperStart <|> ("()" <$ parseUnit)

parseDataDefnOf :: Parser ParseState ByteString -> Parser ParseState (DataDefn ByteString)
parseDataDefnOf named = do
    name   <- named
    tyVars <- notAtLineStarts parseLowerStart
    _      <- notAtLineStart (token TEq)
    dc1    <- notAtLineStart parseDataConstructor
    dcs    <- V.toList <$> many (notAtLineStart (token TPipe) *> notAtLineStart parseDataConstructor)
    pure $ DataDefn name tyVars (dc1:dcs)

    where
    parseDataConstructor :: Parser ParseState (DCon ByteString)
    parseDataConstructor = DCon <$> parseDefinedName
                                <*> notAtLineStarts parseAtomicType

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
parseType = (parseMark <*> applied >>= \t -> parseArrow [t] <|> pure t) <|> (parseWhileColumns1 MoreRight parseTypeAtom >>= \case
    (Params ps, []) -> parseArrow ps
    (a, as)         -> foldl TyApp <$> single a <*> traverse single as >>= \t -> parseArrow [t] <|> pure t)

    where
    applied = parseWhileColumns1 MoreRight parseTypeAtom >>= \(a, as) -> foldl TyApp <$> single a <*> traverse single as

-- | view T, sealed T, or once a. A type variable can't be named sealed, or
-- have arguments and be named once.
parseMark :: Parser ParseState (Type ByteString -> Type ByteString)
parseMark = notAtLineStart ((viewed <$ token TView) <|> (TyMark Sealed <$ token (TLowerStart "sealed")) <|> (TyMark Once <$ token (TLowerStart "once")))
    where
    viewed = \case
        t@(TyVar _) -> TyMark ViewAll t
        t           -> TyMark View t

-- | An arrow from some parameters, and its result. A single effect can go
-- without braces if it touches the arrow: a ->IO b, but a -> List b.
parseArrow :: [Type ByteString] -> Parser ParseState (Type ByteString)
parseArrow ps = notAtLineStart (token TArr) *> (to (touchingArrow parseEffect) <|> to parseEffects <|> to (pure mempty))

    where
    to e = TyArr ps <$> e <*> parseType

-- | Effects in braces, which can be none.
parseEffects :: Parser ParseState (Effect ByteString)
parseEffects = token TLBrace *> (effects <|> pure mempty) <* token TRBrace
    where
    effects = (\e es -> e <> fold es) <$> parseEffect <*> many (token TComma *> parseEffect)

parseEffect :: Parser ParseState (Effect ByteString)
parseEffect = ((\n -> Effect (S.singleton n) mempty) <$> parseUpperStart)
          <|> ((\v -> Effect mempty (S.singleton v)) <$> parseLowerStart)

touchingArrow :: Parser ParseState a -> Parser ParseState a
touchingArrow p = Parser $ \ps ->
    let position n = ps_positions ps !? n
    in if position (ps_pos ps) == fmap (+ C8.length "->") (position (ps_pos ps - 1))
        then runParser p ps
        else failure [] ps

data TypeAtom = One (Type ByteString)
              | Params [Type ByteString]

-- | A bracket is parsed once, whether it turns out to be parameters or a
-- type.
parseTypeAtom :: Parser ParseState TypeAtom
parseTypeAtom = notAtLineStart
    (   (One . TyVar <$> parseLowerStart)
    <|> (One . TyCon <$> parseConName)
    <|> (One (TyCon (builtin unitConstructor)) <$ parseUnit)
    <|> (One . TyEff <$> parseEffects)
    <|> (bracketed <$> (token TLParen *> parseType) <*> many (token TComma *> parseType) <* token TRParen))
    <?> "a type"

    where
    bracketed t ts
        | null ts   = One t
        | otherwise = Params (t : V.toList ts)

parseAtomicType :: Parser ParseState (Type ByteString)
parseAtomicType = parseTypeAtom >>= single

single :: TypeAtom -> Parser ParseState (Type ByteString)
single = \case
    One t    -> pure t
    Params _ -> because "bracketed types are an arrow's parameters"

atLineStart :: Parser ParseState a -> Parser ParseState a
atLineStart p = Parser $ \ps ->
    if isAtLineStart ps
        then runParser p ps
        else failure [] ps

notAtLineStart :: Parser ParseState a -> Parser ParseState a
notAtLineStart p = Parser $ \ps ->
    if isAtLineStart ps
        then failure [] ps
        else runParser p ps

notAtLineStarts :: Parser ParseState a -> Parser ParseState [a]
notAtLineStarts p = V.toList <$> many (notAtLineStart p)

isAtLineStart :: ParseState -> Bool
isAtLineStart ps =
    case ps_positions ps !? ps_pos ps of
        Nothing -> False
        Just x  -> x `IS.member` ps_lineStarts ps

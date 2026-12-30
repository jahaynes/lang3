module Pretty.Expression ( buildExpr
                         , buildExprAt
                         , buildOp
                         , buildPattern
                         , buildTerm
                         , nameBS
                         , opBS
                         ) where

import Core.Expression (Expr (..), Op (..), Pattern (..), Term (..))

import TypeSystem.Types (isTupleName)
import Transform.Names (isSymbolic)

import           Control.Monad.Trans.State.Strict (State, evalState, get, modify', put)
import           Data.ByteString                  (ByteString)
import qualified Data.ByteString as BS
import           Data.ByteString.Builder          (Builder)
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Char8 as C8
import           Data.List                        (intersperse)

buildExpr :: (s -> ByteString) -> Expr t s -> Builder
buildExpr = buildExprAt 0

buildExprAt :: Int -> (s -> ByteString) -> Expr t s -> Builder
buildExprAt col toBS e = evalState (go e) col

    where
    go = \case

        Term t ->
            str (termBS toBS t)

        App _ f xs ->
            cat $ parensIf (needsParensFun f) (go f)
                : map arg xs

        Lam _ xs body ->
            cat [str "\\", names xs, str " -> ", go body]

        Let [(_, f, e1)] body -> do
            c <- get
            let (binder, rhs) = letParts f e1
            if multiline rhs
                then cat [ str "let ", binder, str " =", newline (c + 2), go rhs
                         , newline c, str "in", newline c, go body ]
                else cat [ str "let ", binder, str " = ", go rhs, str " in"
                         , newline c, go body ]

        Let bs body -> do
            c <- get
            cat [ str "let ", sepBy (newline (c + 4)) (map binding bs)
                , newline c, str "in", newline c, go body ]

        DataCon _ c xs | isTupleName (length xs) (C8.unpack (toBS c)) ->
            cat [str "(", sepBy (str ", ") (map go xs), str ")"]

        DataCon _ c xs ->
            cat $ str (toBS c) : map arg xs

        Case _ scrut alts -> do
            c <- get
            cat $ [str "case ", go scrut, str " of"]
               <> map (alt (c + 2)) alts

        BinOp _ op a b ->
            cat [operand a, str " ", str (opBS op), str " ", operand b]

    operand x = parensIf (needsParensOperand x) (go x)

    arg x = cat [str " ", parensIf (needsParensArg x && not (tuple x)) (go x)]

    tuple = \case
        DataCon _ c xs -> isTupleName (length xs) (C8.unpack (toBS c))
        _              -> False

    alt c (p, body) =
        cat [newline c, str (altPattern p), str " -> ", go body]

    altPattern p@(PLitInt n) | n < 0 = "(" <> patternBS toBS p <> ")"
    altPattern p                     = patternBS toBS p

    binding (_, f, e1) =
        let (binder, rhs) = letParts f e1
        in cat [binder, str " = ", go rhs]

    letParts f (Lam _ xs body) = (str (C8.unwords (nameBS (toBS f) : map toBS xs)), body)
    letParts f e1              = (str (nameBS (toBS f)), e1)

    names = str . C8.unwords . map toBS

buildOp :: Op -> Builder
buildOp = B.byteString . opBS

opBS :: Op -> ByteString
opBS = \case
    Plus   -> "+"
    Minus  -> "-"
    Times  -> "*"
    Div    -> "/"
    Equals -> "=="
    NotEquals -> "/="
    Lt     -> "<"
    LtEq   -> "<="
    Gt     -> ">"
    GtEq   -> ">="
    And    -> "&&"
    Or     -> "||"

buildPattern :: (s -> ByteString) -> Pattern s -> Builder
buildPattern toBS = B.byteString . patternBS toBS

patternBS :: (s -> ByteString) -> Pattern s -> ByteString
patternBS toBS = go
    where
    go = \case
        PLitInt n     -> C8.pack (show n)
        PLitWord n    -> C8.pack (show n <> "w")
        PVar v        -> toBS v
        PDataCon c ps -> con c ps
        POpen c ps    -> con c ps
        PView c ps    -> con c ps
        PViewed       -> "view"
        PWild         -> "_"

    con c ps
        | tuple c ps = "(" <> C8.intercalate ", " (map go ps) <> ")"
        | otherwise  = C8.unwords (toBS c : map sub ps)

    tuple c ps = isTupleName (length ps) (C8.unpack (toBS c))

    sub p | needsParens p = "(" <> go p <> ")"
          | otherwise     = go p

    needsParens = \case
        PDataCon c ps@(_:_) -> not (tuple c ps)
        POpen c ps@(_:_)    -> not (tuple c ps)
        PView c ps@(_:_)    -> not (tuple c ps)
        PLitInt n           -> n < 0
        _                   -> False

buildTerm :: (s -> ByteString) -> Term t s -> Builder
buildTerm toBS = B.byteString . termBS toBS

termBS :: (s -> ByteString) -> Term t s -> ByteString
termBS toBS = \case
    Var _ v     -> nameBS (toBS v)
    LitInt n    -> C8.pack (show n)
    LitWord n   -> C8.pack (show n <> "w")
    LitString s -> C8.pack (show (C8.unpack (toBS s)))

-- | A function's name, where it isn't between its arguments.
nameBS :: ByteString -> ByteString
nameBS n = if isSymbolic n then "(" <> n <> ")" else n

str :: ByteString -> State Int Builder
str s = B.byteString s <$ modify' (+ BS.length s)

newline :: Int -> State Int Builder
newline c = ("\n" <> B.string7 (replicate c ' ')) <$ put c

cat :: [State Int Builder] -> State Int Builder
cat = fmap mconcat . sequence

sepBy :: State Int Builder -> [State Int Builder] -> State Int Builder
sepBy sep = cat . intersperse sep

parensIf :: Bool -> State Int Builder -> State Int Builder
parensIf True  b = cat [str "(", b, str ")"]
parensIf False b = b

multiline :: Expr t s -> Bool
multiline = \case
    Term _          -> False
    App _ f xs      -> any multiline (f : xs)
    Lam _ _ b       -> multiline b
    Let {}          -> True
    DataCon _ _ xs  -> any multiline xs
    Case {}         -> True
    BinOp _ _ a b   -> multiline a || multiline b

needsParensFun :: Expr t s -> Bool
needsParensFun = \case
    Term t     -> isNegative t
    App {}     -> False
    Lam {}     -> True
    Let {}     -> True
    DataCon {} -> True
    Case {}    -> True
    BinOp {}   -> True

-- No precedence yet, so nested operators are always parenthesised.
needsParensOperand :: Expr t s -> Bool
needsParensOperand = \case
    Term t     -> isNegative t
    App {}     -> False
    DataCon {} -> False
    _          -> True

needsParensArg :: Expr t s -> Bool
needsParensArg = \case
    Term t         -> isNegative t
    DataCon _ _ [] -> False
    _              -> True

isNegative :: Term t s -> Bool
isNegative (LitInt n) = n < 0
isNegative _          = False

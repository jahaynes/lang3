module Pretty.Anf ( buildNModule
                  , buildNFun
                  , buildNExpr
                  , buildMType
                  ) where

-- Layout:
--
--   ll_0 : Int -> Int
--   ll_0 {x} y =
--     let anf_0 : Int = f x in
--     let anf_1 : Int =
--       case anf_0 of
--         0 -> 1
--         n -> n + y
--     in
--     g anf_1
--
-- A function's free variables (its closure environment) are shown in
-- braces before its parameters. Each let binder carries its type. A
-- right-hand side or case alternative that spans several lines starts on
-- its own line, indented two more than its parent.

import Core.Expression   (Op (..), Term (..))
import Pretty.Expression (buildPattern, buildTerm)
import Transform.Anf     (CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types  (MType (..))

import           Data.ByteString         (ByteString)
import           Data.ByteString.Builder (Builder)
import qualified Data.ByteString.Builder as B
import           Data.List               (intersperse)
import qualified Data.Set as S

buildNModule :: (s -> ByteString) -> (t -> Builder) -> NModule t s -> Builder
buildNModule toBS ty (NModule fs) =
    mconcat . intersperse "\n\n" $ map (buildNFun toBS ty) fs

buildNFun :: (s -> ByteString) -> (t -> Builder) -> NFun t s -> Builder
buildNFun toBS ty (NFun n t fvs vs body) =
    mconcat [ name n, " : ", ty t, "\n"
            , unwordsB (name n : env <> map name vs), " ="
            , nl 2, buildNExprAt 2 toBS ty body ]
    where
    name = B.byteString . toBS
    env | S.null fvs = []
        | otherwise  = [braces toBS fvs]

buildNExpr :: (s -> ByteString) -> (t -> Builder) -> NExpr t s -> Builder
buildNExpr = buildNExprAt 0

-- | Print at the given indentation. The first line is assumed to already be
-- indented; later lines are indented explicitly.
buildNExprAt :: Int -> (s -> ByteString) -> (t -> Builder) -> NExpr t s -> Builder
buildNExprAt i0 toBS ty = expr i0

    where
    expr i = \case

        AExpr a ->
            term a

        CExpr c ->
            cexpr i c

        NLet t s rhs body ->
            mconcat [ "let ", binding i t s rhs
                    , if multiline rhs then nl i <> "in" else " in"
                    , nl i, expr i body ]

        NLetRec bs body ->
            mconcat $ ["letrec"]
                   <> map (\(t, s, rhs) -> nl (i + 2) <> binding (i + 2) t s rhs) bs
                   <> [nl i, "in", nl i, expr i body]

    -- `s : T = rhs`, with a multi-line rhs on the following lines.
    binding i t s rhs =
        mconcat [ name s, " : ", ty t, " =", hanging i rhs ]

    -- Either " e" on this line, or e on the next line, indented by two.
    hanging i e
        | multiline e = nl (i + 2) <> expr (i + 2) e
        | otherwise   = " " <> expr i e

    cexpr i = \case

        CApp _ f []  -> term f <> " ()"
        CApp _ f xs  -> unwordsB (map term (f : xs))

        CMkClo _ fvs f ->
            unwordsB ["mkclo", name f, braces toBS fvs]

        CDataCon _ c xs ->
            unwordsB (name c : map term xs)

        CCase _ scrut alts ->
            mconcat $ ["case ", term scrut, " of"]
                   <> map (alt (i + 2)) alts

        CBinOp _ op a b ->
            unwordsB [term a, opB op, term b]

    alt i (p, body) =
        mconcat [ nl i, buildPattern toBS p, " ->", hanging i body ]

    -- Atoms appear as arguments, so a negative literal is parenthesised.
    term t@(LitInt n) | n < 0 = "(" <> buildTerm toBS t <> ")"
    term t                    = buildTerm toBS t

    name = B.byteString . toBS

-- | Whether an expression prints over more than one line.
multiline :: NExpr t s -> Bool
multiline = \case
    AExpr _          -> False
    CExpr (CCase {}) -> True
    CExpr _          -> False
    NLet {}          -> True
    NLetRec {}       -> True

opB :: Op -> Builder
opB = \case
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

-- | A monomorphic type, as in error messages: @(Int, Int) -> List Int@.
-- Arrows are n-ary, so a multi-parameter arrow lists its parameters as a
-- tuple to keep it distinct from a curried one.
buildMType :: (s -> ByteString) -> MType s -> Builder
buildMType toBS = mTypeAt toBS 0

mTypeAt :: (s -> ByteString) -> Int -> MType s -> Builder
mTypeAt toBS p = \case
    MTyCon c    -> B.byteString (toBS c)
    MTyApp f x  -> parensIf (p > 1) (mTypeAt toBS 1 f <> " " <> mTypeAt toBS 2 x)
    MTyArr ps r -> parensIf (p > 0) (params ps <> " -> " <> mTypeAt toBS 0 r)
    where
    params [t] = mTypeAt toBS 1 t
    params ts  = "(" <> mconcat (intersperse ", " (map (mTypeAt toBS 0) ts)) <> ")"

    parensIf True  b = "(" <> b <> ")"
    parensIf False b = b

braces :: (s -> ByteString) -> S.Set s -> Builder
braces toBS vs =
    "{" <> mconcat (intersperse ", " (map (B.byteString . toBS) (S.toList vs))) <> "}"

unwordsB :: [Builder] -> Builder
unwordsB = mconcat . intersperse " "

nl :: Int -> Builder
nl i = "\n" <> B.string7 (replicate i ' ')
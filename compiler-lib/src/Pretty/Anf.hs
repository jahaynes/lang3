module Pretty.Anf ( buildNModule
                  , buildNFun
                  , buildNExpr
                  , buildMType
                  ) where

import Core.Expression   (Term (..))
import Pretty.Expression (buildOp, buildPattern, buildTerm)
import Transform.Anf     (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.Types  (ArrowStyle (..), MType, layoutType)

import           Data.ByteString         (ByteString)
import           Data.ByteString.Builder (Builder)
import qualified Data.ByteString.Builder as B
import           Data.Foldable           (toList)
import           Data.List               (intersperse)
import qualified Data.Map.Strict as M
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
            atom a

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

        NTerminate a ->
            "terminate " <> atom a

    -- `s : T = rhs`, with a multi-line rhs on the following lines.
    binding i t s rhs =
        mconcat [ name s, " : ", ty t, " =", hanging i rhs ]

    -- Either " e" on this line, or e on the next line, indented by two.
    hanging i e
        | multiline e = nl (i + 2) <> expr (i + 2) e
        | otherwise   = " " <> expr i e

    cexpr i = \case

        CApp _ f []  -> atom f <> " ()"
        CApp _ f xs  -> unwordsB (map atom (f : xs))

        CMkClo _ env f ->
            unwordsB ["mkclo", name f, captures toBS env]

        CDataCon _ c xs ->
            unwordsB (name c : map atom (toList xs))

        CCase _ scrut alts ->
            mconcat $ ["case ", atom scrut, " of"]
                   <> map (alt (i + 2)) alts

        CBinOp _ op a b ->
            unwordsB [atom a, buildOp op, atom b]

    alt i (p, body) =
        mconcat [ nl i, buildPattern toBS p, " ->", hanging i body ]

    -- Atoms appear as arguments, so a negative literal is parenthesised.
    atom = \case
        ATerm t@(LitInt n) | n < 0 -> "(" <> buildTerm toBS t <> ")"
        ATerm t                    -> buildTerm toBS t
        ACon _ c                   -> name c

    name = B.byteString . toBS

-- | Whether an expression prints over more than one line.
multiline :: NExpr t s -> Bool
multiline = \case
    AExpr _          -> False
    CExpr (CCase {}) -> True
    CExpr _          -> False
    NLet {}          -> True
    NLetRec {}       -> True
    NTerminate _     -> False

buildMType :: (s -> ByteString) -> MType s -> Builder
buildMType toBS = layoutType Tupled (B.byteString . toBS)

braces :: (s -> ByteString) -> S.Set s -> Builder
braces toBS vs =
    "{" <> mconcat (intersperse ", " (map (B.byteString . toBS) (S.toList vs))) <> "}"

captures :: (s -> ByteString) -> M.Map s s -> Builder
captures toBS env =
    "{" <> mconcat (intersperse ", " (map capture (M.toList env))) <> "}"
    where
    name = B.byteString . toBS
    capture (v, x)
        | toBS v == toBS x = name v
        | otherwise        = name v <> " = " <> name x

unwordsB :: [Builder] -> Builder
unwordsB = mconcat . intersperse " "

nl :: Int -> Builder
nl i = "\n" <> B.string7 (replicate i ' ')
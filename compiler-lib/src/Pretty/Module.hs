module Pretty.Module ( buildModule
                     , buildType
                     ) where

import Core.Expression   (Expr, lambdaParams)
import Core.Module       (Fun (..), Module (..), TypeSig (..))
import Pretty.Expression (buildExprAt, nameBS)
import TypeSystem.Types  (DCon (..), DataDefn (..), Pred (..), Type, layoutType, layoutTypeAt)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import           Data.ByteString.Builder (Builder)
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Char8 as C8
import           Data.List               (intersperse)

buildModule :: (Eq s, Show s) => (s -> ByteString) -> Module (Expr t s) s -> Builder
buildModule toBS (Module dds fos tss fds _ _ _ prs _ ls ns files) =
    mconcat . intersperse "\n\n" $
           [ (if any (== t) ls then "linear " else "") <> (if any (== t) ns then "newtype " else "data ") <> buildDataDefn toBS d | d@(DataDefn t _ _) <- dds ]
        <> [ "foreign file " <> B.byteString (C8.pack (show file)) | file <- files ]
        <> map (("foreign " <>) . buildTypeSig toBS) fos
        <> map (("primitive " <>) . buildTypeSig toBS) prs
        <> map funWithSig fds
        <> map (buildTypeSig toBS) orphanSigs

    where
    sigFor f = [ts | ts@(TypeSig n _ _) <- tss, n == f]

    funWithSig fd@(Fun f _) =
        mconcat [ buildTypeSig toBS ts <> "\n" | ts <- sigFor f ]
            <> buildFun toBS fd

    orphanSigs = [ts | ts@(TypeSig n _ _) <- tss, n `notElem` [f | Fun f _ <- fds]]

buildFun :: (s -> ByteString) -> Fun (Expr t s) s -> Builder
buildFun toBS (Fun f e) =
    let (params, body) = lambdaParams e
        header = C8.unwords (nameBS (toBS f) : map toBS params) <> " = "
    in B.byteString header <> buildExprAt (BS.length header) toBS body

buildTypeSig :: Show s => (s -> ByteString) -> TypeSig s -> Builder
buildTypeSig toBS (TypeSig n ctx t) =
    B.byteString (nameBS (toBS n)) <> " : " <> context <> buildType toBS t
    where
    context = case ctx of
        []  -> mempty
        [p] -> buildPred p <> " => "
        ps  -> "(" <> mconcat (intersperse ", " (map buildPred ps)) <> ") => "
    buildPred (Pred c ct) = B.byteString (toBS c) <> " " <> layoutTypeAt 2 (B.byteString . toBS) ct

buildDataDefn :: Show s => (s -> ByteString) -> DataDefn s -> Builder
buildDataDefn toBS (DataDefn n vs dcs) =
    B.byteString (C8.unwords (map toBS (n : vs)))
        <> " = "
        <> mconcat (intersperse " | " (map dcon dcs))
    where
    dcon (DCon c fs) = mconcat (B.byteString (toBS c) : map (\t -> " " <> layoutTypeAt 2 (B.byteString . toBS) t) fs)

buildType :: Show s => (s -> ByteString) -> Type s -> Builder
buildType toBS = layoutType (B.byteString . toBS)

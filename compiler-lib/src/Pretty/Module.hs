module Pretty.Module ( buildModule
                     , buildType
                     ) where

import Core.Expression   (Expr (..))
import Core.Module       (Fun (..), Module (..), TypeSig (..))
import Pretty.Expression (buildExprAt)
import TypeSystem.Types  (DCon (..), DataDefn (..), Type (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import           Data.ByteString.Builder (Builder)
import qualified Data.ByteString.Builder as B
import qualified Data.ByteString.Char8 as C8
import           Data.List               (intersperse)

buildModule :: Eq s => (s -> ByteString) -> Module (Expr t s) s -> Builder
buildModule toBS (Module dds tss fds) =
    mconcat . intersperse "\n\n" $
           map (buildDataDefn toBS) dds
        <> map funWithSig fds
        <> map (buildTypeSig toBS) orphanSigs

    where
    sigFor f = [ts | ts@(TypeSig n _) <- tss, n == f]

    funWithSig fd@(Fun f _) =
        mconcat [ buildTypeSig toBS ts <> "\n" | ts <- sigFor f ]
            <> buildFun toBS fd

    orphanSigs = [ts | ts@(TypeSig n _) <- tss, n `notElem` [f | Fun f _ <- fds]]

buildFun :: (s -> ByteString) -> Fun (Expr t s) s -> Builder
buildFun toBS (Fun f e) =
    let (params, body) = case e of
                             Lam _ xs b -> (xs, b)
                             _          -> ([], e)
        header = C8.unwords (map toBS (f : params)) <> " = "
    in B.byteString header <> buildExprAt (BS.length header) toBS body

buildTypeSig :: (s -> ByteString) -> TypeSig s -> Builder
buildTypeSig toBS (TypeSig n t) =
    B.byteString (toBS n) <> " : " <> buildType toBS t

buildDataDefn :: (s -> ByteString) -> DataDefn s -> Builder
buildDataDefn toBS (DataDefn n vs dcs) =
    B.byteString (C8.unwords (map toBS (n : vs)))
        <> " = "
        <> mconcat (intersperse " | " (map dcon dcs))
    where
    dcon (DCon c fs) = mconcat (B.byteString (toBS c) : map (\t -> " " <> typeAt 2 toBS t) fs)

buildType :: (s -> ByteString) -> Type s -> Builder
buildType = typeAt 0

typeAt :: Int -> (s -> ByteString) -> Type s -> Builder
typeAt p toBS = \case
    TyVar v     -> B.byteString (toBS v)
    TyCon c     -> B.byteString (toBS c)
    TyApp f x   -> parensIf (p > 1) (typeAt 1 toBS f <> " " <> typeAt 2 toBS x)
    TyArr ps r  -> parensIf (p > 0) $
        mconcat (intersperse " -> " (map (typeAt 1 toBS) ps ++ [typeAt 1 toBS r]))
    where
    parensIf True  b = "(" <> b <> ")"
    parensIf False b = b
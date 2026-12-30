module Pretty.Class ( Pretty (..)
                    , prettyAnf
                    , prettyModule
                    ) where

import Core.Expression   (Expr, Pattern, Term)
import Core.Module       (Module)
import Pretty.Anf        (buildMType, buildNModule)
import Pretty.Expression (buildExpr, buildPattern, buildTerm)
import Transform.Anf     (NModule)
import Pretty.Module     (buildModule, buildType)
import TypeSystem.Types  (MType, Type)

import           Data.ByteString              (ByteString)
import qualified Data.ByteString.Lazy    as L
import           Data.ByteString.Builder      (Builder)
import qualified Data.ByteString.Builder as B

class Pretty a where
    pretty :: a -> ByteString

instance Pretty ByteString where
    pretty = id

instance Pretty s => Pretty (Expr t s) where
    pretty = render . buildExpr pretty

instance Pretty s => Pretty (Pattern s) where
    pretty = render . buildPattern pretty

instance Pretty s => Pretty (Term t s) where
    pretty = render . buildTerm pretty


instance (Pretty s, Show s) => Pretty (Type s) where
    pretty = render . buildType pretty

instance (Pretty s, Show s) => Pretty (MType s) where
    pretty = render . buildMType pretty

prettyAnf :: (Pretty s, Show s) => NModule (MType s) s -> ByteString
prettyAnf = render . buildNModule pretty (buildMType pretty)
prettyModule :: (Pretty s, Eq s, Show s) => Module (Expr t s) s -> ByteString
prettyModule = render . buildModule pretty

render :: Builder -> ByteString
render = L.toStrict . B.toLazyByteString

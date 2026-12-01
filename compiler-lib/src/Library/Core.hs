module Library.Core ( coreModule
                    , coreSource
                    , withCore
                    ) where

import Core.Expression   (Expr)
import Core.Module       (Module (..))
import Parse.LexAndParse (runModule)

import           Data.ByteString       (ByteString)
import qualified Data.ByteString.Char8 as C8

coreSource :: ByteString
coreSource = C8.unlines
    [ "Bool = False | True"
    ]

coreModule :: Module (Expr () ByteString) ByteString
coreModule =
    case runModule coreSource of
        Right md -> md
        Left err -> error ("Library.Core: Core doesn't parse: " <> C8.unpack err)

withCore :: Module (Expr () ByteString) ByteString -> Module (Expr () ByteString) ByteString
withCore md =
    Module { getDataDefns = getDataDefns coreModule <> getDataDefns md
           , getTypeSigs  = getTypeSigs  coreModule <> getTypeSigs  md
           , getFunDefns  = getFunDefns  coreModule <> getFunDefns  md
           }

module Core.Primitives ( primitiveFunctions
                       , primitiveNames
                       ) where

import TypeSystem.Types (Effect (..), Type (..), typeString, typeUnit)

import qualified Data.Set as S
import           Data.String (IsString (..))

-- | The prelude's functions that have no definition in the language. Like
-- the primitive types, they're known by name here, and codegen supplies
-- them: see 'CodeGen.PortableHostInterface'.
primitives :: IsString s => [(String, Type s)]
primitives = [ ("putStrLn", TyArr [typeString] (Effect (S.singleton "IO") S.empty) typeUnit) ]

primitiveNames :: IsString s => [s]
primitiveNames = [ fromString n | (n, _) <- primitives :: [(String, Type String)] ]

-- | With their canonical names.
primitiveFunctions :: IsString s => [(s, Type s)]
primitiveFunctions = [ (fromString ("Core." <> n), t) | (n, t) <- primitives ]

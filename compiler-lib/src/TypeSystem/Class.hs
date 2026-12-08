module TypeSystem.Class ( LitTypes (..)
                        , TypeOf (..)
                        ) where

class LitTypes t where
    litIntType, litStringType :: t

instance LitTypes () where
    litIntType    = ()
    litStringType = ()

class TypeOf e where
    typeOf :: LitTypes t => e t s -> t

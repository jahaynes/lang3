module TypeSystem.Class ( LitTypes (..)
                        , TypeOf (..)
                        ) where

class LitTypes t where
    litIntType, litWordType, litStringType :: t

instance LitTypes () where
    litIntType    = ()
    litWordType   = ()
    litStringType = ()

class TypeOf e where
    typeOf :: LitTypes t => e t s -> t

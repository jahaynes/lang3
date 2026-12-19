module TypeSystem.Class ( LitTypes (..)
                        , TypeOf (..)
                        ) where

class LitTypes t where
    litIntType, litWordType, litBytesType :: t

instance LitTypes () where
    litIntType    = ()
    litWordType   = ()
    litBytesType = ()

class TypeOf e where
    typeOf :: LitTypes t => e t s -> t

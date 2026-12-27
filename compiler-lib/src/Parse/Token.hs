module Parse.Token ( Token (..)
                   , renderToken
                   ) where

import           Data.ByteString (ByteString)
import qualified Data.ByteString.Char8 as C8

data Token = TImport
           | TExport
           | TForeign

           | TClass
           | TInstance

           | TLet
           | TIn

           | TIf
           | TThen
           | TElse

           | TLambda
           | TDot
           | TPipe

           | TLParen
           | TRParen

           | TLBrace
           | TRBrace

           | TLitInt Integer
           | TLitWord Integer
           | TLitString ByteString

           | TLowerStart ByteString
           | TUpperStart ByteString

           | TQualLower ByteString
           | TQualUpper ByteString
           | TQualSymbol ByteString

           | TSymbol ByteString

           | TEq
           | TColon
           | TArr
           | TFatArr
           | TComma

           | TMinus
           | TNegate
           | TAmbiguous

           | TAt

           | TCase
           | TView
           | TOf
           | TWild
               deriving (Eq, Read, Show)

-- | As it's written, quoted.
renderToken :: Token -> ByteString
renderToken = \case
    TLitString _ -> "a string"
    t            -> "`" <> source t <> "`"

    where
    source = \case
        TImport        -> "import"
        TExport        -> "export"
        TForeign       -> "foreign"
        TClass         -> "class"
        TInstance      -> "instance"
        TLet           -> "let"
        TIn            -> "in"
        TIf            -> "if"
        TThen          -> "then"
        TElse          -> "else"
        TLambda        -> "\\"
        TDot           -> "."
        TPipe          -> "|"
        TLParen        -> "("
        TRParen        -> ")"
        TLBrace        -> "{"
        TRBrace        -> "}"
        TLitInt n      -> C8.pack (show n)
        TLitWord n     -> C8.pack (show n) <> "w"
        TLitString s   -> s
        TLowerStart s  -> s
        TUpperStart s  -> s
        TQualLower s   -> s
        TQualUpper s   -> s
        TQualSymbol s  -> s
        TSymbol s      -> s
        TEq            -> "="
        TColon         -> ":"
        TArr           -> "->"
        TFatArr        -> "=>"
        TComma         -> ","
        TMinus         -> "-"
        TNegate        -> "-"
        TAmbiguous     -> "-"
        TAt            -> "@"
        TCase          -> "case"
        TView          -> "view"
        TOf            -> "of"
        TWild          -> "_"

module Parse.Token where

import Data.ByteString (ByteString)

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

           | TCase
           | TOf
           | TWild
               deriving (Eq, Read, Show)

module Parse.Token where

import Data.ByteString (ByteString)

data Token = TImport
           | TExport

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

           | TLitInt Integer
           | TLitString ByteString

           | TLowerStart ByteString
           | TUpperStart ByteString

           | TQualLower ByteString
           | TQualUpper ByteString

           | TEqEq
           | TNotEq
           | TGt
           | TGtEq
           | TLt
           | TLtEq

           | TOr
           | TAnd

           | TEq
           | TColon
           | TArr

           | TPlusPlus
           | TPlus
           | TMul
           | TDiv

           | TDollar

           | TMinus
           | TNegate
           | TAmbiguous
           | TErr

           | TCase
           | TOf
           | TWild
               deriving (Eq, Read, Show)

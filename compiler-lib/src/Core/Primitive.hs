module Core.Primitive ( arrayPrimitives
                      , inlinePrimitives
                      , primitives
                      ) where

import Core.Expression
import Core.Module      (Fun (..), Module (..))
import TypeSystem.Types (Type, tyArr, typeBool, typeInt, typeBytes, typeLinearBytes, typeUnit, typeWord)

import qualified Data.Map.Strict as M
import           Data.String     (IsString)

-- | The comparisons the machines have, by the names a module declares them
-- with: primitive intEquals : (Int, Int) -> Bool
primitives :: (IsString s, Ord s) => [(s, (Op, Type s))]
primitives =
    [ ("boolEquals",       (Equals, on typeBool))
    , ("intEquals",        (Equals, on typeInt))
    , ("bytesEquals",      (Equals, on typeBytes))
    , ("wordEquals",       (Equals, on typeWord))
    , ("intLessEquals",    (LtEq,   on typeInt))
    , ("bytesLessEquals",  (LtEq,   on typeBytes))
    , ("wordLessEquals",   (LtEq,   on typeWord))
    , ("linearBytesEquals",     (Equals, on typeLinearBytes))
    , ("linearBytesLessEquals", (LtEq,   on typeLinearBytes))
    ]
    where
    on t = tyArr [t, t] typeBool

-- | What the machines can do with an array, given its address as an Int. That's of its length,
-- with its room before it, and its elements follow, in 1 byte each or 8. An index that's out of range is an error, but
-- nothing checks the address. To everything before code generation these are foreign functions,
-- as what one gives depends on when it's called.
arrayPrimitives :: (IsString s, Ord s) => [(s, Type s)]
arrayPrimitives =
    [ ("arrayLength", tyArr [typeInt] typeInt)
    , ("arrayRoom",   tyArr [typeInt] typeInt)
    , ("setArrayLength", tyArr [typeInt, typeInt] typeUnit)
    , ("loadByte",    load typeWord)
    , ("loadWord",    load typeWord)
    , ("loadInt",     load typeInt)
    , ("storeByte",   store typeWord)
    , ("storeWord",   store typeWord)
    , ("storeInt",    store typeInt)
    ]
    where
    load t  = tyArr [typeInt, typeInt] t
    store t = tyArr [typeInt, t, typeInt] typeUnit

-- | A comparison is a function like any other, so it can be passed around, but
-- a call to one in the module that declares it is only its instruction. Nothing
-- else defined there can be one of these comparisons, which symbols call.
inlinePrimitives :: Ord s => Module (Expr t s) s -> Module (Expr t s) s
inlinePrimitives md = md { getFunDefns = [ Fun n (go e) | Fun n e <- getFunDefns md ] }
    where
    declared = M.fromList [ (n, op) | Fun n (Lam _ _ (BinOp _ op _ _)) <- getFunDefns md, op `elem` [Equals, LtEq] ]

    go = \case
        App t (Term (Var _ f)) [a, b] | Just op <- M.lookup f declared -> BinOp t op (go a) (go b)
        Term tm        -> Term tm
        App t f xs     -> App t (go f) (map go xs)
        Lam t vs body  -> Lam t vs (go body)
        Let bs body    -> Let [ (t, n, go e) | (t, n, e) <- bs ] (go body)
        DataCon t c xs -> DataCon t c (map go xs)
        Case t e alts  -> Case t (go e) [ (pat, go alt) | (pat, alt) <- alts ]
        BinOp t op a b -> BinOp t op (go a) (go b)

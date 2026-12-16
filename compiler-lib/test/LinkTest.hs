module LinkTest ( tests ) where

import Core.Expression (Pattern (..), Term (..))
import Link            (link, reachable, references)
import Transform.Anf   (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.Map.Strict as M
import qualified Data.Set as S
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Link"

    [ testCase "modules' functions are joined, in order" $
        linksTo [[main_ (call "A.f")], [fun "A.f" [] (int 1)]] ["Main.main", "A.f"]

    , testCase "identical copies of a function are kept once" $
        linksTo [ [fun "A.f$Int" ["x"] (var "x"), main_ (call "A.f$Int")]
                , [fun "A.f$Int" ["x"] (var "x")] ]
                ["A.f$Int", "Main.main"]

    , testCase "different definitions of one name are an error" $
        failsWith [[fun "A.f" [] (int 1), main_ (int 0)], [fun "A.f" [] (int 2)]]
            "two different definitions of A.f"

    , testCase "a call to a function nothing defines is an error" $
        failsWith [[main_ (call "A.g")]] "A.g, used by Main.main, is not defined"

    , testCase "but not to a foreign function, which the host defines" $
        linksTo [[main_ (call "Core.putStrLn")]] ["Main.main"]

    , testCase "a closure over one is" $
        failsWith [[main_ (CExpr (CMkClo () M.empty "Main.main$0"))]] "Main.main$0, used by Main.main, is not defined"

    , testCase "the entry point must be defined" $
        failsWith [[fun "A.f" [] (int 1)]] "Main.main is not defined"

    , testCase "only what the root uses, directly or not, is reachable" $
        [ n | NFun n _ _ _ _ <- reachable "Main.main"
                [ fun "A.unused" [] (call "A.f"), main_ (call "A.f"), fun "A.f" [] (call "A.g")
                , fun "A.g" [] (CExpr (CMkClo () M.empty "A.g$0")), fun "A.g$0" [] (call "A.f"), fun "A.h" [] (call "A.h") ] ]
            @?= ["Main.main", "A.f", "A.g", "A.g$0"]

    , testCase "parameters, captures, lets and pattern variables aren't references" $
        references (NFun "f" () (S.fromList ["c"]) ["p"]
            (NLet () "l" (var "p")
                (NLetRec [((), "r", var "r")]
                    (CExpr (CCase () (ATerm (Var () "c"))
                        [ (PDataCon "Just" [PVar "v"], CExpr (CApp () (ATerm (Var () "g")) [ATerm (Var () "v"), ATerm (Var () "l")]))
                        , (PWild, CExpr (CMkClo () (M.fromList [("x", "r")]) "f$0")) ])))))
            @?= S.fromList ["g", "f$0"]

    , testCase "terminate's operand is a reference" $
        references (fun "$start" [] (NTerminate (ATerm (Var () "Main.main")))) @?= S.singleton "Main.main"

    , testCase "a nullary constructor isn't a reference" $
        references (main_ (AExpr (ACon () "Nil"))) @?= S.empty
    ]

type F = NFun () ByteString

fun :: ByteString -> [ByteString] -> NExpr () ByteString -> F
fun n ps = NFun n () S.empty ps

main_ :: NExpr () ByteString -> F
main_ = fun "Main.main" []

var :: ByteString -> NExpr () ByteString
var = AExpr . ATerm . Var ()

int :: Integer -> NExpr () ByteString
int = AExpr . ATerm . LitInt . fromInteger

call :: ByteString -> NExpr () ByteString
call f = CExpr (CApp () (ATerm (Var () f)) [])

linksTo :: [[F]] -> [ByteString] -> Assertion
linksTo ms expected =
    case link (S.singleton "Core.putStrLn") (map NModule ms) of
        Left err            -> assertFailure (show err)
        Right (NModule fs)  -> [ n | NFun n _ _ _ _ <- fs ] @?= expected

failsWith :: [[F]] -> ByteString -> Assertion
failsWith ms needle =
    case link (S.singleton "Core.putStrLn") (map NModule ms) of
        Left err | needle `BS.isInfixOf` err -> pure ()
                 | otherwise -> assertFailure [i|error #{show err} doesn't mention #{show needle}|]
        Right _ -> assertFailure "expected an error"

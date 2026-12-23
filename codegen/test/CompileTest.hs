module CompileTest ( tests ) where

import CodeGen                                (codegen, codegenUnits)
import CodeGen.AbstractMachine.Compile        (compileUnits)
import CodeGen.AbstractMachine.InstructionSet (Block (..), Function (..), Instr (..), Label (..), Program (..), Static (..), Terminator (..), Unit (..))
import Core.Expression                        (Op (..), Term (..))
import Core.Module                            (Module (..), ModuleName (..), entryPoint, mainModuleName)
import Loader                                 (fromDisk, libraryDir, loadSource, loadWith)
import Pipeline                               (compileModules)
import Transform.Anf                          (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..))
import TypeSystem.CheckProgram                (CheckedModule (..), checkProgram)
import TypeSystem.Types                       (MType (..))

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List.NonEmpty      (NonEmpty (..))
import qualified Data.Map.Strict as M

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Compile"

    [ testGroup "a case between two constants is arithmetic"

        [ testCase "not" $
            arithmetic "Core.Bool.not" "main = if not (1 < 2) then 1 else 2" [Minus]

        , testCase "and, and or" $ do
            arithmetic "Main.f" "f : (Bool, Bool) -> Bool\nf a b = a && b\nmain = if f True False then 1 else 2" [And]
            arithmetic "Main.f" "f : (Bool, Bool) -> Bool\nf a b = a || b\nmain = if f True False then 1 else 2" [Or]

        , testCase "on a program's own type" $
            arithmetic "Main.f" "Light = Off | On\nf l = case l of\n    On -> Off\n    _ -> On\nmain = case f On of\n    On -> 1\n    Off -> 2" [Minus]

        , testCase "but not if it would evaluate what a branch wouldn't" $
            function "Main.f" "f : (Bool, Int) -> Bool\nf a n = a && 1 / n == 1\nmain = if f False 0 then 1 else 2" >>= \f ->
                [ op | Block _ is _ <- funBlocks f, Bin _ _ op _ _ <- is, op == And ] @?= []
        ]

    , testGroup "the last alternative isn't tested"

        [ testCase "constants" $
            traps "Main.f" "f o = case o of\n    LT -> 1\n    EQ -> 2\n    GT -> 3\nmain = f (compare 1 2)" 0

        , testCase "constructors with fields" $
            traps "Main.f" "f m = case m of\n    Just n -> n\n    Nothing -> 0\nmain = f (Just 1)" 0

        , testCase "a type's only constructor" $
            traps "Main.f" "Box = Box Int\nf b = case b of\n    Box n -> n\nmain = f (Box 1)" 0

        , testCase "unless it's been left out" $
            traps "Main.f" "f o = case o of\n    LT -> 1\n    EQ -> 2\nmain = f (compare 1 2)" 1

        , testCase "or an earlier one only matches some of its fields" $
            traps "Main.f" "f m = case m of\n    Just 1 -> 1\n    Nothing -> 0\nmain = f (Just 1)" 1
        ]

    -- Inference rejects such a program, so this is as an optimisation could
    -- leave it.
    , testCase "a recursive constructor can't be used before its fields are written" $ do
        let cons x xs = CExpr (CDataCon list "Main.Cons" (ATerm (LitInt x) :| [ATerm (Var list xs)]))
        recursiveValue (cons 2 "xs") (cons 1 "ys") >>= either (assertFailure . C8.unpack) pure
        recursiveValue (CExpr (CApp list (ATerm (Var (MTyArr [list] list) "Main.tl")) [ATerm (Var list "xs")])) (cons 1 "ys")
            >>= (@?= Left "Internal error: xs is used before its fields are written")

    , testGroup "each module is a unit"

        [ testCase "and Main's has the start" $
            withUnits $ \us -> do
                [ unitModule u | u <- us, unitModule u `elem` [lib, mainModuleName] ] @?= [lib, mainModuleName]
                [ () | u <- us, unitModule u == mainModuleName, M.member (Fun "$start") (unitFunctions u) ] @?= [()]

        , testCase "with a copy of what it specialises, which the program has once" $
            withUnits $ \us -> do
                let copied = M.keys (M.intersection (functionsOf lib us) (functionsOf mainModuleName us))
                null copied @?= False
                [ l | l@(Fun n) <- copied, not ("Lib.twice" `C8.isPrefixOf` n) ] @?= []

        , testCase "numbering its own statics and strings, which the program has once" $
            withUnits $ \us -> do
                [ ([ s | s@StaticClosure{} <- unitStatics u ], unitStrings u) | u <- us, unitModule u `elem` [lib, mainModuleName] ]
                    @?= replicate 2 ([StaticClosure (Fun "Lib.inc")], ["hello"])
                [ l | u <- us, StaticValue l <- unitStatics u ] @?= [Fun "Lib.greeting", Fun "Lib.four", Fun "Main.main"]
                prog <- withProgram pure
                length (filter (== StaticClosure (Fun "Lib.inc")) (programStatics prog)) @?= 1
                length (filter (== "hello") (programStrings prog)) @?= 1
        ]
    ]
    where
    lib = ModuleName ["Lib"]

    functionsOf m us = M.unions [ unitFunctions u | u <- us, unitModule u == m ]

    withUnits k = twoModules >>= either (assertFailure . C8.unpack) (k . snd) . (>>= codegenUnits mempty)

    withProgram k = twoModules >>= either (assertFailure . C8.unpack) k . (>>= codegen mempty)

    twoModules = do
        dir <- libraryDir
        let fetch name
                | name == lib = pure (Right libSrc)
                | otherwise   = fromDisk [dir] name
        fmap (>>= checkProgram) (loadWith fetch mainSrc)

    libSrc  = "export (twice, inc, greeting, four)\n\ntwice : (a -> a, a) -> a\ntwice f x = f (f x)\n\ninc x = x + 1\n\ngreeting = \"hello\"\n\nfour = twice inc 2\n"
    mainSrc = "import Lib\n\nmain = if greeting == \"hello\" then twice inc 1 + four else 0\n"

list :: MType ByteString
list = MTyApp (MTyCon "Main.List") (MTyCon "Int")

-- | Compile letrec xs = (let ys = this in that) in 0.
recursiveValue :: NExpr (MType ByteString) ByteString -> NExpr (MType ByteString) ByteString -> IO (Either ByteString ())
recursiveValue ys xs = do
    loaded <- loadSource [] "List a = Nil | Cons a (List a)\ntl : List Int -> List Int\ntl xs = case xs of\n    Nil -> Nil\n    Cons _ ys -> ys\nmain = case tl Nil of\n    _ -> 0\n"
    checked <- either (assertFailure . C8.unpack) pure (loaded >>= checkProgram)
    ms <- either (assertFailure . C8.unpack) pure (compileModules mempty checked)
    pure (() <$ compileUnits (concatMap (getDataDefns . cmTyped) checked)
                    [ (m, [], map define fs) | (m, NModule fs) <- ms, m == mainModuleName ])
    where
    define f@(NFun n t fvs ps _)
        | n == entryPoint = NFun n t fvs ps (NLetRec [(list, "xs", NLet list "ys" ys xs)] (AExpr (ATerm (LitInt 0))))
        | otherwise       = f

-- | A function is one block, with these operators.
arithmetic :: ByteString -> ByteString -> [Op] -> Assertion
arithmetic name src expected =
    function name src >>= \f ->
        [ [ op | Bin _ _ op _ _ <- is ] | Block _ is _ <- funBlocks f ] @?= [expected]

traps :: ByteString -> ByteString -> Int -> Assertion
traps name src expected =
    function name src >>= \f -> length [ () | Block _ _ (Trap _) <- funBlocks f ] @?= expected

function :: ByteString -> ByteString -> IO (Function Label)
function name src =
    fmap (>>= checkProgram) (loadSource [] src) >>= \checked -> case checked >>= codegen mempty of
        Left err   -> assertFailure (C8.unpack err)
        Right prog -> maybe (assertFailure ("no function " <> C8.unpack name)) pure (M.lookup (Fun name) (programFunctions prog))

module LoaderTest (tests) where

import Core.Expression   (Expr (..), Op (..), Pattern (..), Term (..))
import Core.Module
import Core.Position     (renderLocated)
import Loader            (LoadedModule (..), fromDisk, libraryDir, loadPrelude, loadSource, loadWith,
                          moduleFilePath)
import Parse.LexAndParse (runModule, runModuleWithHeader, runModuleWithImports)
import Rename            (Exports (..))
import Support           (unpositioned)
import TypeSystem.Types  (DCon (..), DataDefn (..), Type (..), tyArr)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString as BS
import qualified Data.ByteString.Char8 as C8
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Loader"

    [ testCase "imports parse as dotted names" $
        importsAre "import Foo\nimport Data.List\nmain = 1"
            [ModuleName ["Foo"], ModuleName ["Data", "List"]]

    , testCase "no imports" $
        importsAre "main = 1" []

    , testCase "import must come before definitions" $
        case runModuleWithImports "main = 1\nimport Foo" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected a parse error, got #{r}|]

    , testCase "runModule rejects imports" $
        case runModule "import Foo\nmain = 1" of
            Left _  -> pure ()
            Right r -> assertFailure [i|expected an error, got #{r}|]

    , testCase "module file path" $
        moduleFilePath (ModuleName ["Data", "List"]) @?= "Data/List.l3"

    , testCase "imported definitions come first" $
        loadsFuns [("A", "a = 1")] "import A\nmain = a" ["A.a", "Main.main"]

    , testCase "transitive imports, dependencies first" $
        loadsFuns [("A", "import B\na = b"), ("B", "b = 1")] "import A\nmain = a" ["B.b", "A.a", "Main.main"]

    , testCase "a diamond loads the shared module once" $
        loadsFuns [ ("A", "import C\na = c"), ("B", "import C\nb = c"), ("C", "c = 1") ]
                  "import A\nimport B\nmain = a + b" ["C.c", "A.a", "B.b", "Main.main"]

    , testCase "data definitions are merged" $
        load [("M", "data Option a = None | Some a")] "import M\nmain = Some 1" >>= \case
            Left err -> assertFailure (C8.unpack err)
            Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= coreTypes <> ["M.Option"]

    , testCase "missing module" $
        failsWith [] "import Nope\nmain = 1" "Nope"

    , testCase "import cycle" $
        failsWith [("A", "import B\na = 1"), ("B", "import A\nb = 1")] "import A\nmain = a"
            "Import cycle: A -> B -> A"

    , testCase "parse error names the module" $
        failsWith [("A", "a = = 1")] "import A\nmain = a" "In A:"

    , testGroup "names"

        [ testCase "references are qualified with the defining module" $
            mainIs [("A", "f x = x")] "import A\nmain = f 1"
                (App () (var "A.f") [int 1])

        , testCase "a module's own definitions are qualified too" $
            loadsFuns [("A", "f = g\ng = 1")] "import A\nmain = f"
                ["A.f", "A.g", "Main.main"]

        , testCase "two modules can define the same function" $
            loadsFuns [("A", "f = 1"), ("B", "f = 2")] "import A\nimport B\nmain = 1"
                ["A.f", "B.f", "Main.main"]

        , testCase "a module's own definition hides an import's" $
            mainIs [("A", "f = 1")] "import A\nf = 2\nmain = f" (var "Main.f")

        , testCase "a locally bound name hides a top-level one" $
            mainIs [] "f = 1\nmain = \\f. let g = f in case g of\n  h -> h"
                (Lam () ["f"] (Let [((), "g", var "f")] (Case () (var "g") [(PVar "h", var "h")])))

        , testCase "a let is in scope in its own right-hand side" $
            mainIs [] "go = 1\nmain = let go = \\n. go n in go"
                (Let [((), "go", Lam () ["n"] (App () (var "go") [var "n"]))] (var "go"))

        , testCase "constructors, types and patterns are qualified" $
            load [("M", "data Option a = None | Some a")]
                 "import M\nf : Option Int -> Int\nf m = case m of\n  Some n -> n\n  None -> 0\nmain = f (Some 1)" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> do
                    [ dcs | DataDefn "M.Option" _ dcs <- getDataDefns md ]
                        @?= [[DCon "M.None" [], DCon "M.Some" [TyVar "a"]]]
                    [ t | TypeSig "Main.f" _ t <- getTypeSigs md ]
                        @?= [tyArr [TyApp (TyCon "M.Option") (TyCon "Int")] (TyCon "Int")]
                    lookup "Main.f" [ (n, e) | Fun n e <- getFunDefns md ]
                        @?= Just (Lam () ["m"] (Case () (var "m") [ (PDataCon "M.Some" [PVar "n"], var "n")
                                                                  , (PDataCon "M.None" [], int 0) ]))

        , testCase "types and constructors are separate namespaces" $
            loadsFuns [] "data Pair a b = Pair a b\nmain = Pair 1 2" ["Main.main"]

        , testCase "the prelude's names stay bare" $
            mainIs [] "main = True" (DataCon () "True" [])

        , testCase "a name not defined anywhere" $
            failsWith [] "main = nope" "In <main>: 1:8: Not in scope: function nope"

        , testCase "a name defined by two imports is ambiguous where it's used" $
            failsWith [("A", "data X = C"), ("B", "data Y = C")] "import A\nimport B\nmain = C"
                "Ambiguous constructor C: it could be A.C or B.C"

        , testCase "an import's definition hides the prelude's" $
            mainIs [("A", "not x = x")] "import A\nmain = not 1" (App () (var "A.not") [int 1])

        , testCase "which can still be written qualified" $
            mainIs [("A", "not x = x")] "import A\nmain = Core.not True"
                (App () (var "Core.Bool.not") [DataCon () "True" []])

        , testCase "an import's types and constructors hide the prelude's" $
            load [("M", "data Maybe a = Nothing | Just a")]
                 "import M\nf : Maybe Int -> Int\nf m = case m of\n  Just n -> n\n  Nothing -> 0\nmain = f (Just 1)" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> do
                    [ t | TypeSig "Main.f" _ t <- getTypeSigs md ]
                        @?= [tyArr [TyApp (TyCon "M.Maybe") (TyCon "Int")] (TyCon "Int")]
                    lookup "Main.main" [ (n, e) | Fun n e <- getFunDefns md ]
                        @?= Just (App () (var "Main.f") [DataCon () "M.Just" [int 1]])

        , testCase "two imports are still ambiguous where the prelude has the name too" $
            failsWith [("A", "data X = Just"), ("B", "data Y = Just")] "import A\nimport B\nmain = Just"
                "Ambiguous constructor Just: it could be A.Just or B.Just"

        , testCase "an import that doesn't export its definition leaves the prelude's" $
            mainIs [("A", "export (f)\nf = 1\nnot x = x")] "import A\nmain = not True"
                (App () (var "Core.Bool.not") [DataCon () "True" []])

        , testCase "only direct imports are in scope" $
            failsWith [("A", "import B\na = b"), ("B", "b = 1")] "import A\nmain = b"
                "Not in scope: function b"

        , testCase "errors name the module they're in" $
            failsWith [("A", "a = nope")] "import A\nmain = a" "In A: 1:5: Not in scope: function nope"

        , testCase "a symbol is imported, exported and qualified like any function" $ do
            let a = ("A", "export ((<+>))\n(<+>) x y = x\n(%) x y = y")
            mainIs [a] "import A\nmain = 1 <+> 2"                 (called "A.<+>")
            mainIs [a] "import A ((<+>))\nmain = 1 <+> 2"         (called "A.<+>")
            mainIs [a] "import qualified A as M\nmain = 1 M.<+> 2" (called "A.<+>")
            failsWith [a] "import A\nmain = 1 % 2" "Not in scope: function %"

        , testCase "a module's own == hides the prelude's" $
            mainIs [] "(==) x y = x\nmain = 1 == 2" (called "Main.==")

        , testCase "what can't be defined, or be a primitive" $ do
            failsWith [] "(+) x y = 1\nmain = 1" "+ is built in"
            failsWith [] "foreign (<+>) : Int -> Int\nmain = 1" "can't be named by a symbol"
            failsWith [] "primitive nope : (Int, Int) -> Bool\nmain = 1" "There is no primitive nope"
            failsWith [] "primitive intEquals : (Word, Word) -> Bool\nmain = 1" "primitive intEquals must have type (Int, Int) -> Bool"
            failsWith [] "primitive loadByte : (Int, Int) -> Int\nmain = 1" "primitive loadByte must have type (Int, Int) -> Word"
            failsWith [] "primitive storeInt : (Int, Int, Int) ->IO ()\nmain = 1" "primitive storeInt must have type (Int, Int, Int) -> ()"

        , testCase "Main can't be imported" $
            failsWith [("A", "import Main\na = 1")] "import A\nmain = a" "Import cycle: <main> -> A -> <main>"

        , testGroup "written qualified"

            [ testCase "a function" $
                mainIs [("Data.List", "length = 1")] "import Data.List\nlength = 2\nmain = Data.List.length + length"
                    (BinOp () Plus (var "Data.List.length") (var "Main.length"))

            , testCase "picks between two imports" $
                mainIs [("A", "data X = C"), ("B", "data Y = C")] "import A\nimport B\nmain = B.C"
                    (DataCon () "B.C" [])

            , testCase "in a pattern and a signature" $
                load [("M", "data Maybe a = Nothing | Just a")]
                     "import M\nf : M.Maybe Int -> Int\nf m = case m of\n  M.Just n -> n\n  M.Nothing -> 0\nmain = f (M.Just 1)" >>= \case
                    Left err -> assertFailure (C8.unpack err)
                    Right md -> do
                        [ t | TypeSig "Main.f" _ t <- getTypeSigs md ]
                            @?= [tyArr [TyApp (TyCon "M.Maybe") (TyCon "Int")] (TyCon "Int")]
                        lookup "Main.main" [ (n, e) | Fun n e <- getFunDefns md ]
                            @?= Just (App () (var "Main.f") [DataCon () "M.Just" [int 1]])

            , testCase "the module's own names" $
                mainIs [] "f = 1\nmain = Main.f" (var "Main.f")

            , testCase "the prelude's names, which stay bare" $
                mainIs [] "main = Core.True" (DataCon () "True" [])

            , testCase "a local doesn't hide a qualified name" $
                mainIs [("A", "x = 1")] "import A\nmain = \\x. A.x"
                    (Lam () ["x"] (var "A.x"))

            , testCase "a module that isn't imported" $
                failsWith [("A", "x = 1")] "main = A.x" "Module A is not imported, in A.x"

            , testCase "only direct imports, even qualified" $
                failsWith [("A", "import B\na = 1"), ("B", "b = 1")] "import A\nmain = B.b"
                    "Module B is not imported, in B.b"

            , testCase "a name the module doesn't define" $
                failsWith [("A", "x = 1")] "import A\nmain = A.y" "A does not export function y"

            , testCase "namespaces still apply" $
                failsWith [("A", "data T = C")] "import A\nmain = A.T" "A does not export constructor T"
            ]

        , testCase "if is a case on the prelude's Bool, even where True is redefined" $
            load [] "data T = True | False\nmain = if True then 1 else 2" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> lookup "Main.main" [ (n, e) | Fun n e <- getFunDefns md ]
                    @?= Just (Case () (DataCon () "Main.True" [])
                                 [ (PDataCon "True" [], int 1), (PDataCon "False" [], int 2) ])
        ]

    , testGroup "exports"

        [ testCase "export lines parse after the imports" $
            headerIs "import A\nexport (f, Maybe(..))\nexport (Set,\n  g)\nf = 1"
                (Header [wholeModule (ModuleName ["A"])]
                        (Just [ExportFun "f", ExportTypeAll "Maybe", ExportType "Set", ExportFun "g"]))

        , testCase "() exports the type and its constructor" $
            headerIs "export ((), T, U(..), f)\nf = 1"
                (Header [] (Just [ExportTypeAll "()", ExportType "T", ExportTypeAll "U", ExportFun "f"]))

        , testCase "T(A, B) exports the type and the members named" $
            headerIs "export (T(A, B), U((+), f), (+))\nf = 1"
                (Header [] (Just [ExportTypeWith "T" ["A", "B"], ExportTypeWith "U" ["+", "f"], ExportFun "+"]))

        , testCase "an export list is in parentheses, separated by commas" $
            case runModuleWithHeader "export f g\nf = 1\ng = 1" of
                Left _  -> pure ()
                Right r -> assertFailure [i|expected a parse error, got #{r}|]

        , testCase "no export line exports everything" $
            headerIs "f = 1" (Header [] Nothing)

        , testCase "an empty export list exports nothing" $
            headerIs "export ()\nf = 1" (Header [] (Just []))

        , testCase "export must come before definitions" $
            case runModuleWithHeader "f = 1\nexport (f)" of
                Left _  -> pure ()
                Right r -> assertFailure [i|expected a parse error, got #{r}|]

        , testCase "exported names can't be qualified" $
            case runModuleWithHeader "export (A.f)\nf = 1" of
                Left _  -> pure ()
                Right r -> assertFailure [i|expected a parse error, got #{r}|]

        , testCase "an unexported function is not in scope for importers" $
            failsWith [("A", "export (f)\nf = g\ng = 1")] "import A\nmain = g"
                "Not in scope: function g"

        , testCase "nor can it be named qualified" $
            failsWith [("A", "export (f)\nf = g\ng = 1")] "import A\nmain = A.g"
                "A does not export function g"

        , testCase "an unexported function is still linked, under its qualified name" $
            loadsFuns [("A", "export (f)\nf = g\ng = 1")] "import A\nmain = f"
                ["A.f", "A.g", "Main.main"]

        , testCase "the module itself sees all its names, qualified or not" $
            loadsFuns [("A", "export (f)\nf = A.g + g\ng = 1")] "import A\nmain = f"
                ["A.f", "A.g", "Main.main"]

        , testCase "a hidden name doesn't clash with the importer's" $
            mainIs [("A", "export (f)\nf = 1\ng = 2"), ("B", "g = 3")] "import A\nimport B\nmain = g"
                (var "B.g")

        , testCase "T(..) exports the type and its constructors" $
            loadsFuns [("A", "export (Option(..))\ndata Option a = None | Some a")]
                "import A\nf : Option Int -> Int\nf m = 1\nmain = f (Some 1)" ["Main.f", "Main.main"]

        , testCase "T exports the type but not its constructors" $ do
            loadsFuns [("A", "export (Box, box)\ndata Box = MkBox Int\nbox = MkBox 1")]
                "import A\nf : Box -> Int\nf b = 1\nmain = f box" ["A.box", "Main.f", "Main.main"]
            failsWith [("A", "export (Box, box)\ndata Box = MkBox Int\nbox = MkBox 1")]
                "import A\nmain = MkBox 1" "Not in scope: constructor MkBox"

        , testCase "exporting a function that isn't defined" $
            failsWith [("A", "export (f)\ng = 1")] "import A\nmain = 1"
                "In A: 1:1: Exported function f is not defined"

        , testCase "exporting a type that isn't defined" $
            failsWith [("A", "export (T(..))\ng = 1")] "import A\nmain = 1"
                "In A: 1:1: Exported type T is not defined"

        , testCase "a constructor can be exported by naming it" $ do
            mainIs [("A", "export (Some)\ndata Option a = None | Some a")] "import A\nmain = Some 1" (DataCon () "A.Some" [int 1])
            failsWith [("A", "export (Some)\ndata Option a = None | Some a")] "import A\nmain = None" "Not in scope: constructor None"

        , testCase "a name that's both a type and a constructor exports the type" $ do
            loadsFuns [("A", "export (Box)\ndata Box = Box Int")] "import A\nf : Box -> Int\nf b = 1\nmain = 1"
                ["Main.f", "Main.main"]
            failsWith [("A", "export (Box)\ndata Box = Box Int")] "import A\nmain = Box 1" "Not in scope: constructor Box"
            mainIs [("A", "export (Box(Box))\ndata Box = Box Int")] "import A\nmain = Box 1" (DataCon () "A.Box" [int 1])

        , testCase "exporting a type or constructor that isn't defined" $
            failsWith [("A", "export (C)\ndata T = D")] "import A\nmain = 1"
                "In A: 1:1: Exported type or constructor C is not defined"

        , testCase "a primitive type has no constructors to export" $
            failsWith [] "export (Int(..))\nmain = 1"
                "In <main>: 1:1: Exported type Int has no constructors to export"
        ]

    , testGroup "import lists and qualifiers"

        [ testCase "parse" $ do
            let m        = ModuleName ["Data", "Map"]
                as       = ModuleName ["M"]
                parses l = headerIs ("import " <> l <> "\nf = 1") . (`Header` Nothing) . pure
            parses "Data.Map"                                   (wholeModule m)
            parses "qualified Data.Map"                         (Import m (Just []) (Just (m, Nothing)))
            parses "qualified Data.Map as M"                    (Import m (Just []) (Just (as, Nothing)))
            parses "qualified Data.Map as M (contains)"         (Import m (Just []) (Just (as, Just [ExportFun "contains"])))
            parses "Data.Map qualified as M"                    (Import m (Just []) (Just (as, Nothing)))
            parses "Data.Map (Map)"                             (Import m (Just [ExportType "Map"]) Nothing)
            parses "Data.Map ()"                                (Import m (Just []) Nothing)
            parses "Data.Map (Map(..), (),\n  insert)"          (Import m (Just [ExportTypeAll "Map", ExportTypeAll "()", ExportFun "insert"]) Nothing)
            parses "Data.Map (Map(Tip, Bin), size)"             (Import m (Just [ExportTypeWith "Map" ["Tip", "Bin"], ExportFun "size"]) Nothing)
            parses "Data.Map (Ord((<), compare))"              (Import m (Just [ExportTypeWith "Ord" ["<", "compare"]]) Nothing)
            parses "Data.Map (Map) qualified as M"              (Import m (Just [ExportType "Map"]) (Just (as, Nothing)))
            parses "Data.Map (Map) qualified as M (contains)"   (Import m (Just [ExportType "Map"]) (Just (as, Just [ExportFun "contains"])))

        , testCase "qualified and as can still be names" $
            mainIs [("A", "x = 1")] "import A\nqualified as = as\nmain = qualified x" (App () (var "Main.qualified") [var "A.x"])

        , testCase "a list brings in only what it names" $ do
            mainIs [ab] "import A (f)\nmain = f" (var "A.f")
            failsWith [ab] "import A (f)\nmain = g" "Not in scope: function g"
            failsWith [ab] "import A (f)\nmain = A.f" "Module A is not imported qualified by that name, in A.f"

        , testCase "a list can name a constructor, a type, or a type with its constructors" $ do
            mainIs [option] "import A (Some)\nmain = Some 1" (DataCon () "A.Some" [int 1])
            failsWith [option] "import A (Some)\nmain = None" "Not in scope: constructor None"
            loadsFuns [option] "import A (Option)\nf : Option Int -> Int\nf x = 1\nmain = 1" ["Main.f", "Main.main"]
            failsWith [option] "import A (Option)\nmain = None" "Not in scope: constructor None"
            mainIs [option] "import A (Option(..))\nmain = None" (DataCon () "A.None" [])
            mainIs [option] "import A (Option(Some))\nmain = Some 1" (DataCon () "A.Some" [int 1])
            failsWith [option] "import A (Option(Some))\nmain = None" "Not in scope: constructor None"

        , testCase "a name that's both a type and a constructor is the type" $ do
            loadsFuns [("A", "data Box = Box Int")] "import A (Box)\nf : Box -> Int\nf b = 1\nmain = 1" ["Main.f", "Main.main"]
            failsWith [("A", "data Box = Box Int")] "import A (Box)\nmain = Box 1" "Not in scope: constructor Box"
            loadsFuns [("A", "data Box = Box Int")] "import A (Box(Box))\nf : Box -> Int\nf b = case b of\n  Box n -> n\nmain = f (Box 1)"
                ["Main.f", "Main.main"]

        , testCase "qualified brings in nothing unqualified" $ do
            mainIs [ab] "import qualified A as B\nmain = B.f" (var "A.f")
            mainIs [ab] "import qualified A\nmain = A.f" (var "A.f")
            failsWith [ab] "import qualified A as B\nmain = f" "Not in scope: function f"
            failsWith [ab] "import qualified A as B\nmain = A.f" "Module A is not imported qualified by that name, in A.f"

        , testCase "some names unqualified, and all of them qualified" $ do
            mainIs [ab] "import A (f) qualified as B\nmain = f + B.f + B.g"
                (BinOp () Plus (BinOp () Plus (var "A.f") (var "A.f")) (var "A.g"))
            failsWith [ab] "import A (f) qualified as B\nmain = g" "Not in scope: function g"

        , testCase "some names unqualified, and others qualified" $ do
            mainIs [ab] "import A (f) qualified as B (g)\nmain = f + B.g" (BinOp () Plus (var "A.f") (var "A.g"))
            failsWith [ab] "import A (f) qualified as B (g)\nmain = g" "Not in scope: function g"
            failsWith [ab] "import A (f) qualified as B (g)\nmain = B.f"
                "B.f is not in scope: the import of A doesn't list function f"

        , testCase "a qualified type, constructor and pattern" $
            loadsFuns [option] "import qualified A as B\nf : B.Option Int -> Int\nf x = case x of\n  B.Some n -> n\n  B.None -> 0\nmain = f (B.Some 1)"
                ["Main.f", "Main.main"]

        , testCase "importing a module twice adds up" $
            mainIs [ab] "import A (f)\nimport qualified A as B\nmain = f + B.g" (BinOp () Plus (var "A.f") (var "A.g"))

        , testCase "modules can share a qualifier, unless they share a name used" $ do
            mainIs [ab, ("C", "h = 1")] "import qualified A as X\nimport qualified C as X\nmain = X.f + X.h"
                (BinOp () Plus (var "A.f") (var "C.h"))
            failsWith [ab, ("C", "f = 1")] "import qualified A as X\nimport qualified C as X\nmain = X.f"
                "Ambiguous function X.f: it could be A.f or C.f"

        , testCase "a name left out of a list doesn't clash" $
            mainIs [ab, ("C", "f = 1\nh = 2")] "import A\nimport C (h)\nmain = f" (var "A.f")

        , testCase "a name the module doesn't export can't be listed" $ do
            failsWith [ab] "import A (nope)\nmain = 1" "In <main>: 1:1: A does not export function nope"
            failsWith [ab] "import A (Nope)\nmain = 1" "A does not export type or constructor Nope"
            failsWith [ab] "import A qualified as B (nope)\nmain = 1" "A does not export function nope"
            failsWith [("A", "export (T)\ndata T = C")] "import A (T(..))\nmain = 1" "A does not export the constructors of type T"
            failsWith [("A", "export (T)\ndata T = C")] "import A (T(C))\nmain = 1" "A does not export C as part of T"
            failsWith [option, ("B", "data T = C")] "import A (Option(Some))\nimport B (T(Some))\nmain = 1" "B does not export Some as part of T"

        , testCase "all of the prelude stays in scope" $ do
            mainIs [] "import Core (Maybe)\nmain = not True" (App () (var "Core.Bool.not") [DataCon () "True" []])
            mainIs [] "import qualified Core as C\nmain = if C.True then 1 else 2"
                (Case () (DataCon () "True" []) [(PDataCon "True" [], int 1), (PDataCon "False" [], int 2)])

        , testCase "nothing else can take the prelude's name" $
            failsWith [ab] "import qualified A as Core\nmain = 1" "A can't be imported as Core"

        , testCase "only names in scope can be re-exported" $ do
            mainIs [ab, ("B", "import A (f)\nexport (f)")] "import B\nmain = f" (var "A.f")
            failsWith [ab, ("B", "import A (f)\nexport (g)")] "import B\nmain = g" "Exported function g is not defined"
        ]

    , testGroup "re-exports"

        [ testCase "a function keeps the name of the module defining it" $
            mainIs [("A", "f = 1"), ("B", "import A\nexport (f)")] "import B\nmain = f" (var "A.f")

        , testCase "can be written qualified with the module re-exporting it" $
            mainIs [("A", "f = 1"), ("B", "import A\nexport (f)")] "import B\nmain = B.f" (var "A.f")

        , testCase "T(..) re-exports the type and its constructors" $
            mainIs [option, ("B", "import A\nexport (Option(..))")]
                "import B\nmain = case Some 1 of\n  B.Some n -> n\n  None -> 0"
                (Case () (DataCon () "A.Some" [int 1]) [(PDataCon "A.Some" [PVar "n"], var "n"), (PDataCon "A.None" [], int 0)])

        , testCase "T re-exports the type but not its constructors" $ do
            loadsFuns [option, ("B", "import A\nexport (Option)")] "import B\nf : Option Int -> Int\nf x = 1\nmain = 1"
                ["Main.f", "Main.main"]
            failsWith [option, ("B", "import A\nexport (Option)")] "import B\nmain = None" "Not in scope: constructor None"

        , testCase "T(A) re-exports the type and the constructors named" $ do
            mainIs [option, ("B", "import A\nexport (Option(Some))")] "import B\nmain = B.Some 1" (DataCon () "A.Some" [int 1])
            failsWith [option, ("B", "import A\nexport (Option(Some))")] "import B\nmain = None" "Not in scope: constructor None"
            failsWith [option, ("B", "import A (Option)\nexport (Option(Some))")] "import B\nmain = 1"
                "In B: 2:1: Exported Some is not in scope as part of Option"

        , testCase "a type imported without its constructors can't export them" $
            failsWith [("A", "export (T)\ndata T = C"), ("B", "import A\nexport (T(..))")] "import B\nmain = 1"
                "In B: 2:1: Exported type T has no constructors to export"

        , testCase "through several modules" $
            mainIs [("A", "f = 1"), ("B", "import A\nexport (f)"), ("C", "import B\nexport (f)")] "import C\nmain = f" (var "A.f")

        , testCase "importing the same definition two ways isn't ambiguous" $
            mainIs [("A", "f = 1"), ("B", "import A\nexport (f)")] "import A\nimport B\nmain = f" (var "A.f")

        , testCase "an ambiguous name can't be re-exported" $
            failsWith [("A", "f = 1"), ("B", "f = 2"), ("C", "import A\nimport B\nexport (f)")] "import C\nmain = 1"
                "In C: 3:1: Ambiguous function f: it could be A.f or B.f"

        , testCase "two types' constructors can't share a name" $
            failsWith [("A", "data X = C"), ("B", "data Y = C"), ("D", "import A\nimport B\nexport (X(..), Y(..))")] "import D\nmain = 1"
                "In D: 3:1: Exported constructor C could be A.C or B.C"

        , testCase "a module's own definition is exported, not the import it hides" $
            mainIs [("A", "f = 1"), ("B", "import A\nexport (f)\nf = 2")] "import B\nmain = f" (var "B.f")

        , testCase "without an export list, imports aren't re-exported" $
            failsWith [("A", "f = 1"), ("B", "import A\ng = 1")] "import B\nmain = f" "Not in scope: function f"

        , testCase "() can be" $
            loadModules [("A", "export (())")] "import A\nmain = 1" >>= \case
                Left err  -> assertFailure (C8.unpack err)
                Right lms -> [ (M.keys (exTypes ex), M.keys (exConstructors ex)) | LoadedModule (ModuleName ["A"]) _ ex _ _ <- lms ]
                    @?= [(["()"], ["()"])]

        , testCase "the prelude's names can be" $
            mainIs [("A", "export (Maybe(..), not)")] "import A\nmain = A.not A.Nothing"
                (App () (var "Core.Bool.not") [DataCon () "Nothing" []])
        ]

    , testGroup "the Core prelude"

        [ testCase "is imported implicitly, from the library directory" $
            loadSource [] "main = True" >>= \case
                Left err   -> assertFailure (C8.unpack err)
                Right mods -> [ n | DataDefn n _ _ <- foldMap (getDataDefns . lmModule) mods ] @?= coreTypes

        , testCase "is loaded once, however many modules use it" $
            load [("A", "a = True"), ("B", "import A\nb = a")] "import B\nmain = b" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= coreTypes

        , testCase "can also be imported explicitly" $
            loadsFuns [] "import Core\nmain = False" ["Main.main"]

        , testCase "its names can be redefined, and the module's own win" $
            load [] "data Bool = No | Yes\nmain = Yes" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> [ n | DataDefn n _ _ <- getDataDefns md ] @?= coreTypes <> ["Main.Bool"]

        , testCase "its functions are qualified, though its types and constructors aren't" $ do
            load [("Core", coreWithId)] "main = id True" >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right md -> do
                    [ f | Fun f _ <- getFunDefns md ] @?= ["Core.id", "Main.main"]
                    [ n | DataDefn n _ _ <- getDataDefns md ] @?= ["Bool"]
            mainIs [("Core", coreWithId)] "main = id True"
                (App () (var "Core.id") [DataCon () "True" []])

        , testCase "so a local can't capture one of its functions" $
            mainIs [("Core", coreWithId)] "main = \\id. Core.id id"
                (Lam () ["id"] (App () (var "Core.id") [var "id"]))

        , testCase "the prelude on its own" $
            libraryDir >>= loadPrelude . fromDisk . pure >>= \case
                Left err -> assertFailure (C8.unpack err)
                Right ms -> do
                    (lmName <$> take 1 (reverse ms)) @?= [preludeName]
                    [ n | DataDefn n _ _ <- foldMap (getDataDefns . lmModule) ms ] @?= coreTypes

        , testCase "its modules' types and constructors stay bare too" $
            mainIs [("Core", "import Core.Bool\nexport (Bool(..))"), ("Core.Bool", "data Bool = False | True")] "main = if True then 1 else 2"
                (Case () (DataCon () "True" []) [(PDataCon "True" [], int 1), (PDataCon "False" [], int 2)])

        , testCase "its modules aren't given it, and can use syntax that needs what they import" $
            loadsFuns [("Core", "import Core.Bool\nimport Core.No\nexport (Bool(..), no)"), ("Core.Bool", "data Bool = False | True"), ("Core.No", "import Core.Bool\nno b = if b then False else True")]
                "main = no True" ["Core.No.no", "Main.main"]

        , testCase "but not syntax that needs what they don't" $
            failsWith [("Core", "import Core.No"), ("Core.No", "no b = if b then 1 else 2")] "main = 1"
                "In Core.No: 1:8: Core.No needs constructor True, but doesn't define it or import it"

        , testCase "its modules can use the primitive types" $
            loadsFuns [("Core", "import Core.One\nexport (one)"), ("Core.One", "one : Int\none = 1")] "main = one"
                ["Core.One.one", "Main.main"]

        , testCase "one of its modules can be imported too" $
            mainIs [] "import Core.Bool\nmain = not True" (App () (var "Core.Bool.not") [DataCon () "True" []])
        ]
    ]

load :: [(ByteString, ByteString)] -> ByteString -> IO (Either ByteString (Module (Expr () ByteString) ByteString))
load mods src = fmap (unpositioned . foldMap lmModule) <$> loadModules mods src

loadModules :: [(ByteString, ByteString)] -> ByteString -> IO (Either ByteString [LoadedModule])
loadModules mods src = do
    lib <- libraryDir
    let fetch name = maybe (fromDisk [lib] name) (pure . Right) (M.lookup name table)
    loadWith fetch src
    where
    table = M.fromList [ (ModuleName (C8.split '.' n), s) | (n, s) <- mods ]

importsAre :: ByteString -> [ModuleName] -> Assertion
importsAre src expected =
    case runModuleWithImports src of
        Left err      -> assertFailure $ "parse error: " <> C8.unpack err
        Right (is, _) -> is @?= map wholeModule expected

headerIs :: ByteString -> Header ByteString -> Assertion
headerIs src expected =
    case runModuleWithHeader src of
        Left err     -> assertFailure $ "parse error: " <> C8.unpack (renderLocated err)
        Right (h, _) -> h @?= expected

-- | The functions the test's modules define, in the order they're loaded.
loadsFuns :: [(ByteString, ByteString)] -> ByteString -> [ByteString] -> Assertion
loadsFuns mods src expected =
    loadModules mods src >>= \case
        Left err  -> assertFailure (C8.unpack err)
        Right lms -> [ f | lm <- lms, lmName lm `elem` ours, Fun f _ <- getFunDefns (lmModule lm) ] @?= expected
    where
    ours = mainModuleName : [ ModuleName (C8.split '.' n) | (n, _) <- mods ]

failsWith :: [(ByteString, ByteString)] -> ByteString -> ByteString -> Assertion
failsWith mods src needle =
    load mods src >>= \case
        Left err | needle `BS.isInfixOf` err -> pure ()
                 | otherwise -> assertFailure [i|error #{show err} doesn't mention #{show needle}|]
        Right _ -> assertFailure "expected an error"

mainIs :: [(ByteString, ByteString)] -> ByteString -> Expr () ByteString -> Assertion
mainIs mods src expected =
    load mods src >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> lookup "Main.main" [ (n, e) | Fun n e <- getFunDefns md ] @?= Just expected

called :: ByteString -> Expr () ByteString
called f = App () (Term (Var () f)) [Term (LitInt 1), Term (LitInt 2)]

ab :: (ByteString, ByteString)
ab = ("A", "f = 1\ng = 2")

option :: (ByteString, ByteString)
option = ("A", "data Option a = None | Some a")

coreWithId :: ByteString
coreWithId = "data Bool = False | True\nid x = x"

var :: ByteString -> Expr () ByteString
var = Term . Var ()

int :: Int -> Expr () ByteString
int = Term . LitInt

-- | The types the prelude defines.
coreTypes :: [ByteString]
coreTypes = ["Bool", "()", "Ordering", "Down", "Maybe", "(,)", "(,,)", "(,,,)", "(,,,,)"]

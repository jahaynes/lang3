module TypeSystem.InferTest ( tests ) where

import Core.Expression
import Core.Module
import Loader                  (loadSource)
import Parse.LexAndParse
import Pipeline                (compileProgram)
import Support                 (checkMain)
import TypeSystem.CheckProgram (inferProgram)
import TypeSystem.Classes      (renderPred)
import TypeSystem.Class        (TypeOf (..))
import TypeSystem.Types

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List               (isInfixOf)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "Infer"

    [ testCase "integer literal" $
        typesTo [("it", "1")] [("it", "Int")]

    , testCase "string literal" $
        typesTo [("it", "\"hi\"")] [("it", "Bytes")]

    , testCase "identity is polymorphic" $
        typesTo [("id", "\\x. x")] [("id", "a0 -> a0")]

    , testCase "two-argument function" $
        typesTo [("k", "\\x y. x")] [("k", "(a0, b0) -> a0")]

    , testCase "top-level functions are instantiated at each use" $
        typesTo [ ("id", "\\x. x"), ("k", "\\x y. x"), ("it", "k (id 1) (id True)") ]
                [ ("id", "a0 -> a0"), ("k", "(a0, b0) -> a0"), ("it", "Int") ]

    , testCase "partial application gives an arrow over the rest" $
        typesTo [ ("k", "\\x y. x"), ("it", "k 1") ]
                [ ("k", "(a0, b0) -> a0"), ("it", "a0 -> Int") ]

    , testCase "a function's arity is part of its type" $
        typesTo [("it", "let apply = \\f. f 1 2 in apply (\\a b. a)")] [("it", "Int")]

    , testCase "let-bound recursive function" $
        typesTo [("it", "let f x = f x in f 1")] [("it", "a0")]

    , testCase "mutually recursive top-level functions" $
        typesTo [ ("ping", "\\n. pong n"), ("pong", "\\n. ping n"), ("it", "ping 1") ]
                [ ("ping", "a0 -> b0"), ("pong", "a0 -> b0"), ("it", "a0") ]

    , testCase "a function may refer to one defined after it" $
        typesTo [ ("it", "id 1"), ("id", "\\x. x") ]
                [ ("it", "Int"), ("id", "a0 -> a0") ]

    , testCase "three-way mutual recursion, used from outside the cycle" $
        typesTo [ ("it", "a 1")
                , ("a", "\\n. b n")
                , ("b", "\\n. c n")
                , ("c", "\\n. a n")
                , ("id", "\\x. x")
                , ("d", "\\n. id (a n)") ]
                [ ("it", "a0"), ("a", "a0 -> b0"), ("b", "a0 -> b0"), ("c", "a0 -> b0")
                , ("id", "a0 -> a0"), ("d", "a0 -> b0") ]

    , testCase "two cycles, one depending on the other" $
        typesTo [ ("p", "\\n. q (r n)"), ("q", "\\n. p n")
                , ("r", "\\n. s n"), ("s", "\\n. r 1") ]
                [ ("p", "Int -> a0"), ("q", "Int -> a0")
                , ("r", "Int -> a0"), ("s", "Int -> a0") ]

    , testCase "data constructors and case" $
        typesModuleTo [listDefn]
            [ ("it", eCase (DataCon () "Cons" [int 1, DataCon () "Nil" []])
                         [ (PDataCon "Cons" [PVar "x", PWild], eVar "x")
                         , (PDataCon "Nil" [], int 0) ]) ]
            [ ("it", "Int") ]

    , testCase "nullary constructor is polymorphic" $
        typesModuleTo [listDefn] [("it", DataCon () "Nil" [])] [("it", "List a0")]

    , testCase "every node is annotated" $
        annotatesTo [("id", "\\x. x"), ("it", "id 1")] "it" $
            App typeInt (Term (Var (tyArr [typeInt] typeInt) "id")) [Term (LitInt 1)]

    , testCase "over-application is rejected" $
        failsWith [("k", "\\x y. x"), ("it", "k 1 2 3")] "over-application"

    , testCase "applying a literal is rejected" $
        failsWith [("it", "1 2")] "not a function"

    , testCase "unbound variable is rejected" $
        failsWith [("it", "f 1")] "Not in scope: function f"

    , testCase "unknown arity is rejected" $
        failsWith [("it", "\\f. f 1")] "ambiguous arity"

    , testCase "passing a function of too few parameters is rejected" $
        failsWith [("it", "let apply = \\f. f 1 2 in apply (\\x. x)")] "over-application"

    , testCase "arity mismatch is rejected" $
        failsModuleWith [listDefn]
            [ ("it", DataCon () "Cons" [ Lam () ["x"] (eVar "x")
                                         , DataCon () "Cons" [ Lam () ["x", "y"] (eVar "x")
                                                             , DataCon () "Nil" [] ] ]) ]
            "arity mismatch"

    , testCase "too many constructor fields are rejected" $
        failsModuleWith [listDefn]
            [("it", DataCon () "Cons" [int 1, DataCon () "Nil" [], DataCon () "Nil" []])]
            "expects 2 field(s)"

    , testCase "a constructor given no fields is a function" $
        typesModuleTo [listDefn] [("it", DataCon () "Cons" [])]
            [("it", "(a0, List a0) -> List a0")]

    , testCase "a constructor given some fields is a function over the rest" $
        typesModuleTo [listDefn] [("it", DataCon () "Cons" [int 1])]
            [("it", "List Int -> List Int")]

    , testCase "constructor pattern field count is checked" $
        failsModuleWith [listDefn]
            [("it", eCase (DataCon () "Nil" []) [(PDataCon "Cons" [PVar "x"], eVar "x")])]
            "expects 2 field(s)"

    , testCase "arithmetic is on Ints" $
        typesTo [("it", "\\x y. x + y * 2")] [("it", "(Int, Int) -> Int")]

    , testCase "logic is on Bools" $
        typesTo [("it", "\\x y. x && y || True")] [("it", "(Bool, Bool) -> Bool")]

    , testCase "equality is Eq's, and gives a Bool" $
        typesTo [("eq", "\\x y. x == y")] [("eq", "(a0, a0) -> Bool")]

    , testCase "equality on functions is rejected" $
        failsWith [("it", "(\\x. x) == (\\x. x)")]
            "it needs Eq (a0 -> a0) for its use of ==, but there is no such instance"

    , testCase "equality on a type without an Eq instance is rejected" $
        failsModuleWith [listDefn]
            [("it", App () (Term (Var () "==")) [DataCon () "Cons" [int 1, DataCon () "Nil" []], DataCon () "Nil" []])]
            "it needs Eq (List Int) for its use of ==, but there is no such instance"

    , testCase "equality's operands must have the same type" $
        failsWith [("it", "1 == True")] "Unification fail"

    , testCase "subtraction and division are on Ints" $
        typesTo [("it", "\\x y. x - y / 2")] [("it", "(Int, Int) -> Int")]

    , testCase "inequality is Eq's, and gives a Bool" $
        typesTo [("ne", "\\x y. x /= y")] [("ne", "(a0, a0) -> Bool")]

    , testCase "ordering comparisons are Ord's, and give a Bool" $ do
        typesTo [("it", "\\x y. x < y")]  [("it", "(a0, a0) -> Bool")]
        typesTo [("it", "\\x y. x <= y")] [("it", "(a0, a0) -> Bool")]
        typesTo [("it", "\\x y. x > y")]  [("it", "(a0, a0) -> Bool")]
        typesTo [("it", "\\x y. x >= y")] [("it", "(a0, a0) -> Bool")]

    , testCase "comparisons combine with logic" $
        typesTo [("it", "\\x. 0 <= x && x < 10 || x == 100")] [("it", "Int -> Bool")]

    , testCase "ordering on a Bool is rejected" $
        failsWith [("it", "True < False")] "it needs Ord Bool for its use of <, but there is no such instance"

    , testCase "arithmetic on a Bool is rejected" $
        failsWith [("it", "1 + True")] "Unification fail"

    , testCase "logic on an Int is rejected" $
        failsWith [("it", "True && 1")] "Unification fail"

    , testCase "a binop is annotated with its result type" $
        annotatesTo [("it", "1 + 2")] "it" $
            BinOp typeInt Plus (Term (LitInt 1)) (Term (LitInt 2))

    , testCase "< is a use of Ord's" $
        annotatesTo [("it", "1 < 2")] "it" $
            App typeBool (Term (Var (tyArr [typeInt, typeInt] typeBool) "Core.Ord.<"))
                [Term (LitInt 1), Term (LitInt 2)]

    , testCase "== is a use of Eq's method" $
        annotatesTo [("it", "1 == 2")] "it" $
            App typeBool (Term (Var (tyArr [typeInt, typeInt] typeBool) "Core.Eq.=="))
                [Term (LitInt 1), Term (LitInt 2)]

    , testCase "a function called in a binop is found in the call graph" $
        typesTo [ ("it", "inc 1 + 1"), ("inc", "\\n. n + 1") ]
                [ ("it", "Int"), ("inc", "Int -> Int") ]

    , testCase "a signature fixes a polymorphic definition's type" $
        typesSignedTo [("id", "Int -> Int")] [("id", "\\x. x"), ("it", "id 1")]
                      [("id", "Int -> Int"), ("it", "Int")]

    , testCase "a signature's annotations reach every node" $
        annotatesSignedTo [("id", "Int -> Int")] [("id", "\\x. x")] "id" $
            Lam (tyArr [typeInt] typeInt) ["x"] (Term (Var typeInt "x"))

    , testCase "a definition that contradicts its signature is rejected" $
        failsSignedWith [("f", "Int -> Bool")] [("f", "\\x. x + 1")] "Unification fail"

    , testCase "a definition less polymorphic than its signature is rejected" $
        failsSignedWith [("f", "a -> a")] [("f", "\\x. x + 1")] "less polymorphic"

    , testCase "a signature's type variables are distinct" $
        failsSignedWith [("k", "(a, b) -> a")] [("k", "\\x y. y")] "less polymorphic"

    , testCase "a signature's arity is checked" $
        failsSignedWith [("k", "(a, b) -> a")] [("k", "\\x. \\y. x")] "arity mismatch"

    , testCase "a signed function is polymorphic in its own recursion" $
        typesSignedTo [("f", "a -> Int")]
                      [("f", "\\x. let g = f 1 in let h = f True in 0")]
                      [("f", "a0 -> Int")]

    , testCase "a signed function is used at its declared type" $
        failsSignedWith [("f", "Int -> Int")] [("f", "\\x. x"), ("it", "f True")] "Unification fail"

    , testCase "a signature for an undefined function is rejected" $
        failsSignedWith [("g", "Int")] [("it", "1")] "not defined"

    , testCase "duplicate parameters are rejected" $ do
        rejectsWith "f x x = x\nmain = f 1 2" "variable x is bound more than once in a function's parameters"
        rejectsWith "main = let f = \\x x. x in 1" "variable x is bound more than once in a function's parameters"
        compiles "f _ _ () () = 1\nmain = f 1 2 () ()"

    , testCase "a data type's duplicate type variables are rejected" $
        rejectsWith "data Pair a b a = Pair a b\nmain = 1" "type variable a is declared more than once in data type Pair"

    , testCase "arithmetic is on two Ints or two Words" $ do
        compiles "f : (Word, Word) -> Word\nf x y = x * y + 1w\ng x = x / 2w\nmain = toInt (f (g 3w) (toWord 4))"
        compiles "f : (Int, Int) -> Int\nf = g\ng x y = x + y\nmain = f 1 2"
        compiles "main = let h x = x + x in toInt (h 1w)"
        rejectsWith "main = toInt (1w + 1)" "    Word\n    Int"
        rejectsWith "g x y = x + y\nmain = toInt (g 1w 2w)" "    Int\n    Word"
        rejectsWith "main = toInt (\"a\" + \"b\")" "Bytes"
        rejectsWith "f : a -> a\nf x = x + x\nmain = 1" "would have to be Int"
        rejectsWith "main = 1w" "main must have type Int"

    , testCase "duplicate signatures are rejected" $
        failsSignedWith [("it", "Int"), ("it", "Int")] [("it", "1")] "duplicate type signature"

    , testCase "a signature's type constructors must exist" $
        failsSignedWith [("it", "Foo")] [("it", "1")] "Not in scope: type Foo"

    , testCase "if-then-else gives its branches' type" $
        typesTo [("f", "\\x. if x == 0 then x else x + 1")] [("f", "Int -> Int")]

    , testCase "if-then-else's condition must be a Bool" $
        failsWith [("it", "if 1 then 2 else 3")] "Unification fail"

    , testCase "if-then-else's branches must have the same type" $
        failsWith [("it", "if True then 1 else False")] "Unification fail"

    , testCase "pipeline runs if-then-else" $
        compiles "abs n = if n == 0 then 0 else n * 2\nmain = abs 3"

    , testCase "pipeline runs on a typed module, with Core in scope" $
        compiles "id x = x\nmain = case id True of\n  True -> 1\n  False -> 2"

    , testGroup "typeclasses"

        [ testCase "an unsigned function's context is the constraints it uses" $
            contextIs (classC <> "f x = c x + 1\nmain = 1") "Main.f" ["Main.C a0"]

        , testCase "a constraint on a constructed type reduces through its instance" $
            contextIs (classC <> "f x = c (Cons x Nil)\nmain = 1") "Main.f" ["Main.C a0"]

        , testCase "a constraint at a type with an instance and no context goes" $
            contextIs (classC <> "f x = c 1 + x\nmain = 1") "Main.f" []

        , testCase "a constraint at a type with no instance is rejected" $
            rejectsWith (classC <> "main = c \"s\"") "main needs C Bytes for its use of c, but there is no such instance"

        , testCase "a constraint on a type variable the type doesn't mention is ambiguous" $
            rejectsWith (classC <> "main = c Nil") "ambiguous constraint C a0 in main"

        , testCase "a signature must provide the constraints its definition needs" $
            rejectsWith (classC <> "f : a -> Int\nf x = c x\nmain = 1")
                "f needs C a, which its type signature a -> Int doesn't provide"

        , testCase "a signature's context provides them" $
            compiles (classC <> "f : C a => a -> Int\nf x = c (Cons x Nil)\nmain = f 2")

        , testCase "a signature's context only constrains its type's variables" $
            rejectsWith (classC <> "f : C Int => Int\nf = 1\nmain = 1") "can only constrain type variables"

        , testCase "a method's type must mention its class's variable" $
            rejectsWith "class D a\n    d : Int\nmain = 1" "doesn't mention class D's type variable a"

        , testCase "an instance's head is a constructor applied to distinct variables" $
            rejectsWith (classC <> "data Pair a b = Pair a b\ninstance C (Pair a a)\n    c p = 1\nmain = 1")
                "must be a type constructor applied to distinct type variables"

        , testCase "an instance's context only constrains its head's variables" $
            rejectsWith (classC <> "data Box a = Box a\ninstance C Int => C (Box a)\n    c b = 1\nmain = 1")
                "can only constrain its type variables"

        , testCase "an instance must define each method" $
            rejectsWith "class D a\n    d : a -> Int\n    e : a -> Int\ninstance D Int\n    d n = n\nmain = 1"
                "instance D Int doesn't define method e"

        , testCase "an instance can only define its class's methods" $
            rejectsWith (classC <> "data Box a = Box a\ninstance C (Box a)\n    c b = 1\n    other b = 2\nmain = 1")
                "other is not a method of class C"

        , testCase "an instance is unique" $
            rejectsWith (classC <> "instance C Bytes\n    c s = 1\ninstance C Bytes\n    c s = 2\nmain = 1")
                "duplicate instance C Bytes"

        , testCase "an instance method takes no more parameters than its type" $
            rejectsWith (classC <> "instance C Bytes\n    c s t = 1\nmain = 1") "arity mismatch"

        , testCase "polymorphic recursion through instances is rejected" $
            rejectsWith (classC <> nested "        N x -> c (Cons (N (Cons x Nil)) Nil)")
                "instance C (Nested a) needs C (Nested (List a0))"

        , testCase "polymorphic recursion through a constrained function and instances is rejected" $
            rejectsWith (classC <> nested "        N x -> g x" <> "g : C a => a -> Int\ng x = c (Cons (N (Cons x Nil)) Nil)\n")
                "polymorphic recursion is not supported"

        , testCase "an instance that only recurses at its own type is accepted" $
            compiles (classC <> nested "        N x -> c x")
        ]

    , testGroup "classes of type constructors"

        [ testCase "a method infers its class's constraint" $
            contextIs (functor <> "f x = fmap (\\n. n + 1) x\nmain = 1") "Main.f" ["Main.Functor a0"]

        , testCase "a constructor can be given some of its arguments" $
            compiles (functor <> "data Either a b = Left a | Right b\ninstance Functor (Either a)\n    fmap g x = case x of\n        Left l -> Left l\n        Right r -> Right (g r)\nmain = 1")

        , testCase "an instance must leave as many as the class takes" $ do
            rejectsWith (functor <> "instance Functor Int\n    fmap g x = x\nmain = 1")
                "class Functor is of types of kind * -> *, but Int has kind *, in instance Functor Int"
            rejectsWith (functor <> "instance Functor (List a)\n    fmap g x = x\nmain = 1")
                "class Functor is of types of kind * -> *, but List a has kind *"
            rejectsWith (functor <> "data Pair a b = Pair a b\ninstance Functor Pair\n    fmap g x = x\nmain = 1")
                "class Functor is of types of kind * -> *, but Pair has kind * -> * -> *"

        , testCase "a class of types can't have one that takes arguments" $
            rejectsWith "data List a = Nil | Cons a (List a)\ninstance Eq List\n    (==) x y = True\nmain = 1"
                "class Eq is of types of kind *, but List has kind * -> *, in instance Eq List"

        , testCase "a class's variable always takes the same number" $
            rejectsWith "class A f\n    a : f b -> f\nmain = 1"
                "in the type of method a"

        , testCase "a superclass's takes as many" $
            rejectsWith "class Eq f => A f\n    a : f b -> Int\nmain = 1"
                "class A is of types of kind * -> *, but its superclass Eq is of types of kind *"

        , testCase "a class with no methods takes what its superclass does" $
            compiles (functor <> "class Functor f => A f\ninstance A List\nmain = 1")

        , testCase "a signature gives a constrained variable as many" $
            rejectsWith (functor <> "f : Functor a => a -> Int\nf x = 1\nmain = 1")
                "type variable a has kind *, but class Functor is of types of kind * -> *, in the type signature for f"

        , testCase "a missing instance is reported" $
            rejectsWith (functor <> "data Box a = Box a\nmain = case fmap (\\x. x) (Box 1) of\n    Box n -> n") "Functor Box"

        , testCase "a method that does its function's effects is pure with a pure one" $ do
            let sized = functor <> "size xs = case xs of\n    Nil -> 0\n    Cons _ _ -> 1\n"
            compiles    (sized <> "f : List Int -> List Int\nf xs = fmap (\\x. x + 1) xs\nmain = 1")
            rejectsWith (sized <> "f : List Bytes -> List ()\nf xs = fmap putLine xs\nmain = 1") "effect IO"

        , testCase "polymorphic recursion in a method's own type variables is rejected" $
            rejectsWith (functor <> "data Nested a = Done | N a (Nested (List a))\ninstance Functor Nested\n    fmap g x = case x of\n        Done -> Done\n        N y rest -> N (g y) (fmap (\\ys. fmap g ys) rest)\nmain = 1")
                "instance Functor Nested calls fmap at type"
        ]

    , testGroup "superclasses"

        [ testCase "a superclass's method can be used with only the subclass's constraint" $
            compiles (classLe <> "f : Le a => (a, a) -> Int\nf x y = if x == y then 1 else if le x y then 2 else 3\nmain = f 1 2")

        , testCase "a superclass doesn't give its subclasses' methods" $
            rejectsWith (classLe <> "f : Eq a => (a, a) -> Bool\nf x y = le x y\nmain = 1")
                "f needs Le a, which its type signature Eq a => (a, a) -> Bool doesn't provide"

        , testCase "an inferred context leaves out what a superclass implies" $
            contextIs (classLe <> "g x y = x == y && le x y\nmain = 1") "Main.g" ["Main.Le a0"]

        , testCase "an instance needs its superclass's instance" $
            rejectsWith "class Le a\n    le : (a, a) -> Bool\nclass Le a => Lt a\n    lt : (a, a) -> Bool\ninstance Lt Int\n    lt x y = x < y\nmain = 1"
                "instance Lt Int needs an instance Le Int, for its superclass Le"

        , testCase "the superclass's instance may come later in the module" $
            compiles "class Le a\n    le : (a, a) -> Bool\nclass Le a => Lt a\n    lt : (a, a) -> Bool\ninstance Lt Int\n    lt x y = x < y\ninstance Le Int\n    le x y = x < y || x == y\nmain = 1"

        , testCase "a parametric instance's context must give its superclass instance's" $
            rejectsWith (classLe <> "data Box a = Box a\nclass Show a\n    show : a -> Int\ninstance Show a => Eq (Box a)\n    (==) x y = True\ninstance Le a => Le (Box a)\n    le x y = True\nmain = 1")
                "instance Le (Box a) needs Show a for its superclass instance Eq (Box a)"

        , testCase "a parametric instance's context can give its superclass instance's through a superclass" $
            compiles (classLe <> "data Box a = Box a\ninstance Eq a => Eq (Box a)\n    (==) x y = True\ninstance Le a => Le (Box a)\n    le x y = True\nmain = 1")

        , testCase "a superclass must constrain the class's own variable" $
            rejectsWith "class Eq b => A a\n    a : a -> Int\nmain = 1"
                "the superclasses of class A can only constrain its type variable a, not Eq b"

        , testCase "superclasses can't form a cycle" $ do
            rejectsWith "class B a => A a\n    a : a -> Int\nclass A a => B a\n    b : a -> Int\nmain = 1"
                "the superclasses of A, B form a cycle"
            rejectsWith "class A a => A a\n    a : a -> Int\nmain = 1"
                "the superclasses of A form a cycle"

        , testCase "polymorphic recursion through a superclass's instance is rejected" $
            rejectsWith (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "class C a"
                , "    c : a -> Int"
                , "instance C a => C (List a)"
                , "    c xs = 0"
                , "class C a => D a"
                , "    d : a -> Int"
                , "instance D a => D (List a)"
                , "    d xs = 0"
                , "data Nested a = N a"
                , "instance D a => D (Nested a)"
                , "    d n = 0"
                , "g : D b => b -> Int"
                , "g y = c y"
                , "instance D a => C (Nested a)"
                , "    c n = case n of"
                , "        N x -> g (N (Cons x Nil))"
                , "main = 1"
                ]) "polymorphic recursion is not supported"
        ]

    , testGroup "polymorphic recursion"

        [ testCase "a signed function calling itself at a larger type is rejected, though unused" $
            rejectsWith (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "f : (a, Int) -> Int"
                , "f x n = case n of"
                , "  0 -> 0"
                , "  _ -> f (Cons x Nil) (n - 1)"
                , "main = 7"
                ]) "f calls itself at type (List a0, Int) -> Int"

        , testCase "a cycle through a signed function is rejected" $
            rejectsWith (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "g : a -> Int"
                , "g x = h x"
                , "h x = g (Cons x Nil)"
                , "main = 7"
                ]) "h calls g at type List a0 -> Int"

        , testCase "recursion over a nested data type is rejected" $
            rejectsWith (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "data Nested a = Done | N a (Nested (List a))"
                , "depth : Nested a -> Int"
                , "depth t = case t of"
                , "  Done -> 0"
                , "  N x rest -> 1 + depth rest"
                , "main = 7"
                ]) "polymorphic recursion is not supported"

        , testCase "recursion that reorders type variables is accepted" $
            compiles (C8.unlines
                [ "f : (a, b, Int) -> Int"
                , "f x y n = if n == 0 then 0 else f y x (n - 1)"
                , "main = f 1 True 3"
                ])

        , testCase "recursion at a closed type is accepted" $
            compiles (C8.unlines
                [ "f : (a, Int) -> Int"
                , "f x n = if n == 0 then 0 else f True (n - 1)"
                , "main = f 1 3"
                ])

        , testCase "recursion at the same type is accepted" $
            compiles (C8.unlines
                [ "data List a = Nil | Cons a (List a)"
                , "map : (a -> b, List a) -> List b"
                , "map f xs = case xs of"
                , "  Nil -> Nil"
                , "  Cons y ys -> Cons (f y) (map f ys)"
                , "catMaybes xs = case xs of"
                , "  Nil -> Nil"
                , "  Cons Nothing ys -> catMaybes ys"
                , "  Cons (Just y) ys -> Cons y (catMaybes ys)"
                , "xs = catMaybes (map Just (Cons 1 Nil))"
                , "main = 0"
                ])
        ]

    , testGroup "a value defined in terms of itself"

        [ testCase "can't be stored in its own fields" $
            mapM_ (rejected . recursive)
                [ "Cons 1 xs"
                , "Cons 2 (Cons 3 xs)"
                , "let ys = Cons 3 xs in Cons 2 ys"
                , "Cons 1 (let ys = Cons 2 xs in ys)"
                , "Cons 1 (if hd Nil == 0 then xs else Nil)"
                , "Cons (hd (Cons 1 Nil)) xs" ]

        , testCase "nor used by a function in them" $
            rejectsWith (lists <> "main = let fs = Cons (\\n. n + size fs) Nil in size fs")
                "fs is defined in terms of itself, so it has to be written as a function"

        , testCase "nor used to find them" $
            mapM_ (rejected . recursive)
                [ "Cons 1 (tl xs)"
                , "Cons (hd xs + 1) Nil"
                , "Cons (case xs of\n    Nil -> 1\n    Cons y ys -> y) Nil"
                , "Cons 1 (if hd xs == 0 then xs else Nil)"
                , "Cons 1 (Cons (hd xs) Nil)" ]

        , testCase "isn't one that uses another of the same name" $
            compiles (recursive "Cons (let xs = Cons 1 Nil in hd xs) Nil")

        , testCase "nor through a function, or another name" $
            mapM_ (rejected . recursive)
                [ "Cons (call (\\n. hd xs + n) 5) Nil"
                , "let f = \\n. hd xs + n in Cons (f 1) Nil"
                , "let ys = xs in Cons (hd ys) Nil"
                , "let ys = Cons 1 xs in Cons (hd (tl ys)) Nil"
                , "let go n = if n == 0 then hd xs else go (n - 1) in Cons (go 3) Nil" ]

        , testCase "nor be what a function gives" $
            mapM_ (rejected . recursive) [ "xs", "tl xs", "cons7 xs", "if hd Nil == 0 then Cons 1 xs else Nil" ]

        , testCase "is found anywhere in a definition" $
            rejected (lists <> "f n = case n of\n    0 -> 0\n    _ -> (\\m. let xs = Cons m (tl xs) in hd xs) n\nmain = f 1")

        , testCase "can be a function" $
            mapM_ compiles
                [ "main = let f n = if n == 0 then 1 else f (n - 1) in f 3"
                , "main = let f = \\n. if n == 0 then 1 else f (n - 1) in f 3" ]

        , testCase "but not one that something else gives" $
            mapM_ (`rejectsWith` "f is defined in terms of itself, so it has to be written as a function")
                [ "g : (Int -> Int) -> Int -> Int\ng f = \\n. n + 1\nmain = let f = g (\\y. f y) in f 3"
                , lists <> "main = let f = (let fs = Cons f Nil in \\n. if n == 0 then size fs else f (n - 1)) in f 3" ]
        ]
    ]
    where
    recursive e = lists <> "main = let xs = " <> e <> " in hd xs"

    rejected src = rejectsWith src "s is defined in terms of itself, so it has to be written as a function"

    lists = C8.unlines
        [ "data List a = Nil | Cons a (List a)"
        , "hd : List Int -> Int"
        , "hd xs = case xs of"
        , "    Nil -> 0"
        , "    Cons y ys -> y"
        , "tl : List Int -> List Int"
        , "tl xs = case xs of"
        , "    Nil -> Nil"
        , "    Cons y ys -> ys"
        , "size : List a -> Int"
        , "size xs = case xs of"
        , "    Nil -> 0"
        , "    Cons y ys -> 1 + size ys"
        , "cons7 : List Int -> List Int"
        , "cons7 ys = Cons 7 ys"
        , "call : (Int -> Int, Int) -> Int"
        , "call f n = f n"
        ]

compiles :: ByteString -> Assertion
compiles src =
    fmap (>>= compileProgram mempty) (loadSource [] src) >>= \case
            Left err -> assertFailure (C8.unpack err)
            Right _  -> pure ()

-- | A class Le with superclass Eq, and an instance for Int.
classLe :: ByteString
classLe = C8.unlines
    [ "class Eq a => Le a"
    , "    le : (a, a) -> Bool"
    , "instance Le Int"
    , "    le x y = x < y || x == y"
    ]

-- | A class C with instances for Int and List.
functor :: ByteString
functor = C8.unlines
    [ "data List a = Nil | Cons a (List a)"
    , "class Functor f"
    , "    fmap : (a ->e b, f a) ->e f b"
    , "instance Functor List"
    , "    fmap g xs = case xs of"
    , "        Nil -> Nil"
    , "        Cons y ys -> Cons (g y) (fmap g ys)"
    ]

classC :: ByteString
classC = C8.unlines
    [ "data List a = Nil | Cons a (List a)"
    , "class C a"
    , "    c : a -> Int"
    , "instance C Int"
    , "    c n = n"
    , "instance C a => C (List a)"
    , "    c xs = case xs of"
    , "        Nil -> 0"
    , "        Cons y ys -> c y + c ys"
    ]

-- | An instance of C for Nested, with the given alternative, and a main.
nested :: ByteString -> ByteString
nested alt = C8.unlines
    [ "data Nested a = N a"
    , "instance C a => C (Nested a)"
    , "    c n = case n of"
    , alt
    , "main = 1"
    ]

contextIs :: ByteString -> ByteString -> [String] -> Assertion
contextIs src name expected =
    fmap (>>= inferProgram) (loadSource [] src) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> map renderPred (M.findWithDefault [] name (getContexts md)) @?= expected

rejectsWith :: ByteString -> String -> Assertion
rejectsWith src msg =
    fmap (>>= compileProgram mempty) (loadSource [] src) >>= \case
            Left err | msg `isInfixOf` C8.unpack err -> pure ()
                     | otherwise -> assertFailure [i|wrong error: #{err}|]
            Right _  -> assertFailure "expected an error"

listDefn :: DataDefn ByteString
listDefn = DataDefn "List" ["a"]
    [ DCon "Nil" []
    , DCon "Cons" [TyVar "a", TyApp (TyCon "List") (TyVar "a")] ]

parseModule :: [(ByteString, ByteString)] -> Either ByteString (Module (Expr () ByteString) ByteString)
parseModule defs = (\fs -> mempty { getFunDefns = fs }) <$> traverse (\(n, src) -> Fun n <$> runUntypedExpr src) defs

-- | Infers a module after merging Core into it.
infer :: Module (Expr () ByteString) ByteString
      -> IO (Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString))
infer = checkMain

inferEither :: Either ByteString (Module (Expr () ByteString) ByteString)
            -> IO (Either ByteString (Module (Expr (Type ByteString) ByteString) ByteString))
inferEither = either (pure . Left) infer

typesTo :: [(ByteString, ByteString)] -> [(ByteString, String)] -> Assertion
typesTo defs expected =
    either (assertFailure . ("parse error: " <>) . C8.unpack)
           (\md -> typesModuleTo [] [ (n, e) | Fun n e <- getFunDefns md ] expected)
           (parseModule defs)

typesModuleTo :: [DataDefn ByteString] -> [(ByteString, Expr () ByteString)] -> [(ByteString, String)] -> Assertion
typesModuleTo dataDefns defs expected =
    infer (mempty { getDataDefns = dataDefns, getFunDefns = [ Fun n e | (n, e) <- defs ] }) >>= \case
        Left err -> assertFailure $ "type error: " <> C8.unpack err
        Right md -> [ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md, not ("Copy$" `C8.isPrefixOf` n) ] @?= expected

annotatesTo :: [(ByteString, ByteString)] -> ByteString -> Expr (Type ByteString) ByteString -> Assertion
annotatesTo defs name expected =
    inferEither (parseModule defs) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> lookup name [ (n, e) | Fun n e <- getFunDefns md ] @?= Just expected

failsWith :: [(ByteString, ByteString)] -> String -> Assertion
failsWith defs msg =
    either (assertFailure . ("parse error: " <>) . C8.unpack)
           (\md -> failsModuleWith [] [ (n, e) | Fun n e <- getFunDefns md ] msg)
           (parseModule defs)

failsModuleWith :: [DataDefn ByteString] -> [(ByteString, Expr () ByteString)] -> String -> Assertion
failsModuleWith dataDefns defs msg =
    infer (mempty { getDataDefns = dataDefns, getFunDefns = [ Fun n e | (n, e) <- defs ] }) >>= \case
        Left err | msg `isInfixOf` C8.unpack err -> pure ()
                 | otherwise -> assertFailure [i|wrong error: #{err}|]
        Right md -> assertFailure [i|expected a type error, got: #{[ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md ]}|]

-- | Signatures, given as source, and definitions.
signedModule :: [(ByteString, ByteString)] -> [(ByteString, ByteString)]
             -> Either ByteString (Module (Expr () ByteString) ByteString)
signedModule sigs defs = do
    md <- parseModule defs
    ts <- traverse (\(n, t) -> runModule (n <> " : " <> t)) sigs
    pure md { getTypeSigs = concatMap getTypeSigs ts }

typesSignedTo :: [(ByteString, ByteString)] -> [(ByteString, ByteString)] -> [(ByteString, String)] -> Assertion
typesSignedTo sigs defs expected =
    inferEither (signedModule sigs defs) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> [ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md, not ("Copy$" `C8.isPrefixOf` n) ] @?= expected

annotatesSignedTo :: [(ByteString, ByteString)] -> [(ByteString, ByteString)] -> ByteString
                  -> Expr (Type ByteString) ByteString -> Assertion
annotatesSignedTo sigs defs name expected =
    inferEither (signedModule sigs defs) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> lookup name [ (n, e) | Fun n e <- getFunDefns md ] @?= Just expected

failsSignedWith :: [(ByteString, ByteString)] -> [(ByteString, ByteString)] -> String -> Assertion
failsSignedWith sigs defs msg =
    inferEither (signedModule sigs defs) >>= \case
        Left err | msg `isInfixOf` C8.unpack err -> pure ()
                 | otherwise -> assertFailure [i|wrong error: #{err}|]
        Right md -> assertFailure [i|expected a type error, got: #{[ (n, renderType (typeOf e)) | Fun n e <- getFunDefns md ]}|]

eVar :: ByteString -> Expr () ByteString
eVar = Term . Var ()

int :: Int -> Expr () ByteString
int = Term . LitInt

eCase :: Expr () ByteString -> [(Pattern ByteString, Expr () ByteString)] -> Expr () ByteString
eCase = Case ()

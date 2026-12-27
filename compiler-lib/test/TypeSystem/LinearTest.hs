module TypeSystem.LinearTest ( tests ) where

import Loader                  (loadSource)
import TypeSystem.CheckProgram (checkProgram)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8

import Test.Tasty       (TestTree, testGroup)
import Test.Tasty.HUnit (Assertion, assertFailure, testCase)

tests :: TestTree
tests = testGroup "Something linear"

    [ testGroup "is used up once"

        [ testCase "not twice" $
            refused "has already been used up"
                "f : Map Int Int -> Map Int Int\nf m =\n    let a = M.insert 1 1 m\n    M.drop a\n    M.insert 2 2 m\nmain = 0"

        , testCase "not never" $
            refused "never used up"
                "f : Map Int Int -> Int\nf m = M.size m\nmain = 0"

        , testCase "nor one that's made here" $
            refused "never used up"
                "f : Int -> Int\nf n =\n    let m = M.insert n n empty\n    M.size m\nmain = 0"

        , testCase "nor by a _" $
            refused "_ would forget it"
                "linear T = E | N T Int T\nf : T -> Int\nf t = open t of\n    N _ n r ->\n        leave r\n        n\n    E -> 0\nmain = 0"

        , testCase "on every path" $
            refused "by some of these alternatives"
                "f : (Bool, Map Int Int) -> Int\nf b m =\n    let u = if b then M.drop m else ()\n    3\nmain = 0"

        , testCase "not on the right of &&" $
            refused "may not be evaluated"
                "eat : Map Int Int -> Bool\neat m =\n    M.drop m\n    True\nf : (Bool, Map Int Int) -> Bool\nf b m = b && eat m\nmain = 0"

        , testCase "under one name" $
            refused "already been used up"
                "f : Map Int Int -> Map Int Int\nf m =\n    let a = m\n    M.drop a\n    m\nmain = 0"

        , testCase "not only viewed as it's made" $
            refused "nothing would use it up"
                "f : Int -> Int\nf n = M.size (M.insert n n empty)\nmain = 0"

        , testCase "by a fold's step" $
            refused "never used up"
                "f : List Int -> Map Int Int\nf xs = L.foldl (\\m x. empty) empty xs\nmain = 0"

        , testCase "and isn't part of itself" $
            refused "can't refer to itself"
                "linear T = E | N T Int T\nf : Int -> T\nf n =\n    let t = N t n E\n    t\nmain = 0"

        , testCase "so isn't a top-level value" $
            refused "top-level value"
                "top = M.insert 1 1 empty\nmain = 0"
        ]

    , testGroup "is only viewed before that"

        [ testCase "not after" $
            refused "already been used up"
                "f : Map Int Int -> Int\nf m =\n    M.drop m\n    M.size m\nmain = 0"

        , testCase "nor any part of it" $
            refused "still needed"
                "linear T = E | N T Int T\ng : view T -> Int\ng t = 1\nf : T -> Int\nf t = view t of\n    N l n r ->\n        leave t\n        g l\n    E ->\n        leave t\n        0\nmain = 0"

        , testCase "nor in the same call" $
            refused "still needed"
                "g : (view Map Int Int, Map Int Int) -> Int\ng a b =\n    M.drop b\n    M.size a\nf : Map Int Int -> Int\nf m = g m m\nmain = 0"

        , testCase "what's viewed can't be opened" $
            refused "only viewed here"
                "linear T = E | N T Int T\nf : view T -> Int\nf t = open t of\n    N l n r ->\n        leave l\n        leave r\n        n\n    E -> 0\nmain = 0"

        , testCase "or kept" $
            refused "can only view"
                "linear T = E | N T Int T\nf : view T -> T\nf t = view t of\n    N l n r -> l\n    E -> E\nmain = 0"

        , testCase "nor can a part of it" $
            refused "only viewed here"
                "linear T = E | N T Int T\nf : T -> Int\nf t =\n    let k = view t of\n            N l n r -> open l of\n                N a x b ->\n                    leave a\n                    leave b\n                    x\n                E -> n\n            E -> 0\n    leave t\n    k\nmain = 0"
        ]

    , testGroup "in a function"

        [ testCase "can only be viewed" $
            refused "a function can only view"
                "f : Map Int Int -> (Int -> Map Int Int)\nf m = \\k. M.insert k k m\nmain = 0"

        , testCase "which isn't called after" $
            refused "still needed"
                "f : Map Int Int -> Bool\nf m =\n    let has = \\k. M.contains k m\n    M.drop m\n    has 3\nmain = 0"

        , testCase "or given away with it" $
            refused "still needed"
                "g : (Int -> Bool, Map Int Int) -> Bool\ng f m =\n    M.drop m\n    f 3\nf : Map Int Int -> Bool\nf m = g (\\k. M.contains k m) m\nmain = 0"

        , testCase "or kept in something else" $
            refused "still needed"
                "f : Map Int Int -> Maybe (Int -> Bool)\nf m =\n    let has = Just (\\k. M.contains k m)\n    M.drop m\n    has\nmain = 0"

        , testCase "such as a stream" $
            refused "still needed"
                "f : (List Int, Map Int Int) -> List Int\nf xs m =\n    let s = S.begin xs |> S.filter (\\k. M.contains k m)\n    M.drop m\n    S.end s\nmain = 0"

        , testCase "can't be held by one that's given too few arguments" $
            refused "can't hold something linear"
                "f : Map Int Int -> (Int -> Map Int Int)\nf m =\n    let g = (\\a k. M.insert k k a) m\n    g\nmain = 0"

        , testCase "that views it isn't one that uses it up" $
            refused "doesn't treat its linear arguments"
                "use : (Map Int Int -> Int, Map Int Int) -> Int\nuse f m = f m\nf m = use M.size m\nmain = 0"

        , testCase "or the other way round" $
            refused "doesn't treat its linear arguments"
                "use : (view Map Int Int -> (), Map Int Int) -> ()\nuse f m =\n    f m\n    M.drop m\nf m = use M.drop m\nmain = 0"
        ]

    , testGroup "in other types"

        [ testCase "a List of them is linear" $ do
            accepted "f : Map Int Int -> List (Map Int Int)\nf m = Cons m Nil\nmain = 0"
            refused "already been used up"
                "f : (Map Int Int, Map Int Int) -> Maybe (List (Map Int Int))\nf a b =\n    let xs = Cons a Nil\n    leave (Cons b xs)\n    Just xs\nmain = 0"

        , testCase "and a type with one in a field" $ do
            accepted "Game = Game Int (Map Int Int)\nstep : Game -> Game\nstep g = open g of\n    Game n m -> Game (n + 1) (M.insert n n m)\nmain = 0"
            refused "never used up"
                "Game = Game Int (Map Int Int)\nscore : Game -> Int\nscore g = view g of\n    Game n _ -> n\nmain = 0"

        , testCase "and an f of one, whatever f is" $ do
            accepted "f : Functor f => f{e} (Map Int Int) -> f{e} (Map Int Int)\nf xs = map (\\m. M.insert 9 9 m) xs\nmain = 0"
            refused "already been used up"
                "f : Functor f => f{e} (Map Int Int) -> List (f{e} (Map Int Int))\nf xs = Cons xs (Cons xs Nil)\nmain = 0"

        , testCase "but not a List of Ints" $ do
            accepted "f : List Int -> List (List Int)\nf xs = Cons xs (Cons xs Nil)\nmain = 0"
            refused "only something linear can be opened"
                "f : List Int -> Int\nf xs = open xs of\n    Nil -> 0\n    Cons x _ -> x\nmain = 0"

        , testCase "map has to use each element once" $ do
            refused "already been used up"
                "Two a = Two a a\ninstance Functor Two\n    map f t = open t of\n        Two x y -> Two (f x) (f x)\nmain = 0"
            refused "never used up"
                "End a = End | More a\ninstance Functor End\n    map f t = End\nmain = 0"

        , testCase "a type variable has to be marked once" $
            refused "marked once"
                "dup : a -> a\ndup x = x\nf : Map Int Int -> Map Int Int\nf m = dup m\nmain = 0"

        , testCase "and then used once" $
            refused "already been used up"
                "P a = P a a\nf : once a -> P a\nf x = P x x\nmain = 0"

        , testCase "even by a function it's given" $
            refused "already been used up"
                "g : (once a, a -> Int) -> Int\ng x f = f x + f x\nmain = 0"

        , testCase "and not forgotten" $
            refused "never used up"
                "g : once a -> Int\ng x = 3\nmain = 0"

        , testCase "an instance that uses it twice" $
            refused "can't be used with something linear"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nf () = act (q ())\nmain = 0"

        , testCase "only something linear can be opened" $
            refused "only something linear"
                "f : List Int -> Int\nf xs = open xs of\n    Cons x _ -> x\n    Nil -> 0\nmain = 0"
        ]

    , testGroup "once, in an instance's head"

        [ testCase "is used just once by its methods" $
            refused "already been used up"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q (once r))\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nf () = act (q ())\nmain = 0"

        , testCase "has to be there, whatever the methods do" $
            refused "marked once where the instance is written"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q r)\n    act q = q\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nf () = act (q ())\nmain = 0"

        , testCase "has to be in its superclass's instance" $
            refused "superclass's instance"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\nclass Act f => More f\n    more : f a -> f a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\ninstance More (Q (once r))\n    more q = q\nmain = 0"

        , testCase "is needed in the instances that its context asks for" $
            refused "marked once where the instance is written"
                "Q r = Q (r -> Int)\nclass Act a\n    act : a -> a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\nlinear W a = W a\ninstance Act a => Act (W (once a))\n    act w = open w of\n        W a -> W (act a)\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nf () = act (W (Q eat))\nmain = 0"

        , testCase "is the only mark" $
            refused "only mark"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q (view r))\n    act q = q\n\n\nmain = 0"

        , testCase "isn't on the whole head" $
            refused "only mark"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (once Q r)\n    act q = q\n\n\nmain = 0"

        , testCase "is only on a type variable" $
            refused "only mark"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q (once (List r)))\n    act q = q\n\n\nmain = 0"

        , testCase "lets it be used with something linear" $
            accepted "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q (once r))\n    act q = q\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\ng : Q r a -> Q r a\ng q = q\nmain = view act (q ()) of\n    Q h -> h empty - 1"

        , testCase "is enough with a superclass that has it" $
            accepted "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\nclass Act f => More f\n    more : f a -> f a\n\ninstance Act (Q (once r))\n    act q = q\n\ninstance More (Q (once r))\n    more q = act q\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nmain = view more (q ()) of\n    Q h -> h empty - 1"

        , testCase "goes through a context" $
            accepted "Q r = Q (r -> Int)\nclass Act a\n    act : a -> a\n\ninstance Act (Q (once r))\n    act q = q\n\nlinear W a = W a\ninstance Act a => Act (W (once a))\n    act w = open w of\n        W a -> W (act a)\n\neat : Map Int Int -> Int\neat m =\n    M.drop m\n    1\nmain = open act (W (Q eat)) of\n    W p -> view p of\n        Q h -> h empty - 1"

        , testCase "isn't needed otherwise" $
            accepted "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\nmain = view act (Q (\\x. x + 1)) of\n    Q h -> h 1 - 4"
        ]

    , testGroup "and is accepted for"

        [ testCase "a fold that builds a map" $
            accepted "main =\n    let m = L.foldl (\\m x. M.insert x x m) empty (Cons 1 (Cons 2 (Cons 1 Nil)))\n    let n = M.size m\n    M.drop m\n    n - 2"

        , testCase "a lambda that views it, before it's used up" $
            accepted "f : Map Int Int -> Map Int Int\nf m =\n    let ks = L.filter (\\k. M.contains k m) (Cons 1 (Cons 5 Nil))\n    L.foldl (\\m2 k. M.delete k m2) m ks\nmain =\n    let m = f (M.insert 2 2 (M.insert 1 1 empty))\n    let n = M.size m\n    M.drop m\n    n - 1"

        , testCase "|>, and map" $
            accepted "main =\n    let m = empty |> M.insert 1 2 |> M.insert 2 3 |> map (\\x. x * 2)\n    let n = L.foldl (\\a b. a + b) 0 (M.values m)\n    M.drop m\n    n - 10"

        , testCase "a stream folded to a map" $
            accepted "main =\n    let m = S.iterate (\\x. x + 1) 1 |> S.take 10 |> S.fold (\\m x. M.insert x x m) empty\n    let n = M.size m\n    M.drop m\n    n - 10"

        , testCase "through a stage" $
            accepted "main =\n    let m = S.iterate (\\x. x + 1) 1 |> S.map (\\x. x * 2) |> S.take 10 |> S.fold (\\m x. M.insert x x m) empty\n    let n = M.size m\n    M.drop m\n    n - 10"

        , testCase "one inside another" $
            accepted "linear P a b = P a b\nswap : P (once a) (once b) -> P b a\nswap p = open p of\n    P a b -> P b a\nmain = open swap (P (M.insert 1 1 empty) (M.insert 2 2 (M.insert 3 3 empty))) of\n    P a b ->\n        let n = M.size a * 10 + M.size b\n        M.drop a\n        leave b\n        n - 21"

        , testCase "a copy, to keep both" $
            accepted "main =\n    let m = M.insert 1 1 empty\n    let old = copy m\n    let new = M.insert 2 2 m\n    let n = M.size old * 10 + M.size new\n    M.drop old\n    M.drop new\n    n - 12"

        , testCase "<>" $
            accepted "main =\n    let m = M.insert 1 1 empty <> M.insert 1 2 (M.insert 3 3 empty)\n    let n = M.size m * 10 + L.foldl (\\a b. a + b) 0 (M.values m)\n    M.drop m\n    n - 24"
        ]

    , testGroup "an instance has to keep its class's promises, wherever that's from"

        [ testCase "Copy" $
            refused "can only view" "Box = Box Bytes\ninstance Copy Box\n    copy b = b\nmain = 0"
        ]
    ]

check :: ByteString -> IO (Either ByteString ())
check src = (\mods -> () <$ (mods >>= checkProgram)) <$> loadSource [] (imports <> src <> "\n")
    where
    imports = "import Collections.List (List(..)) qualified as L\nimport Collections.Map (Map) qualified as M\nimport Collections.Stream (Stream) qualified as S\n"

accepted :: ByteString -> Assertion
accepted src = check src >>= either (assertFailure . C8.unpack) pure

refused :: ByteString -> ByteString -> Assertion
refused why src = check src >>= \case
    Right ()                        -> assertFailure "accepted"
    Left err | why `C8.isInfixOf` err -> pure ()
             | otherwise              -> assertFailure (C8.unpack err)

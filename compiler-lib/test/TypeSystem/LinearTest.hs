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
                "f : Map Int Int -> Map Int Int\nf m =\n    let a = M.insert 1 1 m\n    drop a\n    M.insert 2 2 m\nmain = 0"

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
                "f : (Bool, Map Int Int) -> Int\nf b m =\n    let u = if b then drop m else ()\n    3\nmain = 0"

        , testCase "not on the right of &&" $
            refused "may not be evaluated"
                "eat : Map Int Int -> Bool\neat m =\n    drop m\n    True\nf : (Bool, Map Int Int) -> Bool\nf b m = b && eat m\nmain = 0"

        , testCase "under one name" $
            refused "already been used up"
                "f : Map Int Int -> Map Int Int\nf m =\n    let a = m\n    drop a\n    m\nmain = 0"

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
                "f : Map Int Int -> Int\nf m =\n    drop m\n    M.size m\nmain = 0"

        , testCase "nor any part of it" $
            refused "still needed"
                "linear T = E | N T Int T\ng : view T -> Int\ng t = 1\nf : T -> Int\nf t = view t of\n    N l n r ->\n        leave t\n        g l\n    E ->\n        leave t\n        0\nmain = 0"

        , testCase "nor in the same call" $
            refused "still needed"
                "g : (view Map Int Int, Map Int Int) -> Int\ng a b =\n    drop b\n    M.size a\nf : Map Int Int -> Int\nf m = g m m\nmain = 0"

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
                "f : Map Int Int -> Bool\nf m =\n    let has = \\k. M.contains k m\n    drop m\n    has 3\nmain = 0"

        , testCase "or given away with it" $
            refused "still needed"
                "g : (Int -> Bool, Map Int Int) -> Bool\ng f m =\n    drop m\n    f 3\nf : Map Int Int -> Bool\nf m = g (\\k. M.contains k m) m\nmain = 0"

        , testCase "or kept in something else" $
            refused "still needed"
                "f : Map Int Int -> Maybe (Int -> Bool)\nf m =\n    let has = Just (\\k. M.contains k m)\n    drop m\n    has\nmain = 0"

        , testCase "such as a stream" $
            refused "still needed"
                "f : (List Int, Map Int Int) -> List Int\nf xs m =\n    let s = S.begin xs |> S.filter (\\k. M.contains k m)\n    drop m\n    S.end s\nmain = 0"

        , testCase "can't be held by one that's given too few arguments" $
            refused "can't hold something linear"
                "f : Map Int Int -> (Int -> Map Int Int)\nf m =\n    let g = (\\a k. M.insert k k a) m\n    g\nmain = 0"

        , testCase "that views it isn't one that uses it up" $
            refused "doesn't treat its linear arguments"
                "use : (Map Int Int -> Int, Map Int Int) -> Int\nuse f m = f m\nf m = use M.size m\nmain = 0"

        , testCase "or the other way round" $
            refused "doesn't treat its linear arguments"
                "use : (view Map Int Int -> (), Map Int Int) -> ()\nuse f m =\n    f m\n    drop m\nf m = use drop m\nmain = 0"

        , testCase "can't be used after in a box it's been got out of" $
            refused "still needed"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\nunBox : view Box a -> a\nunBox b = view b of\n    Box x -> x\nf : T -> Int\nf t =\n    let b = Box (\\k. sum t + k)\n    let g = unBox b\n    free t\n    g 1\nmain = 0"

        , testCase "or as something of a type variable's type" $
            refused "still needed"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nf : (T, (Int -> Int) -> a, a -> Int) -> Int\nf t wrap use =\n    let w = wrap (\\k. sum t + k)\n    free t\n    use w\nmain = 0"

        , testCase "that a class makes" $
            refused "still needed"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nclass K a\n    wrap : (Int -> Int) -> a\n    use : a -> Int\nW = W (Int -> Int)\ninstance K W\n    wrap g = W g\n    use w = view w of\n        W g -> g 1\nf : K a => (T, a) -> Int\nf t z =\n    let w = if True then wrap (\\k. sum t + k) else z\n    free t\n    use w\nmain = 0"

        , testCase "that views what's in a list that it was given to view" $
            refused "still needed"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nf : (view List a, view a -> Int) -> (Int -> Int)\nf xs m = view xs of\n    Nil -> \\k. k\n    Cons x xt -> \\k. m x + k\nfreeAll : List T -> ()\nfreeAll xs = open xs of\n    Nil -> ()\n    Cons x xt ->\n        free x\n        freeAll xt\ng : List T -> Int\ng ts =\n    let h = f ts sum\n    freeAll ts\n    h 1\nmain = 0"

        , testCase "but can be before" $
            accepted
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\nunBox : view Box a -> a\nunBox b = view b of\n    Box x -> x\nf : T -> Int\nf t =\n    let b = Box (\\k. sum t + k)\n    let g = unBox b\n    let r = g 1\n    free t\n    r\nmain = 0"
        ]

    , testGroup "what only views a type variable can be used with something linear"

        [ testCase "can't be if it gives that to something that uses it up" $
            refused "can't be used with something linear"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\neat : List (once a) -> ()\neat xs = open xs of\n    Nil -> ()\n    Cons x xt ->\n        leave x\n        eat xt\nf : view List a -> ()\nf xs = eat xs\nmain () =\n    let t = Cons (N E 5 E) Nil\n    f t\n    eat t\n    ()"

        , testCase "by a class's method either" $
            refused "can't be used with something linear"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\nclass D a\n    drop : a -> ()\ninstance D T\n    drop t = free t\nf : D a => view a -> Int\nf x =\n    drop x\n    1\nmain () =\n    let t = N E 5 E\n    let n = f t\n    let s = sum t\n    free t\n    ()"

        , testCase "or with a type that takes types" $
            refused "can't be used with something linear"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\nclass F f\n    eat : f (once a) -> ()\ninstance F Box\n    eat b = open b of\n        Box x -> leave x\ng : F f => view f a -> ()\ng q = eat q\nmain () =\n    let q = Box (N E 5 E)\n    g q\n    g q\n    eat q\n    ()"

        , testCase "or a function that calls itself by way of another" $
            refused "can't be used with something linear"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\neat : List (once a) -> ()\neat xs = open xs of\n    Nil -> ()\n    Cons x xt ->\n        leave x\n        eat xt\nevens : view List a -> Int\nevens xs = view xs of\n    Nil -> 0\n    Cons x xt -> odds xt\nodds : view List a -> Int\nodds xs = view xs of\n    Nil -> 1\n    Cons x xt ->\n        let n = evens xt\n        eat xs\n        n\nmain () =\n    let t = Cons (N E 5 E) (Cons E Nil)\n    let n = evens t\n    let m = evens t\n    leave t\n    ()"

        , testCase "or is given as an argument" $
            refused "can't be used with something linear"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\neat : List (once a) -> ()\neat xs = open xs of\n    Nil -> ()\n    Cons x xt ->\n        leave x\n        eat xt\nf : view List a -> ()\nf xs = eat xs\ncall : (view List T -> (), List T) -> ()\ncall g xs =\n    g xs\n    g xs\n    leave xs\nmain () =\n    call f (Cons (N E 5 E) Nil)\n    ()"

        , testCase "or that it's used up something of its own that it still needs" $
            refused "can't be used with something linear"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\nclass D a\n    drop : a -> ()\n    cp : view a -> a\n    run : view a -> Int\ninstance D T\n    drop t = free t\n    cp t = view t of\n        E -> E\n        N l n r -> N (cp l) n (cp r)\n    run t = sum t\nf : D a => view a -> Int\nf x =\n    let y = cp x\n    let g = \\k. run y + k\n    drop y\n    g 1\nok : D a => view a -> Int\nok x =\n    let y = cp x\n    let n = run y\n    drop y\n    n + run x\nmain () =\n    let t = N E 5 E\n    let n = f t\n    free t\n    ()"

        , testCase "but can be if all that it does is view it" $
            accepted
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\nclass D a\n    drop : a -> ()\n    cp : view a -> a\n    run : view a -> Int\ninstance D T\n    drop t = free t\n    cp t = view t of\n        E -> E\n        N l n r -> N (cp l) n (cp r)\n    run t = sum t\nf : D a => view a -> Int\nf x =\n    let y = cp x\n    let g = \\k. run y + k\n    drop y\n    g 1\nok : D a => view a -> Int\nok x =\n    let y = cp x\n    let n = run y\n    drop y\n    n + run x\nmain () =\n    let t = N E 5 E\n    let n = ok t\n    free t\n    ()"

        , testCase "and with something ordinary whatever it does" $
            accepted
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\neat : List (once a) -> ()\neat xs = open xs of\n    Nil -> ()\n    Cons x xt ->\n        leave x\n        eat xt\nf : (view List a, view List b) -> Int\nf xs ys = view xs of\n    Nil -> 0\n    Cons x xt -> g xt ys\ng : (view List a, view List b) -> Int\ng xs ys =\n    eat ys\n    f xs ys\nmain () =\n    let t = Cons (N E 5 E) (Cons E Nil)\n    let n = f t (Cons 1 Nil)\n    let m = f t (Cons 1 Nil)\n    leave t\n    ()"

        , testCase "a Drop has to use up all that could be linear" $
            refused "never used up"
                "linear Box a = Box a\ninstance Drop (Box (once a))\n    drop b = open b of\n        Box x -> ()\nmain = 0"

        , testCase "a Foldable's look has to only look" $
            refused "only viewed here"
                "Box a = Box a\ninstance Foldable Box\n    fold f z b = view b of\n        Box x -> f z x\n    look f z b = open b of\n        Box x -> f z x\nmain () = iter (\\_. ()) (Box 1)"

        , testCase "and an instance's method has to only view what its class says" $
            refused "only viewed here"
                "linear T = E | N T Int T\nsum : view T -> Int\nsum t = view t of\n    E -> 0\n    N l n r -> sum l + n + sum r\nfree : T -> ()\nfree t = open t of\n    E -> ()\n    N l n r ->\n        free l\n        free r\nBox a = Box a\neat : List (once a) -> ()\neat xs = open xs of\n    Nil -> ()\n    Cons x xt ->\n        leave x\n        eat xt\nclass C c\n    size : (view List a, c) -> Int\ninstance C Int\n    size xs c =\n        eat xs\n        c\nmain () =\n    let t = Cons (N E 5 E) Nil\n    let n = size t 1\n    eat t\n    ()"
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
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nf () = act (q ())\nmain = 0"

        , testCase "only something linear can be opened" $
            refused "only something linear"
                "f : List Int -> Int\nf xs = open xs of\n    Cons x _ -> x\n    Nil -> 0\nmain = 0"
        ]

    , testGroup "once, in an instance's head"

        [ testCase "is used just once by its methods" $
            refused "already been used up"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q (once r))\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nf () = act (q ())\nmain = 0"

        , testCase "has to be there, whatever the methods do" $
            refused "marked once where the instance is written"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q r)\n    act q = q\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nf () = act (q ())\nmain = 0"

        , testCase "has to be in its superclass's instance" $
            refused "superclass's instance"
                "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\nclass Act f => More f\n    more : f a -> f a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\ninstance More (Q (once r))\n    more q = q\nmain = 0"

        , testCase "is needed in the instances that its context asks for" $
            refused "marked once where the instance is written"
                "Q r = Q (r -> Int)\nclass Act a\n    act : a -> a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\nlinear W a = W a\ninstance Act a => Act (W (once a))\n    act w = open w of\n        W a -> W (act a)\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nf () = act (W (Q eat))\nmain = 0"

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
            accepted "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q (once r))\n    act q = q\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\ng : Q r a -> Q r a\ng q = q\nmain = view act (q ()) of\n    Q h -> h empty - 1"

        , testCase "is enough with a superclass that has it" $
            accepted "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\nclass Act f => More f\n    more : f a -> f a\n\ninstance Act (Q (once r))\n    act q = q\n\ninstance More (Q (once r))\n    more q = act q\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nq : () -> Q (Map Int Int) Int\nq () = Q eat\nmain = view more (q ()) of\n    Q h -> h empty - 1"

        , testCase "goes through a context" $
            accepted "Q r = Q (r -> Int)\nclass Act a\n    act : a -> a\n\ninstance Act (Q (once r))\n    act q = q\n\nlinear W a = W a\ninstance Act a => Act (W (once a))\n    act w = open w of\n        W a -> W (act a)\n\neat : Map Int Int -> Int\neat m =\n    drop m\n    1\nmain = open act (W (Q eat)) of\n    W p -> view p of\n        Q h -> h empty - 1"

        , testCase "isn't needed otherwise" $
            accepted "Q r a = Q (r -> Int)\nclass Act f\n    act : f a -> f a\n\ninstance Act (Q r)\n    act q = view q of\n        Q g -> Q (\\x. g x + g x)\n\nmain = view act (Q (\\x. x + 1)) of\n    Q h -> h 1 - 4"
        ]

    , testGroup "and is accepted for"

        [ testCase "a fold that builds a map" $
            accepted "main =\n    let m = L.foldl (\\m x. M.insert x x m) empty (Cons 1 (Cons 2 (Cons 1 Nil)))\n    let n = M.size m\n    drop m\n    n - 2"

        , testCase "a lambda that views it, before it's used up" $
            accepted "f : Map Int Int -> Map Int Int\nf m =\n    let ks = L.filter (\\k. M.contains k m) (Cons 1 (Cons 5 Nil))\n    L.foldl (\\m2 k. M.delete k m2) m ks\nmain =\n    let m = f (M.insert 2 2 (M.insert 1 1 empty))\n    let n = M.size m\n    drop m\n    n - 1"

        , testCase "|>, and map" $
            accepted "main =\n    let m = empty |> M.insert 1 2 |> M.insert 2 3 |> map (\\x. x * 2)\n    let n = L.foldl (\\a b. a + b) 0 (M.values m)\n    drop m\n    n - 10"

        , testCase "a stream folded to a map" $
            accepted "main =\n    let m = S.from 1 |> S.take 10 |> S.fold (\\m x. M.insert x x m) empty\n    let n = M.size m\n    drop m\n    n - 10"

        , testCase "through a stage" $
            accepted "main =\n    let m = S.from 1 |> S.map (\\x. x * 2) |> S.take 10 |> S.fold (\\m x. M.insert x x m) empty\n    let n = M.size m\n    drop m\n    n - 10"

        , testCase "one inside another" $
            accepted "linear P a b = P a b\nswap : P (once a) (once b) -> P b a\nswap p = open p of\n    P a b -> P b a\nmain = open swap (P (M.insert 1 1 empty) (M.insert 2 2 (M.insert 3 3 empty))) of\n    P a b ->\n        let n = M.size a * 10 + M.size b\n        drop a\n        leave b\n        n - 21"

        , testCase "a copy, to keep both" $
            accepted "main =\n    let m = M.insert 1 1 empty\n    let old = copy m\n    let new = M.insert 2 2 m\n    let n = M.size old * 10 + M.size new\n    drop old\n    drop new\n    n - 12"

        , testCase "<>" $
            accepted "main =\n    let m = M.insert 1 1 empty <> M.insert 1 2 (M.insert 3 3 empty)\n    let n = M.size m * 10 + L.foldl (\\a b. a + b) 0 (M.values m)\n    drop m\n    n - 24"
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

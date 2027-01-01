module TypeSystem.EffectsTest ( tests ) where

import Core.Module             (Fun (..), Module (..), ModuleName (..))
import Loader                  (fromDisk, libraryDir, loadWith)
import Parse.LexAndParse       (runModule)
import Pipeline                (compileProgram)
import Support                 (checkMain)
import TypeSystem.Class        (TypeOf (..))
import TypeSystem.Types        (renderType)

import           Data.ByteString         (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List               (isInfixOf)
import           Data.String.Interpolate (i)
import           Test.Tasty              (TestTree, testGroup)
import           Test.Tasty.HUnit        (Assertion, assertFailure, testCase, (@?=))

tests :: TestTree
tests = testGroup "TypeSystem.Effects"

    [ testGroup "calls"

        [ testCase "an IO function can call IO" $
            accepts ["f : Int ->{IO} Int", "f n = put (put n)"]

        , testCase "a pure function can't" $
            rejects ["f : Int -> Int", "f n = put n"]
                "f: effect IO isn't allowed by its type signature Int -> Int"

        , testCase "nor through another function" $
            rejects ["g n = put n", "f : Int -> Int", "f n = g n + 1"] "effect IO isn't allowed"

        , testCase "nor through a local one" $
            rejects ["f : Int -> Int", "f n = let g = \\x. put x in g n"] "effect IO isn't allowed"

        , testCase "nor in a branch, an operand, a scrutinee or an argument" $ do
            rejects ["f : Int -> Int", "f n = if n == 0 then put n else n"]          "effect IO"
            rejects ["f : Int -> Int", "f n = 1 + put n"]                            "effect IO"
            rejects ["f : Int -> Int", "f n = case put n of", "    _ -> n"]          "effect IO"
            rejects ["f : Int -> List Int", "f n = Cons (put n) Nil"]                "effect IO"

        , testCase "a partial call is pure" $
            accepts ["put2 : (Int, Int) ->{IO} Int", "put2 a b = put a", "f : Int -> Int ->{IO} Int", "f n = put2 n"]

        , testCase "a lambda is pure until it's called" $ do
            accepts ["f : Int -> () ->{IO} Int", "f n = \\(). put n"]
            rejects ["f : Int -> () -> Int", "f n = \\(). put n"] "effect IO"

        , testCase "a signature's effects hold even if the definition is pure" $
            rejects ["f : Int ->{IO} Int", "f n = n", "g : Int -> Int", "g n = f n"] "effect IO"
        ]

    , testGroup "functions that take functions"

        [ testCase "map is as effectful as its argument" $ do
            accepts ["f : List Int -> List Int", "f xs = map (\\x. x + 1) xs"]
            accepts ["f : List Int ->{IO} List Int", "f xs = map put xs"]
            rejects ["f : List Int -> List Int", "f xs = map put xs"] "effect IO"

        , testCase "a pure map can't be given IO" $
            rejects [ "pureMap : (a -> b, List a) -> List b", "pureMap f xs = map f xs"
                    , "f : List Int ->{IO} List Int", "f xs = pureMap put xs" ]
                "f: effect IO isn't allowed by the type of pureMap, (a -> b, List a) -> List b"

        , testCase "a function taking IO can be given a pure function" $
            accepts [ "mapIO : (a ->{IO} b, List a) ->{IO} List b", "mapIO f xs = map f xs"
                    , "f : List Int ->{IO} List Int", "f xs = mapIO (\\x. x + 1) xs" ]

        , testCase "one variable covers two functions" $ do
            accepts (compose <> ["f : Int ->{IO} Int", "f x = compose put inc x"])
            accepts (compose <> ["f : Int ->{IO} Int", "f x = compose inc put x"])
            accepts (compose <> ["f : Int -> Int", "f x = compose inc inc x"])
            rejects (compose <> ["f : Int -> Int", "f x = compose inc put x"]) "effect IO"

        , testCase "two variables, both in the result" $ do
            accepts (compose2 <> ["f : Int ->{IO} Int", "f x = compose2 put inc x"])
            rejects (compose2 <> ["f : Int -> Int", "f x = compose2 put inc x"]) "effect IO"

        , testCase "a signature must say it has its argument's effects" $ do
            rejects ["apply : (a ->{e} b, a) -> b", "apply f x = f x"] "effect e isn't allowed"
            rejects ["apply : (a ->{e} b, a ->{g} b, a) ->{e} b", "apply f h x = h x"] "effect g isn't allowed"

        , testCase "a function's effect variable doesn't allow IO" $
            rejects ["apply : (Int ->{e} b, Int) ->{e} b", "apply f x = f (put x)"] "effect IO isn't allowed"

        , testCase "one function used as pure and as IO" $
            accepts [ "pureMap : (a -> b, List a) -> List b", "pureMap f xs = map f xs"
                    , "mapIO : (a ->{IO} b, List a) ->{IO} List b", "mapIO f xs = map f xs"
                    , "f : (a -> a, List a) ->{IO} List a", "f g xs = mapIO g (pureMap g xs)" ]
        ]

    , testGroup "inference"

        [ testCase "a parameter's effects are left open" $
            infers ["it f xs = map f xs"] "(a0 ->{c0} b0, List a0) ->{c0} List b0"

        , testCase "effects are added to the parameter's" $
            infers ["it f xs = map f (map put xs)"] "(Int ->{b0} a0, List Int) ->{IO, b0} List a0"

        , testCase "a parameter passed where only IO is allowed" $
            infers [ "mapIO : (a ->{IO} b, List a) ->{IO} List b", "mapIO f xs = map f xs", "it f xs = mapIO f xs"]
                "(a0 ->{IO} b0, List a0) ->{IO} List b0"

        , testCase "a parameter passed where it must be pure" $
            infers [ "pureMap : (a -> b, List a) -> List b", "pureMap f xs = map f xs", "it f xs = pureMap f xs"]
                "(a0 -> b0, List a0) -> List b0"

        , testCase "a parameter passed to both" $
            infers [ "pureMap : (a -> b, List a) -> List b", "pureMap f xs = map f xs"
                   , "mapIO : (a ->{IO} b, List a) ->{IO} List b", "mapIO f xs = map f xs"
                   , "it f xs = mapIO f (pureMap f xs)" ]
                "(a0 -> a0, List a0) ->{IO} List a0"

        , testCase "a pure function" $
            infers ["it x = x + 1"] "Int -> Int"

        , testCase "recursion" $
            infers ["it n = if n == 0 then 0 else it (put n)"] "Int ->{IO} Int"

        , testCase "mutual recursion" $
            infers ["g n = it n", "it n = if n == 0 then put n else g (n - 1)"] "Int ->{IO} Int"

        , testCase "branches with different effects" $
            infers ["it b = if b then put else inc", "inc : Int -> Int", "inc n = n + 1"] "Bool -> Int ->{IO} Int"
        ]

    , testGroup "evaluated in place"

        [ testCase "a top-level value must be pure" $
            rejects ["x = put 1"] "x: effect IO isn't allowed in a top-level value, which must be pure"

        , testCase "with a signature too" $
            rejects ["x : Int", "x = put 1"] "in a top-level value"

        , testCase "but can be an IO function" $
            accepts ["x = put", "y = \\(). put 1"]

        , testCase "the entry point can do IO if it's a function" $ do
            runs ["main () = put 1"]
            runs ["main : () ->IO Int", "main () = put 1 + put 2"]
            runs ["run () = put 1", "main = run"]

        , testCase "but not if it's a value" $ do
            runs ["main = 1", "x = main"]
            compiles [] (C8.unlines (init prelude <> ["main = put 1"])) >>=
                fails "main: effect IO isn't allowed in a top-level value, which must be pure: to do IO, define main () = ..."
            compiles [] (C8.unlines (init prelude <> ["main : Int", "main = put 1 + put 2"])) >>=
                fails "main: effect IO isn't allowed in a top-level value"

        , testCase "nor can a value it uses" $
            compiles [] (C8.unlines (init prelude <> ["x = put 1", "main = x"])) >>=
                fails "x: effect IO isn't allowed in a top-level value"

        , testCase "a local value can do IO" $
            accepts ["f : Int ->{IO} Int", "f n = let x = put n in x + 1"]

        , testCase "but not if it refers to itself" $
            rejects ["f : Int ->{IO} List Int", "f n = let xs = Cons (put n) xs in xs"]
                "in the definition of xs, which refers to itself"

        , testCase "a local recursive function can do IO" $
            accepts ["f : Int ->{IO} Int", "f n = let g m = if m == 0 then 0 else g (put (m - 1)) in g n"]
        ]

    , testGroup "data"

        [ testCase "a list of actions is pure, and running it isn't" $ do
            accepts (runAll <> ["later : List Int -> List (() ->{IO} Int)", "later xs = map (\\x. \\(). put x) xs"])
            accepts (runAll <> ["f : List Int ->{IO} List Int", "f xs = runAll (map (\\x. \\(). put x) xs)"])
            rejects (runAll <> ["f : List Int -> List Int", "f xs = runAll (map (\\x. \\(). put x) xs)"]) "effect IO"

        , testCase "pure and IO functions in one list" $
            infers ["it = Cons put (Cons (\\x. x) Nil)"] "List (Int ->{IO, a0} Int)"

        , testCase "a field's effects are kept" $ do
            accepts ["data Box = Box (Int ->{IO} Int)", "f : Box ->{IO} Int", "f b = case b of", "    Box g -> g 1"]
            rejects ["data Box = Box (Int ->{IO} Int)", "f : Box -> Int", "f b = case b of", "    Box g -> g 1"] "effect IO"

        , testCase "a pure field can't be given IO" $ do
            accepts ["data Box = Box (Int -> Int)", "b = Box (\\x. x)"]
            rejects ["data Box = Box (Int -> Int)", "b = Box put"] "b: effect IO isn't allowed by constructor Box"

        , testCase "IO can't be hidden in a type argument" $
            rejects [ "data Box a = Box a", "unbox b = case b of", "    Box g -> g"
                    , "f : Int -> Int", "f n = (unbox (Box put)) n" ] "effect IO"

        , testCase "nor by a declared type argument" $
            rejects ["xs : List (Int -> Int)", "xs = Cons put Nil"] "effect IO"
        ]

    , testGroup "data types with effects"

        [ testCase "running one has its effects" $ do
            accepts (box <> ["f : Int ->{IO} Int", "f n = open (Box put) n", "g : Int -> Int", "g n = open (Box (\\x. x)) n"])
            rejects (box <> ["f : Int -> Int", "f n = open (Box put) n"]) "effect IO"

        , testCase "one with an open effect is both pure and IO" $
            accepts (box <> [ "both : Box e Int", "both = Box (\\x. x)", "f : Box {} Int -> Int", "f b = 1"
                            , "g : Box {IO} Int -> Int", "g b = 1", "h = f both + g both" ])

        , testCase "what's declared pure can't be given IO" $ do
            rejects (box <> ["b : Box {} Int", "b = Box put"]) "effect IO"
            rejects (box <> ["b : Box e Int", "b = Box put"]) "effect IO"
            rejects (box <> ["f : Box {IO} Int -> Box {} Int", "f b = b"]) "effect IO"

        , testCase "an inferred one" $ do
            infers (box <> ["it = Box put"]) "Box {IO, a0} Int"
            infers (box <> ["it = Box (\\x. x)"]) "Box a0 Int"
            infers (box <> ["it b = open b 1"]) "Box b0 a0 ->{b0} a0"

        , testCase "with one effect where that says as much" $ do
            infers (box <> ["it f b = if True then b else Box f"]) "(Int ->{b0} a0, Box b0 a0) -> Box b0 a0"
            -- running this only does what f does
            infers (box <> ["it f b = if f 1 == 1 then b else Box f"]) "(Int ->{a0} Int, Box {a0, b0} Int) ->{a0} Box {a0, b0} Int"

        , testCase "effects are passed to another data type's" $ do
            accepts (box <> ["data Outer e = Outer (Box e Int)", "f : Outer e ->{e} Int", "f o = case o of", "    Outer b -> open b 1"])
            rejects (box <> ["data Outer e = Outer (Box e Int)", "f : Outer e -> Int", "f o = case o of", "    Outer b -> open b 1"]) "effect e"
        ]

    , testGroup "a class of containers"

        [ testCase "mapping has no effects, for one that keeps them too" $ do
            accepts (functor <> ["f : List Int -> List Int", "f xs = fmap (\\x. x + 1) (fmap (\\x. x) xs)"])
            accepts (functor <> ["f : Box {IO} Int -> Box {IO} Int", "f b = fmap (\\x. x + 1) b"])
            accepts (functor <> ["f : (a -> b, Box e a) -> Box e b", "f g b = fmap g b"])
            rejects (functor <> ["f : List Int ->{IO} List Int", "f xs = fmap put xs"]) "f: effect IO isn't allowed by the type of fmap"
            rejects (functor <> ["f : Box {IO} Int -> Box {IO} Int", "f b = fmap put b"]) "f: effect IO isn't allowed by the type of fmap"
            rejects (functor <> ["f : (a ->{e} b, List a) ->{e} List b", "f g xs = fmap g xs"]) "effect e"

        , testCase "without a signature" $ do
            infers (functor <> ["it g x = fmap g x"]) "(a0 -> b0, c0 a0) -> c0 b0"
            infers (functor <> ["it g xs = fmap g (Cons 1 xs)"]) "(Int -> a0, List Int) -> List a0"

        , testCase "the prelude's says what to use" $
            rejects ["f : Maybe Int ->{IO} Maybe Int", "f m = Core.map put m"] "traverse is for a function with effects"

        , testCase "one for functions with effects, that runs them now" $ do
            accepts (functor <> trav <> ["f : List Int ->{IO} List Int", "f xs = trav put (fmap (\\x. x + 1) xs)"])
            rejects (functor <> trav <> ["f : List Int -> List Int", "f xs = trav put xs"]) "effect IO"
            accepts (functor <> trav <> ["f : (T f, T g) => (f Int, g Int) ->{IO} f Int", "f x y = let z = trav put y in trav put (fmap (\\n. n) x)"])
            rejects (functor <> trav <> ["f : T f => f Int -> f Int", "f x = trav put x"]) "effect IO"

        , testCase "a type's own, that keeps its function's effects for later" $ do
            accepts (box <> own <> ["f : Box {IO} Int -> Box {IO} Int", "f b = later put b"])
            rejects (box <> own <> ["f : Box {} Int -> Box {} Int", "f b = later put b"]) "effect IO"

        , testCase "an instance's kind" $ do
            rejects (functor <> ["instance F Int", "    fmap g x = x"]) "class F is of types of kind * -> *, but Int has kind *"
            rejects (box <> fclass <> ["instance F Box", "    fmap g x = x"]) "class F is of types of kind * -> *, but Box has kind effect -> * -> *"
            rejects (functor <> ["f : F f => f{e} Int -> Int", "f x = 1"]) "type variable f has kind effect -> * -> *, but class F is of types of kind * -> *"
        ]

    , testGroup "a type variable that's given an effect"

        [ testCase "stands for a type that has one, and nothing else" $ do
            accepts (box <> keep <> ["f : Box {IO} Int -> Int", "f b = keep b"])
            rejects (box <> keep <> ["instance K List", "    keep xs = 1"]) "class K is of types of kind effect -> * -> *, but List has kind * -> *"
            rejects (box <> keep <> ["f : Box {} Int -> Int", "f b = keep b", "g : Box e Int -> Int", "g b = keep b"]) "g: "
            rejects (box <> ["f : g{IO} Int -> Int", "f x = 1", "h : List Int -> Int", "h xs = f xs"]) "Unification fail"

        , testCase "in a data type" $ do
            accepts (box <> wrap <> ["f : Wrap Box {IO} Int -> Box {IO} Int", "f w = case w of", "    Wrap b -> b"])
            rejects (box <> wrap <> ["f : Wrap Box {IO} Int -> Box {} Int", "f w = case w of", "    Wrap b -> b"]) "effect IO"
            rejects (box <> wrap <> ["f : Wrap List {} Int -> Int", "f w = 1"]) "Wrap needs an argument of kind effect -> * -> *, but List has kind * -> *"
        ]

    , testGroup "a type that would hide an effect"

        [ testCase "itself" $ do
            -- its effect dropped by taking it apart
            rejects (stream <> ["f : Stream {IO} r a -> Stream {} r a", "f s = case s of", "    Stream g -> Stream g"]) "effect"
            -- by wrapping it
            rejects (stream <> ["f : Stream e r a -> Stream {} r a", "f s = case s of", "    Stream g -> Stream (\\k r. g k r)"]) "effect"
            -- changed to another variable
            rejects (stream <> ["f : Stream e r a -> Stream g r a", "f s = case s of", "    Stream g -> Stream (\\k r. g k r)"]) "effect"
            -- run as if pure
            rejects (stream <> ["f : (Stream {IO} Int Int) -> Next Int", "f s = case s of", "    Stream g -> g (\\r x. More r) 0"]) "effect"
            -- given IO inside
            rejects (stream <> ["f : Stream {} r Int -> Stream {} r Int", "f s = case s of", "    Stream g -> Stream (\\k r. g (\\q x. k q (put x)) r)"]) "effect"
            -- claimed to be open with IO inside
            rejects (stream <> ["f : Int -> Stream e r Int", "f n = Stream (\\k r. k r (put n))"]) "effect"
            -- without a signature
            rejects (stream <> ["un s = case s of", "    Stream g -> Stream (\\k r. g (\\q x. k q (put x)) r)", "f : Stream {} r Int -> Stream {} r Int", "f s = un s"]) "effect"
            -- through a type parameter
            rejects (stream <> ["data Box a = Box a", "f : Box (Stream {IO} r a) -> Box (Stream {} r a)", "f b = b"]) "effect"
            -- through a higher-kinded one
            rejects (stream <> ["data Hk p e a = Hk (p e a)", "data B e a = B (Int ->{e} a)", "f : Hk B {IO} a -> Hk B {} a", "f h = case h of", "    Hk x -> Hk x"]) "effect"
            -- in a local function
            rejects (stream <> ["f : Int -> Stream {} r Int", "f n = let g = \\k r. k r (put n) in Stream g"]) "effect"

        ]

    , testGroup "classes"

        [ testCase "a method can do IO" $ do
            accepts (classRun <> ["f : Int ->{IO} Int", "f n = run n"])
            rejects (classRun <> ["f : Int -> Int", "f n = run n"]) "effect IO"

        , testCase "an instance can't do more than its class says" $
            rejects ["class Size a", "    size : a -> Int", "instance Size Int", "    size n = put n"]
                "instance Size Int: effect IO isn't allowed"
        ]

    , testGroup "well-formed effects"

        [ testCase "an unknown effect" $
            rejects ["f : Int ->{Net} Int", "f n = n"] "unknown effect Net"

        , testCase "a variable that's a type and an effect" $
            rejects ["f : a ->{a} Int", "f n = 1"] "a is both a type and an effect"

        , testCase "an effect variable in a data type" $
            rejects ["data Box = Box (Int ->{e} Int)"] "undeclared effect variable e in constructor Box"

        , testCase "a data type's effect parameter" $ do
            accepts (box <> ["f : (Box {IO} Int, Box {} Int) -> Int", "f a b = 1", "g : Box {} (Box e a) -> Int", "g b = 1"])
            rejects (box <> ["f : Box Int Int -> Int", "f b = 1"]) "Box needs an argument of kind effect, but Int has kind *"
            rejects (box <> ["f : Box {} {} -> Int", "f b = 1"]) "kind"
            rejects (box <> ["f : Box {Net} Int -> Int", "f b = 1"]) "unknown effect Net"
            rejects (box <> ["f : Box e e -> Int", "f b = 1"]) "f"
            rejects ["data Box e = Box e (Int ->{e} Int)"] "e is both a type and an effect"
            rejects ["f : List {IO} -> Int", "f b = 1"] "kind"

        , testCase "two effect variables on a parameter" $
            rejects ["f : (Int ->{e, g} Int) ->{e, g} Int", "f h = h 1"] "more than one effect variable"

        , testCase "two effect variables in a data type" $ do
            rejects ["data Two e g a = Two (Int ->{e, g} a)"] "more than one effect variable in {e, g} in constructor Two"
            rejects (box <> ["data Two e g a = Two (Box {e, g} a)"]) "more than one effect variable in {e, g} in constructor Two"
            rejects ["data Two e g a = Two ((Int ->{e, g} a) -> Int)"] "more than one effect variable in {e, g} in constructor Two"
            accepts ["data Two e g a = Two (Int ->{e} a) (Int ->{IO, g} a)"]

        , testCase "a type that uses itself at ever larger types" $
            rejects ["data T a = T a (T (T a)) | N"] "T a has T (T a0) inside it, and so itself at ever larger types: polymorphic recursion is not supported"
        ]

    , testCase "effects cross modules" $ do
        let modules = [("M", "shout : Int ->{IO} Int\nshout n = n\ntwice : (a ->{e} a, a) ->{e} a\ntwice f x = f (f x)\nunsigned f n = twice f n")]
        compiles modules "import M\nf : Int ->{IO} Int\nf n = twice shout n\ng : Int -> Int\ng n = unsigned (\\x. x) n\nmain = g 1" >>=
            either (assertFailure . C8.unpack) pure
        compiles modules "import M\ng : Int -> Int\ng n = unsigned shout n\nmain = g 1" >>=
            fails "effect IO"
    ]

    where
    compose  = ["compose : (b ->{e} c, a ->{e} b, a) ->{e} c", "compose f g x = f (g x)", "inc : Int -> Int", "inc n = n + 1"]
    compose2 = ["compose2 : (b ->{e} c, a ->{g} b, a) ->{e, g} c", "compose2 f g x = f (g x)", "inc : Int -> Int", "inc n = n + 1"]
    runAll   = ["runAll : List (() ->{e} a) ->{e} List a", "runAll xs = map (\\x. x ()) xs"]
    box      = ["data Box e a = Box (Int ->{e} a)", "open : (Box e a, Int) ->{e} a", "open b n = case b of", "    Box g -> g n"]
    fclass   = ["class F f", "    fmap : (a -> b, f a) -> f b"]
    functor  = box <> fclass
                   <> [ "instance F List", "    fmap g xs = map g xs"
                      , "instance F (Box e)", "    fmap g b = case b of", "        Box h -> Box (\\n. g (h n))" ]
    trav     = ["class F f => T f", "    trav : (a ->{e} b, f a) ->{e} f b", "instance T List", "    trav g xs = map g xs"]
    own      = ["later : (a ->{e} b, Box e a) -> Box e b", "later g b = case b of", "    Box h -> Box (\\n. g (h n))"]
    keep     = ["class K f", "    keep : f{IO} Int -> Int", "instance K Box", "    keep b = 1"]
    wrap     = ["data Wrap f e a = Wrap (f{e} a)"]
    stream   = ["data Next r = More r | Done r", "data Stream e r a = Stream (((r, a) ->{e} Next r, r) ->{e} Next r)"]
    classRun = ["class Run a", "    run : a ->{IO} Int", "instance Run Int", "    run n = put n"]

-- | There's no real IO yet: put's signature just says it does some.
prelude :: [ByteString]
prelude =
    [ "data List a = Nil | Cons a (List a)"
    , "put : Int ->{IO} Int"
    , "put n = n"
    , "map : (a ->{e} b, List a) ->{e} List b"
    , "map f xs = case xs of"
    , "    Nil -> Nil"
    , "    Cons y ys -> Cons (f y) (map f ys)"
    , "main = 1" ]

compiles :: [(ByteString, ByteString)] -> ByteString -> IO (Either ByteString ())
compiles modules src = fmap ((() <$) . (>>= compileProgram mempty)) (loadWith fetch src)
    where
    fetch name@(ModuleName parts) =
        case lookup (C8.intercalate "." parts) modules of
            Just m  -> pure (Right m)
            Nothing -> libraryDir >>= \lib -> fromDisk [lib] name

accepts :: [ByteString] -> Assertion
accepts src = compiles [] (C8.unlines (prelude <> src)) >>= either (assertFailure . C8.unpack) pure

-- | With its own main.
runs :: [ByteString] -> Assertion
runs src = compiles [] (C8.unlines (init prelude <> src)) >>= either (assertFailure . C8.unpack) pure

rejects :: [ByteString] -> String -> Assertion
rejects src msg = compiles [] (C8.unlines (prelude <> src)) >>= fails msg

fails :: String -> Either ByteString () -> Assertion
fails msg = \case
    Left err | msg `isInfixOf` C8.unpack err -> pure ()
             | otherwise                     -> assertFailure [i|wrong error: #{err}|]
    Right _ -> assertFailure "expected an error"

-- | The type inferred for "it".
infers :: [ByteString] -> String -> Assertion
infers src expected =
    either (pure . Left) checkMain (runModule (C8.unlines (prelude <> src))) >>= \case
        Left err -> assertFailure (C8.unpack err)
        Right md -> [ renderType (typeOf e) | Fun "it" e <- getFunDefns md ] @?= [expected]

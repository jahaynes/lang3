module Optimisation.Dataflow ( dataflow
                             ) where

import CodeGen.AbstractMachine.InstructionSet
import Core.Expression (Op (..))

import           Data.List       (mapAccumL)
import           Data.Map.Strict (Map)
import qualified Data.Map.Strict as M
import           Data.Maybe      (fromMaybe, isJust)
import           Data.Set        (Set)
import qualified Data.Set as S
import           Data.Vector     (Vector)
import qualified Data.Vector as V

-- Follows values through each function's registers and the heap, to remove
-- what needn't be done:
--
--   * a read of what was written, or read before, is the register that has it;
--   * a computation that's been done isn't done again;
--   * a branch that can only go one way is a jump;
--   * a call through a closure whose function is known is a direct call;
--   * a write that's overwritten before it can be read, an object that's never
--     used, and any result that isn't, are left out;
--   * an object that's only used on some paths is only made on those.
--
-- A function's blocks only jump forward, to blocks after them: its loops are
-- tail calls. So one pass over them in order has seen every way into a block
-- by the time it gets there, and each instruction runs once at most in a call.
--
-- What makes the heap easy to follow is that a function only writes to the
-- objects it allocates, and before it returns them, and to the cell of a
-- top-level value. So nothing a function calls changes an object it knows
-- about, other than such a cell.
--
-- What a program does stays the same, so arithmetic that could be an error is
-- kept, even if its result isn't used.
dataflow :: Unit Label -> Unit Label
dataflow u = withoutUnused u { unitFunctions = M.map (optimise (V.fromList (unitStatics u))) (unitFunctions u) }

optimise :: Vector (Static Label) -> Function Label -> Function Label
optimise statics f0
    | onlyForward f0 = go (10 :: Int) f0
    | otherwise      = f0
    where
    go 0 f = f
    go n f = let f' = pass f in if f' == f then f else go (n - 1) f'

    pass = sink . removeDead . joinBlocks . propagate statics

onlyForward :: Function Label -> Bool
onlyForward f = and [ maybe False (> ix) (M.lookup l positions) | (ix, b) <- zip [0 ..] (funBlocks f), l <- successors (blockExit b) ]
    where
    positions = M.fromList (zip (map blockLabel (funBlocks f)) [0 :: Int ..])

-- * What's known

data Value
    = Const !Int
    | FunAddr !Label
    | Str !Int
    | Stat !Int
    | Reg !R  -- ^ whatever this register has
        deriving (Eq, Ord, Show)

data Computed
    = Arith !Bool !Op !Value !Value  -- ^ whether it's signed
    | StrArith !Op !Value !Value
        deriving (Eq, Ord, Show)

-- | What holds at a point in a function, however it was reached.
data Facts =
    Facts { values   :: !(Map R Value)
          , memory   :: !(Map (Value, Int) Value)
            -- ^ what's at each offset from an object's address
          , results  :: !(Map Computed Value)
          , origins  :: !(Map R Computed)
          , objects  :: !(Set R)
            -- ^ the objects this call allocated
          , escaped  :: !(Set R)
            -- ^ those that another register, or an object, could refer to
          }

nothingKnown :: Facts
nothingKnown = Facts M.empty M.empty M.empty M.empty S.empty S.empty

-- | What holds whichever of two ways a block was reached.
either' :: Facts -> Facts -> Facts
either' a b =
    Facts { values   = same values
          , memory   = same memory
          , results  = same results
          , origins  = same origins
          , objects  = objects a `S.intersection` objects b
          , escaped  = escaped a <> escaped b
          }
    where
    same :: (Ord k, Eq v) => (Facts -> Map k v) -> Map k v
    same field = M.mapMaybe id (M.intersectionWith (\x y -> if x == y then Just x else Nothing) (field a) (field b))

valueOf :: Facts -> R -> Value
valueOf facts r = case M.lookup r (values facts) of
    Just (Reg r') | r' /= r -> valueOf facts r'
    Just v                  -> v
    Nothing                 -> Reg r

-- | The register to use for a value. A constant's own is used, as having it
-- again costs less than keeping it.
operand :: Facts -> R -> R
operand facts r = case valueOf facts r of
    Reg r' -> r'
    _      -> r

isBool :: Facts -> Value -> Bool
isBool facts = \case
    Const n -> n == 0 || n == 1
    Reg r   -> case M.lookup r (origins facts) of
        Just (Arith _ op a b) | op `elem` [And, Or] -> isBool facts a && isBool facts b
                              | otherwise           -> isComparison op
        Just StrArith{}                             -> True
        Nothing                                     -> False
    _       -> False

isComparison :: Op -> Bool
isComparison = (`elem` [Equals, NotEquals, Lt, LtEq, Gt, GtEq])

-- | A register that's assigned in more than one place, where branches meet,
-- could be known to have what it had before.
forget :: R -> Facts -> Facts
forget r facts =
    facts { values  = M.filterWithKey (\k v -> k /= r && v /= Reg r) (values facts)
          , memory  = M.filterWithKey (\(b, _) v -> b /= Reg r && v /= Reg r) (memory facts)
          , results = M.filterWithKey (\c v -> not (mentions c) && v /= Reg r) (results facts)
          , origins = M.filterWithKey (\k c -> k /= r && not (mentions c)) (origins facts)
          , objects = S.delete r (objects facts)
          }
    where
    mentions = \case
        Arith _ _ a b  -> Reg r `elem` [a, b]
        StrArith _ a b -> Reg r `elem` [a, b]

-- * Propagation

propagate :: Vector (Static Label) -> Function Label -> Function Label
propagate statics f = f { funBlocks = reverse (snd (foldl' visit (M.singleton (funLabel f) nothingKnown, []) (funBlocks f))) }
    where
    shared = severalDefinitions f

    visit (reached, done) (Block l body exit) = case M.lookup l reached of
        Nothing    -> (reached, done)
        Just facts ->
            let (facts', body') = mapAccumL (instruction statics shared) facts body
                (exit', ways)   = leave facts' exit
            in (foldl' (\m (l', known) -> M.insertWith either' l' known m) reached ways, Block l body' exit' : done)

severalDefinitions :: Function Label -> Set R
severalDefinitions f = M.keysSet (M.filter (> (1 :: Int)) (M.fromListWith (+) [ (d, 1) | b <- funBlocks f, x <- blockBody b, Just d <- [defined x] ]))

instruction :: Vector (Static Label) -> Set R -> Facts -> Instr Label -> (Facts, Instr Label)
instruction statics shared facts = \case
    Mov d n          -> is d (Const n)
    LoadStr d ix     -> is d (Str ix)
    LoadStatic d ix  -> is d (Stat ix)
    LoadFunAddr d l  -> is d (FunAddr l)
    MovR d s         -> let (known, x) = is d (value s) in (escape [s] known, x)

    Bin d s op a b
        | Just v <- simplified facts s op (value a) (value b) -> is d v
        | otherwise -> computes d (Arith (s == Signed) op (value a) (value b)) (Bin d s op (use a) (use b))

    StrBin d op a b  -> computes d (StrArith op (value a) (value b)) (StrBin d op (use a) (use b))

    Alloc d n        -> let known = new d in (known { objects = S.insert d (objects known) }, Alloc d n)

    Free s n         -> (facts, Free (use s) n)

    ReadHeap d s o   -> case at (value s) o of
        Just v  -> is d v
        Nothing -> let known = new d in (known { memory = M.insert (value s, o) (Reg d) (memory known) }, ReadHeap d (use s) o)

    WriteHeap d o s  ->
        let kept = M.filterWithKey (\(b, o') _ -> o' /= o || separate b (value d)) (memory facts)
        in (escape [s] facts { memory = M.insert (value d, o) (value s) kept }, WriteHeap (use d) o (use s))

    Call d f xs      ->
        let known = escape xs (new d)
        in (known { memory = M.filterWithKey (\(b, _) _ -> not (isCell b)) (memory known) }, Call d (target facts f) (map use xs))

    Host d h xs      -> (escape xs (maybe facts new d), Host d h (map use xs))
    where
    value = valueOf facts
    use   = operand facts

    new d | d `S.member` shared = forget d facts
          | otherwise           = facts

    is d v
        | v == Reg d = (facts, MovR d d)
        | otherwise  = let known = new d in (known { values = M.insert d v (values known) }, load d v)

    computes d c x = case M.lookup c (results facts) of
        Just v  -> is d v
        Nothing -> let known = new d
                   in (known { results = M.insert c (Reg d) (results known), origins = M.insert d c (origins known) }, x)

    at base o = case base of
        Stat ix | Just s <- statics V.!? ix -> case (s, o) of
            (StaticClosure l, 0) -> Just (FunAddr l)
            (StaticClosure _, _) -> Just (Const 0)
            (StaticData tag, _)  -> Just (Const tag)
            (StaticValue _, _)   -> remembered
        _ -> remembered
        where
        remembered = M.lookup (base, o) (memory facts)

    isCell = \case
        Stat _ -> True
        _      -> False

    -- Whether two addresses that aren't known to be the same can't be: a new
    -- object's isn't one that was there before, or another new one's.
    separate a b = a /= b && (unshared a || unshared b || (isNew a && isNew b) || (isNew a && isCell b) || (isCell a && isNew b))

    isNew = \case
        Reg r -> r `S.member` objects facts
        _     -> False

    unshared = \case
        Reg r -> r `S.member` objects facts && r `S.notMember` escaped facts
        _     -> False

escape :: [R] -> Facts -> Facts
escape rs facts = facts { escaped = S.fromList [ r | Reg r <- map (valueOf facts) rs ] <> escaped facts }

load :: R -> Value -> Instr Label
load d = \case
    Const n   -> Mov d n
    FunAddr l -> LoadFunAddr d l
    Str ix    -> LoadStr d ix
    Stat ix   -> LoadStatic d ix
    Reg r     -> MovR d r

target :: Facts -> Callee Label -> Callee Label
target facts = \case
    Direct l   -> Direct l
    Indirect r -> case valueOf facts r of
        FunAddr l | l /= LetRecTrap -> Direct l
        _                           -> Indirect (operand facts r)

-- | A block's exit, and what's known on each way out of it.
leave :: Facts -> Terminator Label -> (Terminator Label, [(Label, Facts)])
leave facts = \case
    Return r      -> (Return (use r), [])
    Halt r        -> (Halt (use r), [])
    Trap msg      -> (Trap msg, [])
    TailCall f xs -> (TailCall (target facts f) (map use xs), [])
    Jump l        -> (Jump l, [(l, facts)])
    Branch r t f  -> case valueOf facts r of
        Const n -> let l = if n /= 0 then t else f in (Jump l, [(l, facts)])
        v       -> (branch v (use r) t f, [(t, given True v facts), (f, given False v facts)])
    where
    use = operand facts

    -- x == 0 is true when a branch on x isn't taken.
    branch v r t f = case v of
        _ | t == f -> Jump t
        Reg c | Just (Arith _ Equals (Reg x) (Const 0)) <- M.lookup c (origins facts), x /= c -> branch (Reg x) x f t
        _ -> Branch r t f

-- | What follows from which way a branch on a value went.
given :: Bool -> Value -> Facts -> Facts
given taken v facts = case v of
    Reg c -> implied (M.lookup c (origins facts)) (if taken then (if isBool facts v then learn c 1 facts else facts) else learn c 0 facts)
    _     -> facts
    where
    implied origin known = case origin of
        Just (Arith _ op (Reg a) (Const n)) -> equal op a n known
        Just (Arith _ op (Const n) (Reg a)) -> equal op a n known
        _                                   -> known

    equal op a n
        | op == (if taken then Equals else NotEquals) = learn a n
        | op == (if taken then NotEquals else Equals), n == 0 || n == 1, isBool facts (Reg a) = learn a (1 - n)
        | otherwise = id

    learn r n known = known { values = M.insert r (Const n) (values known) }

-- | What arithmetic gives, if that's known without doing it. An error is left
-- to happen.
simplified :: Facts -> Signedness -> Op -> Value -> Value -> Maybe Value
simplified facts sign op a b = case (a, b) of
    (Const x, Const y) -> Const <$> constant sign op x y
    (_, Const 1) | op == Equals, isBool facts a -> Just a
    (Const 1, _) | op == Equals, isBool facts b -> Just b
    (Reg x, Reg y) | x == y -> case op of
        Equals    -> Just (Const 1)
        NotEquals -> Just (Const 0)
        And       -> Just a
        Or        -> Just a
        _         -> Nothing
    _ -> Nothing

constant :: Signedness -> Op -> Int -> Int -> Maybe Int
constant sign op x y = case op of
    Equals    -> bool (x == y)
    NotEquals -> bool (x /= y)
    Lt        -> bool (order == LT)
    LtEq      -> bool (order /= GT)
    Gt        -> bool (order == GT)
    GtEq      -> bool (order /= LT)
    Plus      -> exactly (+)
    Minus     -> exactly (-)
    Times     -> exactly (*)
    Div | y /= 0    -> exactly div
        | otherwise -> Nothing
    And | bools     -> Just (min x y)
        | otherwise -> Nothing
    Or  | bools     -> Just (max x y)
        | otherwise -> Nothing
    where
    bool c = Just (if c then 1 else 0)
    bools  = all (`elem` [0, 1]) [x, y]

    word :: Int -> Word
    word = fromIntegral

    order = case sign of
        Signed   -> compare x y
        Unsigned -> compare (word x) (word y)

    exactly :: (Integer -> Integer -> Integer) -> Maybe Int
    exactly f = case sign of
        Unsigned -> Just (fromInteger (f (toInteger (word x)) (toInteger (word y))))
        Signed   -> let r = f (toInteger x) (toInteger y)
                    in if r == toInteger (fromInteger r :: Int) then Just (fromInteger r) else Nothing

-- * Blocks

-- | Put a block that's only jumped to from one place there.
joinBlocks :: Function Label -> Function Label
joinBlocks f = f { funBlocks = go (funBlocks f) (M.fromList [ (blockLabel b, b) | b <- funBlocks f ]) }
    where
    entries = M.fromListWith (+) [ (l, 1 :: Int) | b <- funBlocks f, l <- successors (blockExit b) ]

    go [] _ = []
    go (Block l _ _ : rest) left = case M.lookup l left of
        Nothing -> go rest left
        Just b  -> let (b', left') = extend b (M.delete l left) in b' : go rest left'

    extend b left = case blockExit b of
        Jump l | M.lookup l entries == Just 1, Just next <- M.lookup l left ->
            extend (Block (blockLabel b) (blockBody b <> blockBody next) (blockExit next)) (M.delete l left)
        _ -> (b, left)

-- * Dead code

removeDead :: Function Label -> Function Label
removeDead f = f { funBlocks = map sweep blocks }
    where
    blocks = map (\b -> b { blockBody = withoutOverwritten (blockBody b) }) (funBlocks f)
    body   = concatMap blockBody blocks
    new    = allocated f

    -- What a register's value needs, if it's needed: for an object, what's
    -- written to it too.
    needs = M.fromListWith (<>) ([ (d, uses x) | x <- body, not (hasEffect x), Just d <- [defined x] ]
                              <> [ (d, [s]) | WriteHeap d _ s <- body, d `S.member` new ])

    live = mark S.empty (concatMap (terminatorUses . blockExit) blocks <> concat [ uses x | x <- body, hasEffect x ])

    mark seen = \case
        []                         -> seen
        r : rs | r `S.member` seen -> mark seen rs
               | otherwise         -> mark (S.insert r seen) (M.findWithDefault [] r needs <> rs)

    sweep b = b { blockBody = filter wanted (blockBody b) }

    wanted = \case
        MovR d s | d == s                       -> False
        WriteHeap d _ _ | d `S.member` new      -> d `S.member` live
        -- An object that's only made to be freed needn't be.
        Free s _ | s `S.member` new             -> s `S.member` live
        x                                       -> hasEffect x || maybe True (`S.member` live) (defined x)

    hasEffect = \case
        Call{}              -> True
        Host{}              -> True
        Free s _            -> s `S.notMember` new
        Bin _ sign op _ _   -> canFail sign op
        WriteHeap d _ _     -> d `S.notMember` new
        _                   -> False

    canFail sign op = op == Div || (sign == Signed && op `elem` [Plus, Minus, Times])

-- | The registers that only ever have an object the function allocates.
allocated :: Function Label -> Set R
allocated f = S.fromList [ d | b <- funBlocks f, Alloc d _ <- blockBody b ] S.\\ severalDefinitions f

-- | Without the writes that another in the same block replaces, with nothing
-- in between that could read them.
withoutOverwritten :: [Instr Label] -> [Instr Label]
withoutOverwritten = snd . foldr step (S.empty, [])
    where
    step x (replaced, rest) = case x of
        WriteHeap d o _ | (d, o) `S.member` replaced -> (replaced, rest)
                        | otherwise                  -> (S.insert (d, o) replaced, x : rest)
        ReadHeap d _ o -> (S.filter (\(d', o') -> o' /= o && d' /= d) replaced, x : rest)
        Call{}         -> (S.empty, x : rest)
        Host{}         -> (S.empty, x : rest)
        Free{}         -> (S.empty, x : rest)
        _              -> (maybe id (\d -> S.filter ((/= d) . fst)) (defined x) replaced, x : rest)

-- * Sinking

-- | Move making an object, or loading a constant, to the first block that
-- every use of it comes after. An object is only moved if there's a way to
-- return without getting there, when it won't be made at all: otherwise, its
-- fields would just be kept for longer than they need to be.
sink :: Function Label -> Function Label
sink f
    | M.null moved = f
    | otherwise    = f { funBlocks = map place (funBlocks f) }
    where
    blocks    = funBlocks f
    order     = M.fromList (zip (map blockLabel blocks) [0 :: Int ..])
    shared    = severalDefinitions f
    new       = allocated f
    next      = M.fromList [ (blockLabel b, successors (blockExit b)) | b <- blocks ]

    previous  = M.fromListWith (<>) [ (l, [blockLabel b]) | b <- blocks, l <- successors (blockExit b) ]
    dominators = foldl' (\m b -> M.insert (blockLabel b) (S.insert (blockLabel b) (common [ m M.! p | p <- M.findWithDefault [] (blockLabel b) previous ])) m) M.empty blocks

    common = \case
        []     -> S.empty
        s : ss -> foldl' S.intersection s ss

    -- Where each register is used, but for an object by writes to it in the
    -- block it's made in, which move with it.
    usedIn = M.fromListWith (<>) (concat [ [ (r, S.singleton (blockLabel b)) | r <- concatMap (outside (blockLabel b)) (blockBody b) <> terminatorUses (blockExit b) ] | b <- blocks ])
    outside l x = case x of
        WriteHeap d _ s | M.lookup d madeIn == Just l -> [ s | s /= d ]
        _                                             -> uses x
    madeIn = M.fromList [ (d, blockLabel b) | b <- blocks, Alloc d _ <- blockBody b, d `S.member` new ]

    -- Later, a different allocator could be in use: see 'Transform.Arenas'.
    switches = or [ True | b <- blocks, Call _ (Direct (Fun "Core.Allocator.arenaEnter")) _ <- blockBody b ]

    moved = M.fromList [ (d, to) | b <- blocks, x <- blockBody b, Just d <- [defined x], d `S.notMember` shared, movable b x
                                 , Just to <- [destination (blockLabel b) d], isConstant x || avoidable to (blockLabel b) ]

    isConstant = \case
        Mov{}         -> True
        LoadStr{}     -> True
        LoadStatic{}  -> True
        LoadFunAddr{} -> True
        _             -> False

    movable b x = case x of
        Alloc d _ -> not switches && d `S.member` new && and [ s `S.notMember` shared | WriteHeap d' _ s <- blockBody b, d' == d ]
        _         -> isConstant x

    destination from d = do
        used <- M.lookup d usedIn
        let candidates = common [ dominators M.! l | l <- S.toList used ]
        to <- if S.null candidates then Nothing else Just (snd (maximum [ (order M.! l, l) | l <- S.toList candidates ]))
        if to == from || from `S.notMember` candidates then Nothing else Just to

    -- Each block is looked at once, however many ways there are to it.
    avoidable to from = go (S.singleton to) [from]
        where
        go seen = \case
            []                         -> False
            l : ls | l `S.member` seen -> go seen ls
                   | otherwise         -> case next M.! l of
                        []  -> True
                        ls' -> go (S.insert l seen) (ls' <> ls)

    goes l x = case x of
        WriteHeap d _ _ | M.lookup d madeIn == Just l -> M.lookup d moved
        _                                             -> defined x >>= (`M.lookup` moved)

    arriving = M.fromListWith (flip (<>)) [ (to, [x]) | b <- blocks, x <- blockBody b, Just to <- [goes (blockLabel b) x] ]

    place b = b { blockBody = M.findWithDefault [] (blockLabel b) arriving <> filter (not . isJust . goes (blockLabel b)) (blockBody b) }

-- * Units

-- | Without the statics and strings that nothing uses any more.
withoutUnused :: Unit Label -> Unit Label
withoutUnused u =
    u { unitFunctions = M.map (\f -> f { funBlocks = [ b { blockBody = map renumber (blockBody b) } | b <- funBlocks f ] }) (unitFunctions u)
      , unitStatics   = [ s | (ix, s) <- zip [0 ..] (unitStatics u), ix `S.member` usedStatics ]
      , unitStrings   = [ s | (ix, s) <- zip [0 ..] (unitStrings u), ix `S.member` usedStrings ]
      }
    where
    body        = [ x | f <- M.elems (unitFunctions u), b <- funBlocks f, x <- blockBody b ]
    usedStatics = S.fromList [ ix | LoadStatic _ ix <- body ]
    usedStrings = S.fromList [ ix | LoadStr _ ix <- body ]
    newIndex s  = let m = M.fromList (zip (S.toList s) [0 ..]) in \ix -> fromMaybe ix (M.lookup ix m)
    newStatic   = newIndex usedStatics
    newString   = newIndex usedStrings

    renumber = \case
        LoadStatic d ix -> LoadStatic d (newStatic ix)
        LoadStr d ix    -> LoadStr d (newString ix)
        x               -> x

-- * Instructions

defined :: Instr l -> Maybe R
defined = \case
    Mov d _         -> Just d
    MovR d _        -> Just d
    Bin d _ _ _ _   -> Just d
    StrBin d _ _ _  -> Just d
    LoadStr d _     -> Just d
    LoadStatic d _  -> Just d
    LoadFunAddr d _ -> Just d
    Call d _ _      -> Just d
    Alloc d _       -> Just d
    WriteHeap{}     -> Nothing
    Free{}          -> Nothing
    ReadHeap d _ _  -> Just d
    Host d _ _      -> d

uses :: Instr l -> [R]
uses = \case
    MovR _ s        -> [s]
    Bin _ _ _ a b   -> [a, b]
    StrBin _ _ a b  -> [a, b]
    Call _ f xs     -> calleeUses f <> xs
    WriteHeap d _ s -> [d, s]
    ReadHeap _ s _  -> [s]
    Free s _        -> [s]
    Host _ _ xs     -> xs
    _               -> []

terminatorUses :: Terminator l -> [R]
terminatorUses = \case
    Return r      -> [r]
    Branch r _ _  -> [r]
    TailCall f xs -> calleeUses f <> xs
    Halt r        -> [r]
    _             -> []

calleeUses :: Callee l -> [R]
calleeUses = \case
    Direct _   -> []
    Indirect r -> [r]

successors :: Terminator l -> [l]
successors = \case
    Jump l       -> [l]
    Branch _ t f -> [t, f]
    _            -> []

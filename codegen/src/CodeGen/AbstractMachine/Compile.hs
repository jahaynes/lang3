module CodeGen.AbstractMachine.Compile ( compileUnits
                                       , mergeUnits
                                       ) where

import CodeGen.AbstractMachine.InstructionSet (Block (..), Callee (..), Function (..), Instr (..), Label (..), Program (..), R (..), Signedness (..), Static (..), Terminator (..), Unit (..))
import CodeGen.Arena                          (linearSizes)
import CodeGen.PortableHostInterface          (HostFunction (..), HostType (..))
import Core.Expression                        (Op (And, Equals, Minus, NotEquals, Or), Pattern (..), Term (..))
import Core.Module                            (ModuleName, boolConstructor, startPoint, unitConstructor)
import Transform.Anf                          (Atom (..), CExpr (..), NExpr (..), NFun (..))
import Transform.Names                        (initialiser)
import TypeSystem.Types                       (DCon (..), DataDefn (..), MType (..), Type (..), renderName, typeBool)

import           Control.Monad              (foldM, forM_, unless, when)
import           Control.Monad.Trans.Class  (lift)
import           Control.Monad.Trans.Reader (ReaderT, asks, runReaderT)
import           Control.Monad.Trans.State  (StateT, execStateT, get, gets, modify', put)
import           Data.Bifunctor             (first)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.Foldable              (toList)
import           Data.List                  (partition, sortOn)
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict as M
import           Data.Set                   (Set)
import qualified Data.Set as S
import           Data.String.Interpolate    (i)
import qualified Data.Vector as V

type Name = ByteString

type Ty = MType Name

data Global =
    Global !(Set Name) !Int

data Rep
    = Immediate
    | Boxed
    | Shared

data Con =
    Con { conTag   :: !Int
        , conArity :: !Int
        , conCount :: !Int
        , conRep   :: !Rep
        }

data Env =
    Env { envCons    :: !(Map Name Con)
        , envGlobals :: !(Map Name Global)
        }

data CState =
    CState { nextReg   :: !Int
           , bindings  :: !(Map Name R)
           , instrs    :: ![Instr Label]
           , current   :: !Label
           , owner     :: !Name
           , nextLabel :: !Int
           , blocks    :: ![Block Label]
           , functions :: !(Map Label (Function Label))
           , strings   :: !(Map ByteString Int)
           , statics   :: !(Map (Static Label) Int)
           }

type Compile a =
    ReaderT Env (StateT CState (Either ByteString)) a

data Shell
    = ClosureShell !R ![Binding] !(Map Name Name) !Name
    | DataShell !R ![Binding] ![Atom Ty Name]
    | CopyShell !R !(NExpr Ty Name)

data Binding
    = Plain !Name !(NExpr Ty Name)
    | Recursive ![(Ty, Name, NExpr Ty Name)]

-- | The runtime's own functions, the program's entry and the trap, and a
-- unit for each module.
compileUnits :: [DataDefn Name] -> [(ModuleName, [HostFunction], [NFun Ty Name])] -> Either ByteString (Map Label (Function Label), [Unit Label])
compileUnits dds ms = do
    unless (M.member startPoint globals) $
        Left [i|#{renderName (startPoint :: Name)} is not defined|]
    checkBool dds
    cons <- constructors dds
    let env = Env cons globals
    runtime <- run env compileEntry
    units   <- traverse (\(m, hosts, fs) -> unit m <$> run env (mapM_ compileHost hosts >> mapM_ compileFun fs)) ms
    pure (functions runtime, units)
    where
    globals = M.fromList [ (n, Global fvs (length ps)) | (_, _, fs) <- ms, NFun n _ fvs ps _ <- fs ]
           <> M.fromList [ (hostName f, Global S.empty (length (hostParams f))) | (_, hosts, _) <- ms, f <- hosts ]

    run env c = execStateT (runReaderT c env) (CState 0 M.empty [] Entry startPoint 0 [] M.empty M.empty M.empty)

    unit m st = Unit { unitModule    = m
                     , unitFunctions = functions st
                     , unitStatics   = numbered (statics st)
                     , unitStrings   = numbered (strings st)
                     }

    numbered = map fst . sortOn snd . M.toList

-- | One numbering of the units' statics and strings. A function more than one
-- unit has, a copy of a specialisation, is compiled the same in each.
mergeUnits :: Map Label (Function Label) -> [Unit Label] -> Either ByteString (Program Label)
mergeUnits runtime units = do
    fs <- foldM add runtime (concatMap (\u -> map (renumber u) (M.elems (unitFunctions u))) units)
    pure Program { programFunctions = fs
                 , programEntry     = Entry
                 , programStatics   = inOrder staticIx
                 , programStrings   = inOrder stringIx
                 }
    where
    staticIx = firstSeen (concatMap unitStatics units)
    stringIx = firstSeen (concatMap unitStrings units)

    firstSeen :: Ord a => [a] -> Map a Int
    firstSeen = foldl' (\m x -> M.insertWith (\_ old -> old) x (M.size m) m) M.empty

    inOrder = map fst . sortOn snd . M.toList

    renumber u f = f { funBlocks = [ b { blockBody = map instr (blockBody b) } | b <- funBlocks f ] }
        where
        ss = V.fromList (map (staticIx M.!) (unitStatics u))
        ts = V.fromList (map (stringIx M.!) (unitStrings u))

        instr = \case
            LoadStatic r ix -> LoadStatic r (ss V.! ix)
            LoadStr r ix    -> LoadStr r (ts V.! ix)
            x               -> x

    add :: Map Label (Function Label) -> Function Label -> Either ByteString (Map Label (Function Label))
    add fs f = case M.lookup (funLabel f) fs of
        Nothing -> Right (M.insert (funLabel f) f fs)
        Just f'
            | f == f'   -> Right fs
            | otherwise -> Left [i|Internal error: units compile #{show (funLabel f)} differently|]

-- | The machines' comparisons give 0 or 1, as do hosts' functions once
-- they're normalised: the tags of the prelude's Bool.
checkBool :: [DataDefn Name] -> Either ByteString ()
checkBool dds =
    unless (and [ dcs == expected | DataDefn t _ dcs <- dds, TyCon t == typeBool ]) $
        Left "the prelude has to define Bool = False | True, in that order"
    where
    expected = [ DCon (boolConstructor b) [] | b <- [False, True] ]

constructors :: [DataDefn Name] -> Either ByteString (Map Name Con)
constructors dds = foldM add M.empty [ (c, con) | DataDefn _ _ dcs <- dds, (c, con) <- defn dcs ]
    where
    defn dcs
        | all (\(DCon _ fs) -> null fs) dcs = [ (c, Con tag 0 (length dcs) Immediate) | (DCon c _, tag) <- zip dcs [0 ..] ]
        | otherwise                         = [ (c, Con tag (length fs) (length dcs) (if null fs then Shared else Boxed)) | (DCon c fs, tag) <- zip dcs [0 ..] ]

    add :: Map Name Con -> (Name, Con) -> Either ByteString (Map Name Con)
    add cons (c, con)
        | M.member c cons = Left [i|constructor #{renderName c} is declared more than once|]
        | otherwise       = Right (M.insert c con cons)

compileEntry :: Compile ()
compileEntry = do
    function Entry startPoint $ do
        env <- freshReg
        emit (Mov env 0)
        finish (TailCall (Direct (Fun startPoint)) [env])
        pure []
    function LetRecTrap startPoint $ do
        finish (Trap "a recursive binding was used before it was defined")
        pure []

-- | A host function as one of the program's own, so it can be called, or
-- passed around, like any other. A Bool it gives is True if it isn't 0, as
-- in C, so that its tag is 0 or 1.
compileHost :: HostFunction -> Compile ()
compileHost f =
    function (Fun (hostName f)) (hostName f) $ do
        er <- freshReg
        xs <- traverse (const freshReg) (hostParams f)
        case hostResult f of
            HostUnit -> do
                emit (Host Nothing f xs)
                atom (ACon (MTyCon "()") unitConstructor) >>= finish . Return
            HostBool -> do
                d    <- freshReg
                zero <- freshReg
                b    <- freshReg
                emit (Host (Just d) f xs)
                emit (Mov zero 0)
                emit (Bin b Unsigned NotEquals d zero)
                finish (Return b)
            _ -> do
                d <- freshReg
                emit (Host (Just d) f xs)
                finish (Return d)
        pure (er : xs)

-- | A top-level value is evaluated the first time it's used, and kept.
compileFun :: NFun Ty Name -> Compile ()
compileFun (NFun n _ fvs ps body)
    | null ps, S.null fvs, n /= startPoint = do
        compileBody (initialiser n) fvs ps body
        cached n
    | otherwise =
        compileBody n fvs ps body

compileBody :: Name -> Set Name -> [Name] -> NExpr Ty Name -> Compile ()
compileBody n fvs ps body =
    function (Fun n) n $ do
        er <- freshReg
        rs <- traverse bindFresh ps
        forM_ (zip [0 ..] (S.toList fvs)) $ \(ix, v) -> do
            r <- bindFresh v
            emit (ReadHeap r er ix)
        tailN body
        pure (er : rs)

-- | Its static's first word is 0 before it's evaluated, 1 while it is, and
-- 2 once its second word is its value.
cached :: Name -> Compile ()
cached n =
    function (Fun n) n $ do
        er    <- freshReg
        cell  <- loadStatic (StaticValue (Fun n))
        state <- freshReg
        emit (ReadHeap state cell 0)
        two   <- freshReg
        emit (Mov two 2)
        done  <- freshReg
        emit (Bin done Signed Equals state two)
        kept       <- freshLabel
        notYet     <- freshLabel
        evaluating <- freshLabel
        evaluate   <- freshLabel
        finish (Branch done kept notYet)

        enter kept
        v <- freshReg
        emit (ReadHeap v cell 1)
        finish (Return v)

        enter notYet
        finish (Branch state evaluating evaluate)

        enter evaluating
        finish (Trap [i|the value of #{renderName n} depends on itself|])

        enter evaluate
        one <- freshReg
        emit (Mov one 1)
        emit (WriteHeap cell 0 one)
        env <- freshReg
        emit (Mov env 0)
        v' <- permanently env (call (Direct (Fun (initialiser n))) [env])
        emit (WriteHeap cell 1 v')
        emit (WriteHeap cell 0 two)
        finish (Return v')
        pure [er]

-- | A top-level value is kept, so it can't go in an arena, though it may be
-- first used while there's one in use. Arena 0 is never freed.
permanently :: R -> Compile R -> Compile R
permanently zero evaluate = do
    arenas <- asks (M.member (arena "arenaEnter") . envGlobals)
    if not arenas then evaluate else do
        old <- call (Direct (Fun (arena "arenaEnter"))) [zero, zero]
        v   <- evaluate
        _   <- call (Direct (Fun (arena "arenaLeave"))) [zero, old]
        pure v
    where
    arena f = "Core.Allocator." <> f

tailN :: NExpr Ty Name -> Compile ()
tailN = \case
    AExpr a      -> atom a >>= finish . Return
    CExpr c      -> tailC c
    NLet _ n e b -> bindLet n e >> tailN b
    NLetRec bs b -> bindLetRec bs >> tailN b
    NTerminate a -> atom a >>= finish . Halt

valueN :: NExpr Ty Name -> Compile R
valueN = \case
    AExpr a      -> atom a
    CExpr c      -> valueC c
    NLet _ n e b -> bindLet n e >> valueN b
    NLetRec bs b -> bindLetRec bs >> valueN b
    NTerminate _ -> failWith "terminate outside tail position"

tailC :: CExpr Ty Name -> Compile ()
tailC = \case
    CApp _ f xs -> do
        (fn, args) <- callee f xs
        finish (TailCall fn args)
    CCase _ s alts -> do
        r <- atom s
        branchless r alts >>= \case
            Just v  -> finish (Return v)
            Nothing -> alternatives r S.empty alts tailN
    c -> valueC c >>= finish . Return

valueC :: CExpr Ty Name -> Compile R
valueC = \case

    CApp _ f xs -> callee f xs >>= uncurry call

    CMkClo _ captured f -> do
        checkCaptures captured f
        if M.null captured
            then staticClosure f
            else do
                er <- buildEnv captured
                cr <- freshReg
                emit (Alloc cr 2)
                fillClosure cr f er
                pure cr

    CDataCon t c xs -> do
        xs' <- traverse atom (toList xs)
        con <- constructor c (length xs')
        r   <- freshReg
        if linearType t
            then do
                unless (1 + length xs' < linearSizes) $
                    failWith [i|#{renderName c} has too many fields to be linear: the most is #{linearSizes - 2}|]
                emit (AllocLinear r (1 + length xs'))
            else emit (Alloc r (1 + length xs'))
        writeTag r con
        writeFields r xs'
        pure r

    CCase _ s alts -> do
        sr <- atom s
        branchless sr alts >>= \case
            Just v  -> pure v
            Nothing -> do
                dst   <- freshReg
                join  <- freshLabel
                saved <- getsS bindings
                alternatives sr S.empty alts $ \body -> do
                    v <- valueN body
                    emit (MovR dst v)
                    finish (Jump join)
                enter join
                restore saved
                pure dst

    CBinOp _ op a b -> do
        ra  <- atom a
        rb  <- atom b
        dst <- freshReg
        let instr = if isString a || isString b then StrBin else (`Bin` signedness a b)
        emit (instr dst op ra rb)
        pure dst

callee :: Atom Ty Name -> [Atom Ty Name] -> Compile (Callee Label, [R])
callee f xs =
    globalHead f >>= \case

        Just (g, Global fvs arity) -> do
            unless (S.null fvs) $
                failWith [i|closure code #{renderName g} called without mkclo|]
            unless (arity == length xs) $
                failWith [i|#{renderName g} takes #{arity} arguments, given #{length xs}|]
            xs' <- traverse atom xs
            env <- freshReg
            emit (Mov env 0)
            pure (Direct (Fun g), env : xs')

        Nothing -> do
            fr  <- atom f
            xs' <- traverse atom xs
            fp  <- freshReg
            env <- freshReg
            emit (ReadHeap fp fr 0)
            emit (ReadHeap env fr 1)
            pure (Indirect fp, env : xs')

globalHead :: Atom Ty Name -> Compile (Maybe (Name, Global))
globalHead = \case
    ATerm (Var _ g) -> do
        isLocal <- getsS (M.member g . bindings)
        if isLocal
            then pure Nothing
            else fmap ((,) g) <$> asks (M.lookup g . envGlobals)
    _ -> pure Nothing

call :: Callee Label -> [R] -> Compile R
call fn args = do
    r <- freshReg
    emit (Call r fn args)
    pure r

atom :: Atom Ty Name -> Compile R
atom = \case

    ATerm (LitInt n) -> do
        r <- freshReg
        emit (Mov r n)
        pure r

    ATerm (LitWord n) -> do
        r <- freshReg
        emit (Mov r (fromIntegral n))
        pure r

    ATerm (LitString s) -> do
        ix <- intern s
        r  <- freshReg
        emit (LoadStr r ix)
        pure r

    ACon _ c -> constructor c 0 >>= nullary

    ATerm (Var _ v) ->
        getsS (M.lookup v . bindings) >>= \case
            Just r  -> pure r
            Nothing -> globalValue v

    where
    nullary con =
        case conRep con of
            Shared -> loadStatic (StaticData (conTag con))
            _ -> do
                r <- freshReg
                emit (Mov r (conTag con))
                pure r

globalValue :: Name -> Compile R
globalValue v =
    asks (M.lookup v . envGlobals) >>= \case
        Nothing -> failWith [i|unbound variable #{renderName v}|]
        Just (Global fvs arity)
            | not (S.null fvs) -> failWith [i|closure code #{renderName v} referenced without mkclo|]
            | arity == 0 -> do
                env <- freshReg
                emit (Mov env 0)
                call (Direct (Fun v)) [env]
            | otherwise -> staticClosure v

staticClosure :: Name -> Compile R
staticClosure f =
    asks (M.lookup f . envGlobals) >>= \case
        Just (Global fvs arity) | S.null fvs, arity > 0 -> loadStatic (StaticClosure (Fun f))
        _ -> failWith [i|#{renderName f} has no static closure|]

loadStatic :: Static Label -> Compile R
loadStatic s = do
    ix <- number s statics (\t st -> st { statics = t })
    r  <- freshReg
    emit (LoadStatic r ix)
    pure r

checkCaptures :: Map Name Name -> Name -> Compile ()
checkCaptures captured f =
    asks (M.lookup f . envGlobals) >>= \case
        Nothing -> failWith [i|mkclo of unknown function #{renderName f}|]
        Just (Global fvs _) ->
            unless (fvs == M.keysSet captured) $
                failWith [i|mkclo of #{renderName f} captures the wrong variables|]

buildEnv :: Map Name Name -> Compile R
buildEnv captured = do
    er <- freshReg
    emit (Alloc er (M.size captured))
    forM_ (zip [0 ..] (M.elems captured)) $ \(ix, v) -> do
        rv <- localVar v
        emit (WriteHeap er ix rv)
    pure er

fillClosure :: R -> Name -> R -> Compile ()
fillClosure cr f er = do
    fp <- freshReg
    emit (LoadFunAddr fp (Fun f))
    emit (WriteHeap cr 0 fp)
    emit (WriteHeap cr 1 er)

-- | What's linear isn't in an arena, and opening it frees it.
linearType :: Ty -> Bool
linearType = \case
    MTyCon c   -> "linear " `C8.isPrefixOf` c
    MTyApp t _ -> linearType t
    _          -> False

writeTag :: R -> Con -> Compile ()
writeTag r con = do
    t <- freshReg
    emit (Mov t (conTag con))
    emit (WriteHeap r 0 t)

writeFields :: R -> [R] -> Compile ()
writeFields r xs = forM_ (zip [1 ..] xs) $ \(off, x) -> emit (WriteHeap r off x)

bindLet :: Name -> NExpr Ty Name -> Compile ()
bindLet n e = valueN e >>= bind n

bindLetRec :: [(Ty, Name, NExpr Ty Name)] -> Compile ()
bindLetRec bs = do
    mapM_ (\(_, n, e) -> bindLet n e) plain
    shells <- traverse (shell names) recursive
    let (copies, direct) = partition isCopy shells
    mapM_ fill (direct <> copies)
    where
    names = S.fromList [ n | (_, n, _) <- bs ]

    (plain, recursive) = partition (\(_, _, e) -> not (mentions names e)) bs

    isCopy = \case
        CopyShell{} -> True
        _           -> False

shell :: Set Name -> (Ty, Name, NExpr Ty Name) -> Compile Shell
shell names (t, n, e) = do
    r <- bindFresh n
    case lets e of
        (prefix, CExpr (CMkClo _ captured f)) -> do
            closureShell r
            pure (ClosureShell r prefix captured f)
        (prefix, CExpr (CDataCon _ c xs)) -> do
            -- TypeSystem.RecursiveValues has checked this, so it's an
            -- optimisation that would have broken it.
            unless (storesPrefix names prefix) $
                failWith [i|Internal error: #{renderName n} is used before its fields are written|]
            con <- constructor c (length xs)
            emit (Alloc r (1 + length xs))
            writeTag r con
            pure (DataShell r prefix (toList xs))
        _ | MTyArr{} <- t -> do
              closureShell r
              pure (CopyShell r e)
          | otherwise ->
              failWith [i|#{renderName n} is defined in terms of itself, but is neither a function nor a constructor|]
    where
    closureShell r = do
        emit (Alloc r 2)
        fp <- freshReg
        emit (LoadFunAddr fp LetRecTrap)
        emit (WriteHeap r 0 fp)
        z <- freshReg
        emit (Mov z 0)
        emit (WriteHeap r 1 z)

fill :: Shell -> Compile ()
fill = \case
    ClosureShell r prefix captured f -> do
        mapM_ bindPrefix prefix
        checkCaptures captured f
        er <- buildEnv captured
        fillClosure r f er
    DataShell r prefix xs -> do
        mapM_ bindPrefix prefix
        traverse atom xs >>= writeFields r
    CopyShell r e -> do
        v <- valueN e
        forM_ [0, 1] $ \off -> do
            x <- freshReg
            emit (ReadHeap x v off)
            emit (WriteHeap r off x)

bindPrefix :: Binding -> Compile ()
bindPrefix = \case
    Plain n e    -> bindLet n e
    Recursive bs -> bindLetRec bs

lets :: NExpr Ty Name -> ([Binding], NExpr Ty Name)
lets = \case
    NLet _ n e b -> first (Plain n e :) (lets b)
    NLetRec bs b -> first (Recursive bs :) (lets b)
    e            -> ([], e)

-- | Whether evaluating these, in order, does no more with the names than
-- store them, as what they're bound to has no fields yet. A variable bound to
-- something that has one of the names is as good as one.
storesPrefix :: Set Name -> [Binding] -> Bool
storesPrefix names = \case
    []       -> True
    b : rest -> all (stores names . snd) (bound b) && storesPrefix (having b) rest
    where
    bound = \case
        Plain n e    -> [(n, e)]
        Recursive bs -> [ (n, e) | (_, n, e) <- bs ]

    having b | any (mentions names . snd) (bound b) = names <> S.fromList (map fst (bound b))
             | otherwise                            = names

stores :: Set Name -> NExpr Ty Name -> Bool
stores names e
    | not (mentions names e) = True
    | otherwise = case e of
        AExpr _                -> True
        CExpr CMkClo{}         -> True
        CExpr CDataCon{}       -> True
        CExpr (CCase _ s alts) -> not (mentions names (AExpr s)) && all (stores names . snd) alts
        CExpr _                -> False
        NLet _ n a b           -> storesPrefix names [Plain n a, result b]
        NLetRec bs b           -> storesPrefix names [Recursive bs, result b]
        NTerminate _           -> False
    where
    result = Plain "_"

mentions :: Set Name -> NExpr Ty Name -> Bool
mentions ns = goN
    where
    goN = \case
        AExpr a      -> goA a
        CExpr c      -> goC c
        NLet _ _ e b -> goN e || goN b
        NLetRec bs b -> any (\(_, _, e) -> goN e) bs || goN b
        NTerminate a -> goA a

    goC = \case
        CApp _ f xs     -> any goA (f : xs)
        CMkClo _ env _  -> any (`S.member` ns) (M.elems env)
        CDataCon _ _ xs -> any goA xs
        CCase _ s alts  -> goA s || any (goN . snd) alts
        CBinOp _ _ a b  -> goA a || goA b

    goA = \case
        ATerm (Var _ v) -> S.member v ns
        _               -> False

-- | A case on a type of two constants that gives one of two constants, or a
-- variable, is arithmetic on their tags: not, and, or. The variable already
-- has its value, so nothing is evaluated that wouldn't have been.
branchless :: R -> [(Pattern Name, NExpr Ty Name)] -> Compile (Maybe R)
branchless r alts = do
    covered <- sequence <$> traverse (covers . fst) alts
    let arm tag = lookup tag [ (t, e) | (ts, (_, e)) <- zip (concat covered) alts, t <- ts ]
    arms <- traverse (maybe (pure Nothing) choice . arm) [0, 1]
    case sequence arms of
        Just [Left 0,  Left 1]  -> pure (Just r)
        Just [Left 1,  Left 0]  -> do
            one <- freshReg
            emit (Mov one 1)
            Just <$> bin Minus one r
        Just [Left 0,  Right x] -> Just <$> bin And r x
        Just [Right x, Left 1]  -> Just <$> bin Or r x
        _                       -> pure Nothing

    where
    covers = \case
        PWild         -> pure (Just [0, 1])
        PDataCon c [] -> fmap pure <$> oneOfTwo c
        _             -> pure Nothing

    choice = \case
        AExpr (ACon _ c)        -> fmap Left <$> oneOfTwo c
        AExpr (ATerm (Var _ v)) -> fmap Right <$> getsS (M.lookup v . bindings)
        _                       -> pure Nothing

    oneOfTwo c = asks $ \env -> case M.lookup c (envCons env) of
        Just (Con tag _ 2 Immediate) -> Just tag
        _                            -> Nothing

    bin op a b = do
        d <- freshReg
        emit (Bin d Unsigned op a b)
        pure d

-- | Given the tags earlier alternatives have ruled out.
-- TODO alternatives are tested one at a time; compile to a decision tree with a Switch (jump table) on tags
alternatives :: R -> Set Int -> [(Pattern Name, NExpr Ty Name)] -> (NExpr Ty Name -> Compile ()) -> Compile ()
alternatives _ _ [] _ =
    finish (Trap "no case alternative matches")
alternatives r ruledOut ((p, body) : rest) arm = do
    saved   <- getsS bindings
    failLbl <- freshLabel
    cons    <- asks envCons
    match r ruledOut p failLbl (arm body)
    unless (irrefutable cons ruledOut p) $ do
        enter failLbl
        restore saved
        alternatives r (ruledOut <> rulesOut cons p) rest arm

irrefutable :: Map Name Con -> Set Int -> Pattern Name -> Bool
irrefutable cons ruledOut = \case
    PWild         -> True
    PVar{}        -> True
    PDataCon c ps -> maybe False (onlyOneLeft ruledOut) (M.lookup c cons) && all (irrefutable cons S.empty) ps
    POpen c ps    -> irrefutable cons ruledOut (PDataCon c ps)
    PView c ps    -> irrefutable cons ruledOut (PDataCon c ps)
    _             -> False

rulesOut :: Map Name Con -> Pattern Name -> Set Int
rulesOut cons = \case
    PDataCon c ps | all (irrefutable cons S.empty) ps -> foldMap (S.singleton . conTag) (M.lookup c cons)
    POpen c ps                                        -> rulesOut cons (PDataCon c ps)
    PView c ps                                        -> rulesOut cons (PDataCon c ps)
    _                                                 -> S.empty

-- | Whether a constructor is the only one of its type that isn't ruled out.
onlyOneLeft :: Set Int -> Con -> Bool
onlyOneLeft ruledOut con = S.fromList [0 .. conCount con - 1] S.\\ ruledOut == S.singleton (conTag con)

match :: R -> Set Int -> Pattern Name -> Label -> Compile () -> Compile ()
match r0 ruledOut0 pat0 failLbl body0 = go r0 ruledOut0 pat0 [] (\opened -> mapM_ (emit . uncurry Free) opened >> body0)
    where
    -- What's opened is only freed once all of it has matched, as the next
    -- alternative would need it otherwise.
    go r ruledOut pat opened next = case pat of

        PWild -> next opened

        PVar v -> bind v r >> next opened

        POpen c ps -> go r ruledOut (PDataCon c ps) (opened <> [ (r, 1 + length ps) | not (null ps) ]) next

        PView c ps -> go r ruledOut (PDataCon c ps) opened next

        PLitInt n -> do
            l <- freshReg
            emit (Mov l n)
            testEq r l (next opened)

        PLitWord n -> do
            l <- freshReg
            emit (Mov l (fromIntegral n))
            testEq r l (next opened)

        PDataCon c ps -> do
            con <- constructor c (length ps)
            if onlyOneLeft ruledOut con
                then fields ps 1 opened
                else do
                    l <- freshReg
                    emit (Mov l (conTag con))
                    case conRep con of
                        Immediate -> testEq r l (next opened)
                        _ -> do
                            t <- freshReg
                            emit (ReadHeap t r 0)
                            testEq t l (fields ps 1 opened)

        where
        fields [] _ freed = next freed
        fields (PWild : ps) off freed = fields ps (off + 1) freed
        fields (p : ps) off freed = do
            f <- freshReg
            emit (ReadHeap f r off)
            go f S.empty p freed (fields ps (off + 1))

    testEq a b k = do
        c  <- freshReg
        emit (Bin c Signed Equals a b)
        ok <- freshLabel
        finish (Branch c ok failLbl)
        enter ok
        k

constructor :: Name -> Int -> Compile Con
constructor c arity =
    asks (M.lookup c . envCons) >>= \case
        Nothing -> failWith [i|unknown constructor #{renderName c}|]
        Just con
            | conArity con /= arity ->
                failWith [i|constructor #{renderName c} has #{conArity con} fields, given #{arity}|]
            | otherwise -> pure con

signedness :: Atom Ty Name -> Atom Ty Name -> Signedness
signedness a b = if any isWord [a, b] then Unsigned else Signed
    where
    isWord = \case
        ATerm (LitWord _) -> True
        ATerm (Var t _)   -> t == MTyCon "Word"
        _                 -> False

isString :: Atom Ty Name -> Bool
isString = \case
    ATerm (LitString _) -> True
    ATerm (Var t _)     -> t == MTyCon "Bytes"
    _                   -> False

intern :: ByteString -> Compile Int
intern s = number s strings (\t st -> st { strings = t })

number :: Ord k => k -> (CState -> Map k Int) -> (Map k Int -> CState -> CState) -> Compile Int
number k table set = do
    t <- getsS table
    case M.lookup k t of
        Just ix -> pure ix
        Nothing -> do
            let ix = M.size t
            modifyS (set (M.insert k ix t))
            pure ix

localVar :: Name -> Compile R
localVar v =
    getsS (M.lookup v . bindings) >>= \case
        Just r  -> pure r
        Nothing -> failWith [i|captured variable #{renderName v} is not in scope|]

function :: Label -> Name -> Compile [R] -> Compile ()
function lbl n body = do
    modifyS $ \st -> st { nextReg   = 0
                        , bindings  = M.empty
                        , instrs    = []
                        , current   = lbl
                        , owner     = n
                        , nextLabel = 0
                        , blocks    = []
                        }
    params <- body
    st <- lift get
    when (M.member lbl (functions st)) $
        failWith [i|function #{show lbl} was emitted twice|]
    lift $ put st { functions = M.insert lbl (Function lbl params (reverse (blocks st))) (functions st) }

enter :: Label -> Compile ()
enter lbl = modifyS (\st -> st { current = lbl })

finish :: Terminator Label -> Compile ()
finish term = do
    st <- lift get
    let lbl = current st
    when (any ((== lbl) . blockLabel) (blocks st)) $
        failWith [i|block #{show lbl} was emitted twice|]
    lift $ put st { instrs = []
                  , blocks = Block lbl (reverse (instrs st)) term : blocks st
                  }

freshLabel :: Compile Label
freshLabel = do
    st <- lift get
    lift $ put st { nextLabel = nextLabel st + 1 }
    pure (Local (owner st) (nextLabel st))

freshReg :: Compile R
freshReg = do
    st <- lift get
    lift $ put st { nextReg = nextReg st + 1 }
    pure (R (nextReg st))

emit :: Instr Label -> Compile ()
emit x = modifyS (\st -> st { instrs = x : instrs st })

bind :: Name -> R -> Compile ()
bind v r = modifyS (\st -> st { bindings = M.insert v r (bindings st) })

bindFresh :: Name -> Compile R
bindFresh v = do
    r <- freshReg
    bind v r
    pure r

restore :: Map Name R -> Compile ()
restore saved = modifyS (\st -> st { bindings = saved })

getsS :: (CState -> a) -> Compile a
getsS = lift . gets

modifyS :: (CState -> CState) -> Compile ()
modifyS = lift . modify'

failWith :: String -> Compile a
failWith = lift . lift . Left . C8.pack

module CodeGen.Native ( buildNative
                      ) where

import CodeGen.AbstractMachine.Compile        (Con, compileUnit, constructors, runtimeFunctions)
import CodeGen.AbstractMachine.InstructionSet (Label (Entry), Program (..), Unit (..))
import CodeGen.Platform                       (Job, Platform (..), assemble, buildExecutable, objectFile)
import CodeGen.PortableHostInterface          (HostFunction (..), hostFunction)
import CodeGen.RegisterMachine                (registerMachine)
import Core.Expression                        (Expr, traverseScoped)
import Core.FreeVars                          (freeVars)
import Core.Module                            (Fun (..), Module (..), boolConstructor, renderModuleName, startPoint, unitConstructor)
import Link                                   (references)
import Optimisation                           (Optimisation (..), Optimisations, optimisationName)
import Optimisation.Dataflow                  (dataflow)
import Optimisation.Inline                    (Candidate, candidateBody)
import Pipeline                               (Saturated, compileModule, saturated)
import Store                                  (Later (..), Store, fingerprint, keyFor, recall, remember)
import Transform.Anf                          (NFun (..), NModule (..))
import TypeSystem.CheckProgram                (CheckedModule (..))
import TypeSystem.Interface                   (checkInstanceOrigins)

import           Codec.Serialise            (Serialise)
import           Control.Monad              (foldM)
import           Control.Monad.IO.Class     (liftIO)
import           Control.Monad.Trans.Except (ExceptT (..), except, runExceptT)
import           Data.ByteString            (ByteString)
import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import           Data.Functor.Const         (Const (..))
import           Data.List                  (sortOn)
import qualified Data.Map.Lazy as L
import           Data.Map.Strict            (Map)
import qualified Data.Map.Strict as M
import           Data.Set                   (Set)
import qualified Data.Set as S
import           GHC.Fingerprint            (Fingerprint)
import           GHC.Generics               (Generic)
import           System.Directory           (doesFileExist)

type Name = ByteString

-- | What compiling a module gives: its object, and what's needed to compile
-- the modules that use it, and to link them.
data Compiled =
    Compiled { compiledObject       :: !Fingerprint
             , compiledFunctions    :: !(Map Name Callee)
             , compiledConstructors :: !(Map Name Con)
             , compiledHosts        :: ![HostFunction]
             , compiledCandidates   :: !(Map Name (Later (Candidate Name)))
               -- ^ what calls to its functions can be replaced with
             , compiledReferences   :: !(Later (Map Name (Set Name)))
               -- ^ the functions that each of its functions uses
             } deriving Generic

instance Serialise Compiled

-- | All there is to know about a function, to compile a call to it: how many
-- parameters it has, and a hash of that, and of what the call can be replaced
-- with, and of everything that uses in turn.
data Callee =
    Callee { calleeArity :: !Int
           , calleeHash  :: !Fingerprint
           } deriving Generic

instance Serialise Callee

-- | The functions and constructors a module uses.
data Uses =
    Uses !(Set Name) !(Set Name)
        deriving Generic

instance Serialise Uses

-- | The modules compiled so far.
data Program' =
    Program' { objects      :: ![Fingerprint]
             , jobs         :: ![Job]
             , functions    :: !(Map Name Callee)
             , constructed  :: !(Map Name Con)
             , hosts        :: ![HostFunction]
             , candidates   :: !(Map Name (Later (Candidate Name)))
             , referencesOf :: [Map Name (Set Name)]
             }

-- | Each module is an object of its own, which is kept, by a hash of all that
-- compiling it depends on: its key, which stands for its source and the
-- interfaces it imports, and what those leave out, which is what's known of
-- each function and constructor it uses. So changing a function doesn't
-- compile the modules that use it again, unless they could have inlined it.
--
-- An unused function is compiled, and it's the linker that leaves it out, so
-- that an object doesn't depend on what uses it.
buildNative :: Store
            -> Platform
            -> Optimisations
            -> [FilePath]
            -> [String]
            -> FilePath
            -> [(Fingerprint, CheckedModule)]
            -> IO (Either ByteString ())
buildNative store platform optimisations files libraries out checked = runExceptT $ do
    except (checkInstanceOrigins (map (cmInterface . snd) checked))
    startAsm <- except (runtimeFunctions >>= assembly platform . (\fs -> Program fs Entry [] []))
    (start, startJobs) <- liftIO (assemble store platform startAsm)
    p <- foldM (compileNext store platform optimisations) (Program' [start] startJobs M.empty M.empty [] M.empty []) checked
    ExceptT (buildExecutable store platform files libraries out (reverse (objects p)) (jobs p) (hosts p) (used p))

-- | Those of these foreign functions the program can reach.
used :: Program' -> [HostFunction] -> [HostFunction]
used p missing = sortOn hostName [ h | h <- missing, hostName h `S.member` reachable ]
    where
    reachable = closure (\n -> M.findWithDefault S.empty n (M.unions (referencesOf p))) (S.singleton startPoint)

compileNext :: Store -> Platform -> Optimisations -> Program' -> (Fingerprint, CheckedModule) -> ExceptT ByteString IO Program'
compileNext store platform optimisations p (checkedKey, c) = do
    Uses fs cs <- liftIO (recall store label usesKey) >>= \case
        Just uses -> pure uses
        Nothing   -> do
            uses <- usesOf <$> except md
            uses <$ liftIO (remember store label usesKey uses)
    let key = keyFor store "compiled"
                  ( (platformName platform, map optimisationName (S.toList optimisations), checkedKey)
                  , M.toList (M.map calleeHash (functions p `M.restrictKeys` fs))
                  , M.toList (constructed p `M.restrictKeys` cs) )
    found <- liftIO (recall store label key) >>= \case
        Just hit -> (\exists -> if exists then Just hit else Nothing) <$> liftIO (doesFileExist (objectFile store (compiledObject hit)))
        Nothing  -> pure Nothing
    case found of
        Just hit -> pure (extend hit [])
        Nothing  -> do
            (asm, compiled) <- except (md >>= compileOne platform optimisations p c)
            (object, job) <- liftIO (assemble store platform asm)
            let result = compiled object
            liftIO (remember store label key result)
            pure (extend result job)
    where
    label   = C8.unpack (renderModuleName (cmName c))
    usesKey = keyFor store "uses" checkedKey
    md      = saturated c

    extend new job =
        Program' { objects      = compiledObject new : objects p
                 , jobs         = job <> jobs p
                 , functions    = functions p <> compiledFunctions new
                 , constructed  = constructed p <> compiledConstructors new
                 , hosts        = hosts p <> compiledHosts new
                 , candidates   = candidates p <> compiledCandidates new
                 , referencesOf = now (compiledReferences new) : referencesOf p
                 }

compileOne :: Platform -> Optimisations -> Program' -> CheckedModule -> Saturated -> Either ByteString (BL.ByteString, Fingerprint -> Compiled)
compileOne platform optimisations p c md = do
    (NModule fs, own) <- compileModule optimisations (M.keysSet (functions p)) (L.map now (candidates p)) (cmName c) md
    foreigns <- traverse hostFunction (getForeigns (cmTyped c))
    cons     <- constructors (getDataDefns (cmTyped c))
    let cons' = cons <> constructed p
    unit <- followed <$> compileUnit cons' (M.map calleeArity (functions p)) (cmName c, foreigns, fs)
    asm  <- assembly platform (Program (unitFunctions unit) Entry (unitStatics unit) (unitStrings unit))
    let tops    = S.fromList [ n | Fun n _ <- getFunDefns md ]
        arities = M.fromList ([ (n, length ps) | NFun n _ _ ps _ <- fs, n `S.member` tops ]
                              <> [ (hostName h, length (hostParams h)) | h <- foreigns ])
        compiled object =
            Compiled { compiledObject       = object
                     , compiledFunctions    = callees (functions p) cons' arities own
                     , compiledConstructors = cons
                     , compiledHosts        = foreigns
                     , compiledCandidates   = L.map Later own
                     , compiledReferences   = Later (M.fromList [ (n, references f) | f@(NFun n _ _ _ _) <- fs ])
                     }
    pure (asm, compiled)
    where
    followed | Dataflow `S.member` optimisations = dataflow
             | otherwise                         = id

assembly :: Platform -> Program Label -> Either ByteString BL.ByteString
assembly platform prog = registerMachine (platformTarget platform) prog >>= platformAssembly platform

-- | A module's functions, given what's known of the others'. What replaces a
-- call can use anything, whether or not its module's importers could, and that
-- can be replaced too.
callees :: Map Name Callee -> Map Name Con -> Map Name Int -> Map Name (Candidate Name) -> Map Name Callee
callees others cons arities own = M.mapWithKey (\n k -> Callee k (hashOf n)) arities
    where
    hashOf n =
        let within = closure (\m -> fst (usesIn m) `S.intersection` M.keysSet arities) (S.singleton n)
            fs     = foldMap (fst . usesIn) within S.\\ M.keysSet arities
            cs     = foldMap (snd . usesIn) within
        in fingerprint ( M.toList (alone `M.restrictKeys` within)
                       , M.toList (M.map calleeHash (others `M.restrictKeys` fs))
                       , M.toList (cons `M.restrictKeys` cs) )

    alone = M.mapWithKey (\n k -> fingerprint (k, M.lookup n own)) arities

    usesIn n = M.findWithDefault (S.empty, S.empty) n uses
    uses     = L.map (\x -> let e = candidateBody x in (freeVars e, constructorsIn e)) own

-- | The compiler uses the prelude's Bool and () itself.
usesOf :: Saturated -> Uses
usesOf md = Uses (foldMap freeVars es S.\\ S.fromList [ n | Fun n _ <- getFunDefns md ])
                 (S.fromList [boolConstructor False, boolConstructor True, unitConstructor] <> foldMap constructorsIn es)
    where
    es = [ e | Fun _ e <- getFunDefns md ]

constructorsIn :: Expr t Name -> Set Name
constructorsIn = getConst . traverseScoped (\_ _ -> Const S.empty) (\_ c -> Const (S.singleton c)) S.empty

closure :: Ord a => (a -> Set a) -> Set a -> Set a
closure next = go S.empty
    where
    go seen new
        | S.null new = seen
        | otherwise  = let seen' = seen <> new in go seen' (foldMap next new S.\\ seen')

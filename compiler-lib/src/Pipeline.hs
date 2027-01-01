module Pipeline ( compile
                , compileChecked
                , compileProgram
                , compileModules
                , compileTyped
                ) where

import Core.Expression                (Expr, Term (..))
import Core.Module                    (Module (..), ModuleName, TypeSig (..), entryPoint, mainModuleName, startPoint, unitConstructor)
import Core.Position                  (Pos)
import Link                           (link)
import Loader                         (LoadedModule)
import Optimisation                   (Optimisation (..), Optimisations)
import Optimisation.IdleArenas        (withoutIdleArenas)
import Optimisation.Inline            (inlineModules)
import Optimisation.LoopState         (withoutLoopState)
import Optimisation.Unwrap            (unwrap, wrappers)
import Optimisation.WithoutClosures   (withoutClosures)
import Transform.Anf                  (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..), anf)
import Transform.ClosureConvert       (closureConvert)
import Transform.EtaSaturate          (etaSaturateWith)
import Transform.Hoist                (hoist)
import Transform.Monomorphise.Module  (monomorphise)
import Transform.Monomorphise.Program (monomorphiseChecked)
import TypeSystem.CheckProgram        (CheckedModule (..), checkProgram)
import TypeSystem.InferModule         (inferModule)
import TypeSystem.Interface           (checkInstanceOrigins, nullaryFunctions)
import TypeSystem.Types               (MType (..), Type)

import           Control.Monad   ((>=>))
import           Data.ByteString (ByteString)
import           Data.Set        (Set)
import qualified Data.Set as S
import           Data.Functor.Identity (Identity (..))

compile :: Optimisations
        -> Module (Expr Pos ByteString) ByteString
        -> Either ByteString (NModule (MType ByteString) ByteString)
compile optimisations md = inferModule md >>= compileTyped optimisations

compileProgram :: Optimisations -> [LoadedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileProgram optimisations = checkProgram >=> compileChecked optimisations

compileChecked :: Optimisations -> [CheckedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileChecked optimisations checked = compileModules optimisations checked >>= link (foreignsOf checked) . map snd

-- | Each module on its own, with copies of what it specialises, checked as a
-- whole program; Main also has the program's start.
compileModules :: Optimisations -> [CheckedModule] -> Either ByteString [(ModuleName, NModule (MType ByteString) ByteString)]
compileModules optimisations checked = do
    checkInstanceOrigins (map cmInterface checked)
    saturated <- traverse saturate checked
    let unwrapped = map (unwrapWith optimisations (map cmTyped checked)) saturated
    ms <- traverse (lower optimisations) (inlineWith optimisations unwrapped)
    NModule fs <- link (foreignsOf checked) ms
    pure [ (cmName c, if cmName c == mainModuleName then NModule (gs <> [start fs]) else m)
         | (c, m@(NModule gs)) <- zip checked ms ]
    where
    saturate c = monomorphiseChecked c >>= etaSaturateWith (nullaryFunctions (cmImported c))

foreignsOf :: [CheckedModule] -> Set ByteString
foreignsOf checked = S.fromList [ f | c <- checked, TypeSig f _ _ <- getForeigns (cmTyped c) ]

type Saturated = Module (Expr (MType ByteString) ByteString) ByteString

-- | Given the whole program, for its newtypes.
unwrapWith :: Optimisations -> [Module a ByteString] -> Saturated -> Saturated
unwrapWith optimisations mds
    | Unwrapping `S.member` optimisations = unwrap (wrappers (foldMap getNewtypes mds) (concatMap getDataDefns mds))
    | otherwise                           = id

inlineWith :: (Functor f, Foldable f) => Optimisations -> f Saturated -> f Saturated
inlineWith optimisations = closures . loops . inlining
    where
    inlining | Inlining `S.member` optimisations  = inlineModules
             | otherwise                          = id
    loops    | LoopState `S.member` optimisations = fmap withoutLoopState
             | otherwise                          = id
    -- Both make local functions.
    closures | any (`S.member` optimisations) [Inlining, LoopState] = fmap withoutClosures
             | otherwise                                            = id

lower :: Optimisations -> Saturated -> Either ByteString (NModule (MType ByteString) ByteString)
lower optimisations md = idle <$> (closureConvert md >>= hoist >>= anf)
    where
    idle | Inlining `S.member` optimisations = withoutIdleArenas
         | otherwise                         = id

compileTyped :: Optimisations
             -> Module (Expr (Type ByteString) ByteString) ByteString
             -> Either ByteString (NModule (MType ByteString) ByteString)
compileTyped optimisations typed = do
    saturated <- unwrapWith optimisations [typed] <$> (monomorphise typed >>= etaSaturateWith mempty)
    withStart <$> lower optimisations (runIdentity (inlineWith optimisations (Identity saturated)))

-- | Add the program's start, which calls the entry point, with () if it's a
-- function, and terminates with its result, or with 0 if that's (). An entry
-- point defined as another function (main = run) is a call that returns the
-- one to call.
withStart :: NModule (MType ByteString) ByteString -> NModule (MType ByteString) ByteString
withStart (NModule fs) = NModule (fs <> [start fs])

start :: [NFun (MType ByteString) ByteString] -> NFun (MType ByteString) ByteString
start fs = NFun startPoint int S.empty [] (run (NTerminate code))
    where
    (run, code) = case [ (t, ps) | NFun n t _ ps _ <- fs, n == entryPoint ] of
        (t@(MTyArr _ r), []) : _ -> exit r (call t "main" t entryPoint [] . call r "code" t "main" [unit])
        (t@(MTyArr _ r), _)  : _ -> exit r (call r "code" t entryPoint [unit])
        (t, _) : _               -> exit t (call t "code" t entryPoint [])
        []                       -> exit int (call int "code" int entryPoint [])

    exit r c
        | r == MTyCon "()" = (c, ATerm (LitInt 0))
        | otherwise        = (c, ATerm (Var int "code"))

    call t n ft f xs = NLet t n (CExpr (CApp t (ATerm (Var ft f)) xs))

    unit = ACon (MTyCon "()") unitConstructor
    int  = MTyCon "Int"

module Pipeline ( compile
                , Saturated
                , compileChecked
                , compileModule
                , compileProgram
                , compileModules
                , compileTyped
                , saturated
                ) where

import Core.Expression                (Expr, Term (..))
import Core.Module                    (Module (..), ModuleName, TypeSig (..), entryPoint, mainModuleName, startPoint, unitConstructor)
import Core.Position                  (Pos)
import Link                           (link)
import Loader                         (LoadedModule)
import Optimisation                   (Optimisation (..), Optimisations)
import Optimisation.Inline            (Candidate, inlineModule, inlineModules)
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
import           Data.Map.Strict (Map)
import           Data.Set        (Set)
import qualified Data.Set as S
import           Data.Functor.Identity (Identity (..))
import           Data.String.Interpolate (i)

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
    ms <- traverse saturated checked >>= traverse lower . inlineWith optimisations
    NModule fs <- link (foreignsOf checked) ms
    pure [ (cmName c, if cmName c == mainModuleName then NModule (gs <> [start fs]) else m)
         | (c, m@(NModule gs)) <- zip checked ms ]

saturated :: CheckedModule -> Either ByteString Saturated
saturated c = monomorphiseChecked c >>= etaSaturateWith (nullaryFunctions (cmImported c))

-- | One module, given the other modules' top levels, and what 'inlineModule'
-- gave for them. Gives that for its own too.
compileModule :: Optimisations
              -> Set ByteString
              -> Map ByteString (Candidate ByteString)
              -> ModuleName
              -> Saturated
              -> Either ByteString (NModule (MType ByteString) ByteString, Map ByteString (Candidate ByteString))
compileModule optimisations others imported name md = do
    NModule fs <- lower md'
    if name /= mainModuleName
        then pure (NModule fs, candidates)
        else if entryPoint `elem` [ n | NFun n _ _ _ _ <- fs ]
            then pure (withStart (NModule fs), candidates)
            else Left [i|#{entryPoint :: ByteString} is not defined|]
    where
    (md', candidates)
        | Inlining `S.member` optimisations = inlineModule others imported md
        | otherwise                         = (md, mempty)

foreignsOf :: [CheckedModule] -> Set ByteString
foreignsOf checked = S.fromList [ f | c <- checked, TypeSig f _ _ <- getForeigns (cmTyped c) ]

type Saturated = Module (Expr (MType ByteString) ByteString) ByteString

inlineWith :: Traversable f => Optimisations -> f Saturated -> f Saturated
inlineWith optimisations
    | Inlining `S.member` optimisations = inlineModules
    | otherwise                         = id

lower :: Saturated -> Either ByteString (NModule (MType ByteString) ByteString)
lower md = closureConvert md >>= hoist >>= anf

compileTyped :: Optimisations
             -> Module (Expr (Type ByteString) ByteString) ByteString
             -> Either ByteString (NModule (MType ByteString) ByteString)
compileTyped optimisations typed = do
    md <- monomorphise typed >>= etaSaturateWith mempty
    withStart <$> lower (runIdentity (inlineWith optimisations (Identity md)))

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

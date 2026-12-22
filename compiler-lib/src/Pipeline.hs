module Pipeline ( Inlining (..)
                , compile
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
import Transform.Anf                  (Atom (..), CExpr (..), NExpr (..), NFun (..), NModule (..), anf)
import Transform.ClosureConvert       (closureConvert)
import Transform.EtaSaturate          (etaSaturateWith)
import Transform.Hoist                (hoist)
import Transform.Inline               (inlineModules)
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

-- | Whether calls are replaced with the bodies of what they call, and the
-- result simplified: see 'Transform.Inline'.
data Inlining = Inline | NoInline
    deriving (Bounded, Enum, Eq, Show)

compile :: Inlining
        -> Module (Expr Pos ByteString) ByteString
        -> Either ByteString (NModule (MType ByteString) ByteString)
compile inlining md = inferModule md >>= compileTyped inlining

compileProgram :: Inlining -> [LoadedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileProgram inlining = checkProgram >=> compileChecked inlining

compileChecked :: Inlining -> [CheckedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileChecked inlining checked = compileModules inlining checked >>= link (foreignsOf checked) . map snd

-- | Each module on its own, with copies of what it specialises, checked as a
-- whole program; Main also has the program's start.
compileModules :: Inlining -> [CheckedModule] -> Either ByteString [(ModuleName, NModule (MType ByteString) ByteString)]
compileModules inlining checked = do
    checkInstanceOrigins (map cmInterface checked)
    saturated <- traverse saturate checked
    ms <- traverse lower (inlineWith inlining saturated)
    NModule fs <- link (foreignsOf checked) ms
    pure [ (cmName c, if cmName c == mainModuleName then NModule (gs <> [start fs]) else m)
         | (c, m@(NModule gs)) <- zip checked ms ]
    where
    saturate c = monomorphiseChecked c >>= etaSaturateWith (nullaryFunctions (cmImported c))

foreignsOf :: [CheckedModule] -> Set ByteString
foreignsOf checked = S.fromList [ f | c <- checked, TypeSig f _ _ <- getForeigns (cmTyped c) ]

type Saturated = Module (Expr (MType ByteString) ByteString) ByteString

inlineWith :: (Functor f, Foldable f) => Inlining -> f Saturated -> f Saturated
inlineWith = \case
    Inline   -> inlineModules
    NoInline -> id

lower :: Saturated -> Either ByteString (NModule (MType ByteString) ByteString)
lower md = closureConvert md >>= hoist >>= anf

compileTyped :: Inlining
             -> Module (Expr (Type ByteString) ByteString) ByteString
             -> Either ByteString (NModule (MType ByteString) ByteString)
compileTyped inlining typed = do
    saturated <- monomorphise typed >>= etaSaturateWith mempty
    withStart <$> lower (runIdentity (inlineWith inlining (Identity saturated)))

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

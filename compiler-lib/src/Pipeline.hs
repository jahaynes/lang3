module Pipeline ( compile
                , compileChecked
                , compileProgram
                , compileModule
                , compileTyped
                ) where

import Core.Expression                (Expr, Term (..))
import Core.Module                    (Module (..), TypeSig (..), entryPoint, startPoint, unitConstructor)
import Link                           (link)
import Loader                         (LoadedModule)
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

compile :: Module (Expr () ByteString) ByteString
        -> Either ByteString (NModule (MType ByteString) ByteString)
compile md = inferModule md >>= compileTyped

compileProgram :: [LoadedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileProgram = checkProgram >=> compileChecked

compileChecked :: [CheckedModule] -> Either ByteString (NModule (MType ByteString) ByteString)
compileChecked checked = do
    checkInstanceOrigins (map cmInterface checked)
    withStart <$> (traverse compileOne checked >>= link foreigns)
    where
    foreigns = S.fromList [ f | c <- checked, TypeSig f _ _ <- getForeigns (cmTyped c) ]

    compileOne c = monomorphiseChecked c >>= compileModule (nullaryFunctions (cmImported c))

compileModule :: Set ByteString
              -> Module (Expr (MType ByteString) ByteString) ByteString
              -> Either ByteString (NModule (MType ByteString) ByteString)
compileModule importedNullary mono = do
    sat     <- etaSaturateWith importedNullary mono
    cc      <- closureConvert sat
    hoisted <- hoist cc
    anf hoisted

compileTyped :: Module (Expr (Type ByteString) ByteString) ByteString
             -> Either ByteString (NModule (MType ByteString) ByteString)
compileTyped typed = withStart <$> (monomorphise typed >>= compileMono)

compileMono :: Module (Expr (MType ByteString) ByteString) ByteString
            -> Either ByteString (NModule (MType ByteString) ByteString)
compileMono = compileModule mempty

-- | Add the program's start, which calls the entry point, with () if it's a
-- function, and terminates with its result. An entry point defined as
-- another function (main = run) is a call that returns the one to call.
withStart :: NModule (MType ByteString) ByteString -> NModule (MType ByteString) ByteString
withStart (NModule fs) = NModule (fs <> [start])
    where
    start = NFun startPoint int S.empty []
                (run (NTerminate (ATerm (Var int "code"))))

    run = case [ (t, ps) | NFun n t _ ps _ <- fs, n == entryPoint ] of
        (t@MTyArr{}, []) : _ -> call t "main" t entryPoint [] . call int "code" t "main" [unit]
        (t@MTyArr{}, _)  : _ -> call int "code" t entryPoint [unit]
        _                    -> call int "code" int entryPoint []

    call t n ft f xs = NLet t n (CExpr (CApp t (ATerm (Var ft f)) xs))

    unit = ACon (MTyCon "()") unitConstructor
    int  = MTyCon "Int"

module Transform.Names ( anfTemp
                       , etaParam
                       , initialiser
                       , inlined
                       , ignoredParam
                       , instanceFunName
                       , arenaTemp
                       , isSymbolChar
                       , isSymbolic
                       , lifted
                       , renamed
                       , specialisationName
                       , startPoint
                       , unitParam
                       , unwrapped
                       , withRenames
                       ) where

import TypeSystem.Types (Type (..), linearName, renderName)

import           Control.Monad.Trans.RWS.Strict (RWST, asks, local)
import           Data.ByteString                (ByteString)
import qualified Data.ByteString.Char8 as C8
import           Data.List                      (intercalate)
import           Data.Map.Strict                (Map)
import qualified Data.Map.Strict as M
import           Data.String                    (IsString (..))

-- | What a symbol is made of. A function can be named by one.
isSymbolChar :: Char -> Bool
isSymbolChar = (`elem` ("!#%&*+-/:<=>?@^|~" :: String))

-- | Whether a name, perhaps qualified, is a symbol.
isSymbolic :: ByteString -> Bool
isSymbolic = maybe False (isSymbolChar . snd) . C8.unsnoc

-- | A source name is letters and digits, or symbols, so every generated name has
-- a "$" or "_", and each phase's are shaped differently: NamesTest checks
-- both.

-- | C$T$m: class, type constructor, method.
instanceFunName :: (IsString s, Semigroup s) => s -> s -> s -> s
instanceFunName cls tycon method = cls <> "$" <> tycon <> "$" <> method

-- | f$Int_Bool, or f$_ with no type arguments.
specialisationName :: (IsString s, Show s) => s -> [Type s] -> s
specialisationName origName args =
    fromString (renderName origName ++ "$" ++ argsPart)

    where
    argsPart | null args = "_"
             | otherwise = intercalate "_" (map mangle args)

    mangle = \case
        TyVar v      -> renderName v
        TyCon c      -> renderName c
        t@TyApp {}   -> let (f, xs) = spine t []
                        in mangle f ++ "(" ++ intercalate "_" (map mangle xs) ++ ")"
        TyEff _      -> "{}"
        TyKind _ t   -> renderName (linearName t)
        TyView t   -> mangle t
        TyArr ps _ r -> "(" ++ intercalate "_" (map mangle ps) ++ "->" ++ mangle r ++ ")"

    spine (TyApp f x) acc = spine f (x : acc)
    spine t           acc = (t, acc)

-- | What's evaluated before an arena is freed, or while one is in use.
arenaTemp :: IsString s => Int -> s
arenaTemp = numbered "arena$"

etaParam :: IsString s => Int -> s
etaParam = numbered "eta$"

-- | f$init: what evaluates the top-level value f, the first time it's used.
initialiser :: (IsString s, Semigroup s) => s -> s
initialiser top = top <> "$init"

-- | f$0: a lambda lifted out of the top level f.
lifted :: (IsString s, Semigroup s) => s -> Int -> s
lifted top n = top <> numbered "$" n

-- | A variable of an inlined body.
inlined :: IsString s => Int -> s
inlined = numbered "inl$"

anfTemp :: IsString s => Int -> s
anfTemp = numbered "anf_"

startPoint :: IsString s => s
startPoint = "$start"

unitParam :: IsString s => Int -> s
unitParam = numbered "unit_"

ignoredParam :: IsString s => Int -> s
ignoredParam = numbered "ignored_"

-- | A function that's the value of a top level, once its wrapper has gone.
unwrapped :: IsString s => s
unwrapped = "unwrap$"

numbered :: IsString s => String -> Int -> s
numbered prefix n = fromString (prefix ++ show n)

renamed :: (Monad m, Monoid w, Ord s) => s -> RWST (Map s s) w st m s
renamed v = asks (M.findWithDefault v v)

withRenames :: Ord s => [(s, s)] -> RWST (Map s s) w st m a -> RWST (Map s s) w st m a
withRenames rs = local (M.union (M.fromList rs))

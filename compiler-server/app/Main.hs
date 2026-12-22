{-# LANGUAGE MultiParamTypeClasses #-}

module Main ( main ) where

import CodeGen.AbstractMachine.InstructionSet (Label (..))
import CodeGen.AbstractMachine.Pretty         (renderProgramWhere)
import Interpret.Both                         (Both (..), runBoth)
import Interpret.Common                       (renderValue)
import Interpret.Eval                         (Eval, collect)
import Core.Module                            (fromPrelude, inPrelude, renderModuleName, startPoint)
import Link                                   (reachable, reachableFrom)
import Loader                                 (LoadedModule (..), loadSource)
import Optimisation                           (Optimisation, Optimisations, optimisationNamed)
import Pretty.Class                           (prettyAnf, prettyModule)
import Transform.Anf                          (NFun (..), NModule (..))
import TypeSystem.Types                       (MType)

import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
import qualified Data.Set as S
import           Data.Text                (Text)
import qualified Data.Text as T
import qualified Data.Text.Encoding as TE
import qualified Data.Text.Encoding.Error as TE
import           Network.Wai              (Middleware, requestHeaders)
import           Network.Wai.Handler.Warp (run)
import           Network.Wai.Middleware.Cors
import           Servant
import           Control.Applicative      ((<|>))
import           Control.Exception        (SomeException, evaluate, try)
import           Control.Monad.IO.Class   (liftIO)
import           Data.ByteString          (ByteString)
import           Data.String.Interpolate  (i)
import           Control.Monad            (unless)
import           System.Directory         (doesFileExist, makeAbsolute)
import           System.Environment       (getArgs)
import           System.Exit              (die)
import           System.Timeout           (timeout)
import           WaiAppStatic.Storage.Filesystem (defaultWebAppSettings)
import           WaiAppStatic.Types       (ssIndices, unsafeToPiece)
import           Web.FormUrlEncoded       (FromForm (..), parseAll, parseUnique)

-- | The source, and what to do to the program that's shown optimised.
data CompileReq =
    CompileReq Text Optimisations

instance FromForm CompileReq where
    fromForm f = CompileReq <$> parseUnique "source" f
                            <*> (S.fromList <$> (parseAll "optimise" f >>= traverse named))
        where
        named :: Text -> Either Text Optimisation
        named n = maybe (Left [i|no optimisation called #{n}|]) Right (optimisationNamed (T.unpack n))

data HTML

instance Accept HTML where
    contentType _ = "text/html;charset=utf-8"

instance MimeRender HTML Text where
    mimeRender _ = BL.fromStrict . TE.encodeUtf8

-- X-Compile-Status is "ok" or "error"; the page uses it to colour the status bar.
type CompileResult = Headers '[Header "X-Compile-Status" Text] Text

-- X-Run-Status is "ok" (every interpreter succeeded and they agree), "disagree",
-- or "error" (any one failed, or wasn't run).
type RunResult = Headers '[Header "X-Compile-Status" Text, Header "X-Run-Status" Text] Text

type Api = "compile" :> ReqBody '[FormUrlEncoded] CompileReq :> Post '[HTML] CompileResult
      :<|> "run"     :> ReqBody '[FormUrlEncoded] CompileReq :> Post '[HTML] RunResult
      :<|> "health"  :> Get '[PlainText] Text
      :<|> Raw

server :: FilePath -> FilePath -> Server Api
server staticDir libDir = compileH libDir
              :<|> runH libDir
              :<|> pure "ok"
              :<|> serveDirectoryWith (defaultWebAppSettings staticDir)
                       { ssIndices = [unsafeToPiece "index.html"] }

-- Errors are returned as 200 so htmx swaps them into the output panes.
-- The response replaces #output (the pretty-printed parse) and, out of band,
-- #compiled (the ANF) and #codegen (the generated instructions), and the same
-- once they're optimised as asked, #optimised and #optimised-codegen, leaving out what
-- comes from the prelude. The interpreter panes are reset, since their results
-- no longer match the source.
-- Imports in the source are resolved against libDir.
compileH :: FilePath -> CompileReq -> Handler CompileResult
compileH libDir (CompileReq src optimisations) = do
    loaded <- liftIO $ loadSource [libDir] (TE.encodeUtf8 src)
    let (status, panes) = compilePanes (compiledBoth optimisations loaded)
    pure . addHeader status $ panes <> notRun
  where
    notRun = foldMap (\p -> pane p Skipped "not run: press Run") ["core", "anf", "machine"]

data Compiled =
    Compiled { modules   :: [LoadedModule]
             , plain     :: Both
             , optimised :: Both
             }

compiledBoth :: Optimisations -> Either ByteString [LoadedModule] -> Either ByteString Compiled
compiledBoth optimisations = fmap (\mods -> Compiled mods (runBoth mempty mods) (runBoth optimisations mods))

compilePanes :: Either ByteString Compiled -> (Text, Text)
compilePanes = \case
    Left err -> ( "error"
                , pane "output" Failed (decode err)
               <> foldMap (\p -> pane p Skipped "not run: parse failed") ["compiled", "codegen", "optimised", "optimised-codegen"] )
    Right c ->
        let (ok, panes) = codePanes "compiled" "codegen" ownAnf (plain c)
            (ok', panes')
                | Left _ <- bothCompiled (plain c) = (False, foldMap (\p -> pane p Skipped "not run: compile failed") ["optimised", "optimised-codegen"])
                | otherwise                        = codePanes "optimised" "optimised-codegen" (ownAnf . withoutInlined (plain c)) (optimised c)
        in ( if ok && ok' then "ok" else "error"
           , pane "output" Succeeded (decode (prettyModules (modules c))) <> panes <> panes' )

-- | Whether it compiled, and the panes with these names for its ANF, or as much
-- as this gives of it, and for its generated instructions.
codePanes :: Text -> Text -> (Anf -> Anf) -> Both -> (Bool, Text)
codePanes anfPane codePane shown both =
    case (bothCompiled both, bothCodegen both) of
        (Left err, _)          -> (False, pane anfPane Failed (decode err) <> pane codePane Skipped "not run: compile failed")
        (Right nm, Left err)   -> (False, anf nm <> pane codePane Failed (decode err))
        (Right nm, Right prog) -> (True, anf nm <> pane codePane Succeeded (T.pack (renderProgramWhere ownLabel prog)))
    where
    anf = pane anfPane Succeeded . decode . prettyAnf . shown

type Anf = NModule (MType ByteString) ByteString

-- | The optimised program without the functions that are no longer called,
-- but with those that never were, so one can be looked at before it's used.
withoutInlined :: Both -> Anf -> Anf
withoutInlined before (NModule fs) = NModule (reachableFrom (startPoint : unused) fs)
    where
    unused = case bothCompiled before of
        Left _              -> []
        Right (NModule fs') -> S.toList (names fs' `S.difference` names (reachable startPoint fs'))

    names gs = S.fromList [ n | NFun n _ _ _ _ <- gs ]

prettyModules :: [LoadedModule] -> ByteString
prettyModules mods = C8.intercalate "\n" [ [i|-- #{renderModuleName (lmName m)}\n#{prettyModule (lmModule m)}|]
                                         | m <- mods, not (inPrelude (lmName m)) ]

ownAnf :: NModule t ByteString -> NModule t ByteString
ownAnf (NModule fs) = NModule [ f | f@(NFun n _ _ _ _) <- fs, not (fromPrelude n) ]

ownLabel :: Label -> Bool
ownLabel = \case
    Fun n     -> not (fromPrelude n)
    Local n _ -> not (fromPrelude n)
    _         -> True

runH :: FilePath -> CompileReq -> Handler RunResult
runH libDir (CompileReq src optimisations) = do
    loaded <- liftIO $ loadSource [libDir] (TE.encodeUtf8 src)
    let results         = compiledBoth optimisations loaded
        (status, panes) = compilePanes results
    (core, anf, machine) <- liftIO $ case results of
        Left _  -> pure (NotRun "not run: parse failed", NotRun "not run: parse failed", NotRun "not run: parse failed")
        Right c -> do
            core    <- either (pure . NotRun . ("not run: " <>) . decode) (interpret renderValue) (bothCore (plain c))
            anf     <- withOptimised c (either (const (pure (NotRun "not run: compile failed"))) (interpret renderValue) . bothAnf)
            machine <- withOptimised c (either (const (pure (NotRun "not run: codegen failed"))) (interpret show) . bothAbstractMachine)
            pure (core, anf, machine)
    let runStatus = case (core, anf, machine) of
            (Ran a, Ran b, Ran c) | a == b && b == c -> "ok"
                                  | otherwise        -> "disagree"
            (_, Differs _, _)                        -> "disagree"
            (_, _, Differs _)                        -> "disagree"
            _                                        -> "error"
    pure . addHeader status . addHeader runStatus $
        panes <> runPane "core" core <> runPane "anf" anf <> runPane "machine" machine

data Run = Ran Text | Crashed Text | NotRun Text
         | Differs Text  -- ^ optimised, it gave something else
    deriving Eq

-- | Run the program as it is, and if that works, optimised too.
withOptimised :: Compiled -> (Both -> IO Run) -> IO Run
withOptimised c go = go (plain c) >>= \case
    Ran v -> go (optimised c) >>= \result -> pure $ case result of
        Ran v' | v' == v -> Ran v
               | otherwise -> differs v v'
        Crashed e -> differs v e
        NotRun e  -> differs v e
        Differs e -> differs v e
    failed -> pure failed
    where
    differs :: Text -> Text -> Run
    differs v v' = Differs [i|#{v}\n\noptimised, it gives something else:\n#{v'}|]

runPane :: Text -> Run -> Text
runPane ident = \case
    Ran v     -> pane ident Succeeded v
    Crashed e -> pane ident Failed e
    Differs e -> pane ident Failed e
    NotRun r  -> pane ident Skipped r

interpret :: (a -> String) -> Eval ByteString a -> IO Run
interpret render result = do
    out <- try . timeout runLimitMicros . evaluate . forced $
               either (Left . after . decode) (Right . after . T.pack . render) end
    pure $ case out of
        Left e                -> Crashed [i|exception: #{e :: SomeException}|]
        Right Nothing         -> Crashed "timed out after 5s"
        Right (Just (Left e)) -> Crashed e
        Right (Just (Right v))-> Ran v
  where
    (output, end) = collect [] result -- TODO a way for the page to give input
    after         = (T.unlines (map decode output) <>)
    forced r = either T.length T.length r `seq` r

runLimitMicros :: Int
runLimitMicros = 5000000

decode :: ByteString -> Text
decode = TE.decodeUtf8With TE.lenientDecode

data Outcome = Succeeded | Failed | Skipped

pane :: Text -> Outcome -> Text -> Text
pane ident outcome body = mconcat
    [ "<pre id=\"", ident, "\"", cls, oob, ">", escape body, "</pre>" ]
  where
    cls = case outcome of
              Succeeded -> ""
              Failed    -> " class=\"error\""
              Skipped   -> " class=\"skipped\""
    oob | ident == "output" = ""
        | otherwise         = " hx-swap-oob=\"true\""

escape :: Text -> Text
escape = T.concatMap $ \case
    '<' -> "&lt;"
    '>' -> "&gt;"
    '&' -> "&amp;"
    '"' -> "&quot;"
    c   -> T.singleton c

-- Dev-only CORS: allow pages served from any localhost port, or opened from
-- file:// (Origin: null). htmx's HX-* request headers force a preflight.
devCors :: Middleware
devCors = cors $ \req -> do
    origin <- lookup "Origin" (requestHeaders req)
    if isLocal origin
        then Just simpleCorsResourcePolicy
                { corsOrigins        = Just ([origin], False)
                , corsRequestHeaders = [ "Content-Type", "HX-Request", "HX-Current-URL"
                                       , "HX-Target", "HX-Trigger", "HX-Trigger-Name"
                                       , "HX-Boosted", "HX-Prompt" ]
                , corsExposedHeaders = Just ["X-Compile-Status", "X-Run-Status"]
                , corsVaryOrigin     = True
                }
        else Nothing
  where
    isLocal "null" = True
    isLocal o      = C8.takeWhile (/= ':') (dropScheme o) `elem` ["localhost", "127.0.0.1", "[::1]"]
    dropScheme o   = maybe o id $  C8.stripPrefix "http://" o
                               <|> C8.stripPrefix "https://" o

main :: IO ()
main = do
    args <- getArgs
    let (port, staticDir, libDir) =
            case args of
                [p, d, l] -> (read p, d, l)
                [p, d]    -> (read p, d, ".")
                [p]       -> (read p, "frontend", ".")
                _         -> (8080, "frontend", ".")
    absLib <- makeAbsolute libDir
    absDir <- makeAbsolute staticDir
    found  <- doesFileExist (absDir <> "/index.html")
    unless found . die $ [i|No index.html in #{absDir} (run from the repo root, or pass STATIC_DIR)|]
    putStrLn [i|Serving #{absDir} at http://localhost:#{port}/|]
    putStrLn [i|Imports resolve under #{absLib}|]
    run port . devCors $ serve (Proxy :: Proxy Api) (server absDir absLib)

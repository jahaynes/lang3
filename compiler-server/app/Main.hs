{-# LANGUAGE MultiParamTypeClasses #-}

module Main ( main ) where

import Interpret.Anf           (runAnf)
import Interpret.Common        (Value, renderValue)
import Interpret.Core          (runCore)
import Core.Module             (renderModuleName)
import Loader                  (LoadedModule (..), loadSource)
import Pipeline                (compileProgram)
import Pretty.Class            (prettyAnf, prettyModule)
import TypeSystem.CheckProgram (inferProgram)

import qualified Data.ByteString.Char8 as C8
import qualified Data.ByteString.Lazy as BL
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
import           Control.Monad            (unless)
import           System.Directory         (doesFileExist, makeAbsolute)
import           System.Environment       (getArgs)
import           System.Exit              (die)
import           System.Timeout           (timeout)
import           WaiAppStatic.Storage.Filesystem (defaultWebAppSettings)
import           WaiAppStatic.Types       (ssIndices, unsafeToPiece)
import           Web.FormUrlEncoded       (FromForm (..), parseUnique)

newtype CompileReq =
    CompileReq Text

instance FromForm CompileReq where
    fromForm f = CompileReq <$> parseUnique "source" f

data HTML

instance Accept HTML where
    contentType _ = "text/html;charset=utf-8"

instance MimeRender HTML Text where
    mimeRender _ = BL.fromStrict . TE.encodeUtf8

-- X-Compile-Status is "ok" or "error"; the page uses it to colour the status bar.
type CompileResult = Headers '[Header "X-Compile-Status" Text] Text

-- X-Run-Status is "ok" (both interpreters succeeded and agree), "disagree",
-- or "error" (either one failed, or wasn't run).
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
-- #compiled (the result of the full Pipeline.compile). The interpreter panes
-- are reset, since their results no longer match the source.
-- Imports in the source are resolved against libDir.
compileH :: FilePath -> CompileReq -> Handler CompileResult
compileH libDir (CompileReq src) = do
    loaded <- liftIO $ loadSource [libDir] (TE.encodeUtf8 src)
    let (status, panes) = compilePanes loaded
    pure . addHeader status $ panes <> notRun
  where
    notRun = pane "core" Skipped "not run: press Run" <> pane "anf" Skipped "not run: press Run"

compilePanes :: Either ByteString [LoadedModule] -> (Text, Text)
compilePanes = \case
    Left err -> ("error", pane "output" Failed (decode err) <> pane "compiled" Skipped "not run: parse failed")
    Right mods ->
        let parsed = pane "output" Succeeded (decode (prettyModules mods))
        in case compileProgram mods of
            Left err -> ("error", parsed <> pane "compiled" Failed (decode err))
            Right nm -> ("ok",    parsed <> pane "compiled" Succeeded (decode (prettyAnf nm)))

prettyModules :: [LoadedModule] -> ByteString
prettyModules mods = C8.intercalate "\n" [ "-- " <> renderModuleName (lmName m) <> "\n" <> prettyModule (lmModule m) | m <- mods ]

runH :: FilePath -> CompileReq -> Handler RunResult
runH libDir (CompileReq src) = do
    parsed <- liftIO $ loadSource [libDir] (TE.encodeUtf8 src)
    let (status, panes) = compilePanes parsed
    (core, anf) <- liftIO $ case parsed of
        Left _   -> pure (NotRun "not run: parse failed", NotRun "not run: parse failed")
        Right mods -> do
            core <- either (pure . NotRun . ("not run: " <>) . decode)
                           (interpret . runCore)
                           (inferProgram mods)
            anf  <- either (const (pure (NotRun "not run: compile failed")))
                           (interpret . runAnf)
                           (compileProgram mods)
            pure (core, anf)
    let runStatus = case (core, anf) of
            (Ran a, Ran b) | a == b    -> "ok"
                           | otherwise -> "disagree"
            _                          -> "error"
    pure . addHeader status . addHeader runStatus $
        panes <> runPane "core" core <> runPane "anf" anf

data Run = Ran Text | Crashed Text | NotRun Text

runPane :: Text -> Run -> Text
runPane ident = \case
    Ran v     -> pane ident Succeeded v
    Crashed e -> pane ident Failed e
    NotRun r  -> pane ident Skipped r

interpret :: Either ByteString (Value ByteString) -> IO Run
interpret result = do
    out <- try . timeout runLimitMicros . evaluate . forced $
               either (Left . decode) (Right . T.pack . renderValue) result
    pure $ case out of
        Left e                -> Crashed ("exception: " <> T.pack (show (e :: SomeException)))
        Right Nothing         -> Crashed "timed out after 5s"
        Right (Just (Left e)) -> Crashed e
        Right (Just (Right v))-> Ran v
  where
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
    unless found . die $ "No index.html in " <> absDir <> " (run from the repo root, or pass STATIC_DIR)"
    putStrLn $ "Serving " <> absDir <> " at http://localhost:" <> show port <> "/"
    putStrLn $ "Imports resolve under " <> absLib
    run port . devCors $ serve (Proxy :: Proxy Api) (server absDir absLib)

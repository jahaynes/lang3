{-# LANGUAGE MultiParamTypeClasses #-}

module Main ( main ) where

import Parse.LexAndParse (runModule)
import Pipeline          (compile)
import Pretty.Class      (prettyAnf, prettyModule)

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
import           Control.Monad            (unless)
import           System.Directory         (doesFileExist, makeAbsolute)
import           System.Environment       (getArgs)
import           System.Exit              (die)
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

type Api = "compile" :> ReqBody '[FormUrlEncoded] CompileReq :> Post '[HTML] CompileResult
      :<|> "health"  :> Get '[PlainText] Text
      :<|> Raw

server :: FilePath -> Server Api
server staticDir = compileH
              :<|> pure "ok"
              :<|> serveDirectoryWith (defaultWebAppSettings staticDir)
                       { ssIndices = [unsafeToPiece "index.html"] }

-- Errors are returned as 200 so htmx swaps them into the output panes.
-- The response replaces #output (the pretty-printed parse) and, out of band,
-- #compiled (the result of the full Pipeline.compile).
compileH :: CompileReq -> Handler CompileResult
compileH (CompileReq src) =
    pure $ case runModule (TE.encodeUtf8 src) of
        Left err -> addHeader "error" $
            pane "output" Failed (decode err) <> pane "compiled" Skipped "not run: parse failed"
        Right md ->
            let parsed = pane "output" Succeeded (decode (prettyModule md))
            in case compile md of
                Left err ->
                    addHeader "error" $ parsed <> pane "compiled" Failed (decode err)
                Right nm ->
                    addHeader "ok" $ parsed <> pane "compiled" Succeeded (decode (prettyAnf nm))
  where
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
                , corsExposedHeaders = Just ["X-Compile-Status"]
                , corsVaryOrigin     = True
                }
        else Nothing
  where
    isLocal "null" = True
    isLocal o      = C8.takeWhile (/= ':') (dropScheme o) `elem` ["localhost", "127.0.0.1", "[::1]"]
    dropScheme o   = maybe o id $  C8.stripPrefix "http://" o
                               <|> C8.stripPrefix "https://" o

-- Usage: compiler-server [PORT] [STATIC_DIR]
main :: IO ()
main = do
    args <- getArgs
    let (port, staticDir) =
            case args of
                [p, d] -> (read p, d)
                [p]    -> (read p, "frontend")
                _      -> (8080, "frontend")
    absDir <- makeAbsolute staticDir
    found  <- doesFileExist (absDir <> "/index.html")
    unless found . die $ "No index.html in " <> absDir <> " (run from the repo root, or pass STATIC_DIR)"
    putStrLn $ "Serving " <> absDir <> " at http://localhost:" <> show port <> "/"
    run port . devCors $ serve (Proxy :: Proxy Api) (server absDir)

{-# LANGUAGE MultiParamTypeClasses #-}

module Main ( main ) where

import CodeGen.AbstractMachine.InstructionSet (Label (..))
import CodeGen.AbstractMachine.Pretty         (renderProgramWhere)
import Interpret.Both                         (Both (..), runBoth)
import Interpret.Common                       (renderValue)
import Interpret.Eval                         (Eval, collect)
import Core.Module                            (fromPrelude, inPrelude, renderModuleName)
import Loader                                 (LoadedModule (..), loadSource)
import Pipeline                               (Inlining (..))
import Pretty.Class                           (prettyAnf, prettyModule)
import Transform.Anf                          (NFun (..), NModule (..))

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
import           Data.String.Interpolate  (i)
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
-- #compiled (the ANF from Pipeline.compile) and #codegen (the generated
-- instructions), leaving out what comes from the prelude. The interpreter
-- panes are reset, since their results no longer match the source.
-- Imports in the source are resolved against libDir.
compileH :: FilePath -> CompileReq -> Handler CompileResult
compileH libDir (CompileReq src) = do
    loaded <- liftIO $ loadSource [libDir] (TE.encodeUtf8 src)
    let (status, panes) = compilePanes (withBoth loaded)
    pure . addHeader status $ panes <> notRun
  where
    notRun = foldMap (\p -> pane p Skipped "not run: press Run") ["core", "anf", "machine"]

withBoth :: Either ByteString [LoadedModule] -> Either ByteString ([LoadedModule], Both)
withBoth = fmap (\mods -> (mods, runBoth Inline mods))

compilePanes :: Either ByteString ([LoadedModule], Both) -> (Text, Text)
compilePanes = \case
    Left err -> ( "error"
                , pane "output" Failed (decode err)
               <> pane "compiled" Skipped "not run: parse failed"
               <> pane "codegen" Skipped "not run: parse failed" )
    Right (mods, both) ->
        let parsed = pane "output" Succeeded (decode (prettyModules mods))
        in case (bothCompiled both, bothCodegen both) of
            (Left err, _) -> ("error", parsed <> pane "compiled" Failed (decode err)
                                              <> pane "codegen" Skipped "not run: compile failed")
            (Right nm, Left err) -> ("error", parsed <> pane "compiled" Succeeded (decode (prettyAnf (ownAnf nm)))
                                                     <> pane "codegen" Failed (decode err))
            (Right nm, Right prog) -> ("ok", parsed <> pane "compiled" Succeeded (decode (prettyAnf (ownAnf nm)))
                                                    <> pane "codegen" Succeeded (T.pack (renderProgramWhere ownLabel prog)))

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
runH libDir (CompileReq src) = do
    loaded <- liftIO $ loadSource [libDir] (TE.encodeUtf8 src)
    let results         = withBoth loaded
        (status, panes) = compilePanes results
    (core, anf, machine) <- liftIO $ case results of
        Left _   -> pure (NotRun "not run: parse failed", NotRun "not run: parse failed", NotRun "not run: parse failed")
        Right (_, both) -> do
            core    <- either (pure . NotRun . ("not run: " <>) . decode) (interpret renderValue) (bothCore both)
            anf     <- either (const (pure (NotRun "not run: compile failed"))) (interpret renderValue) (bothAnf both)
            machine <- either (const (pure (NotRun "not run: codegen failed"))) (interpret show) (bothAbstractMachine both)
            pure (core, anf, machine)
    let runStatus = case (core, anf, machine) of
            (Ran a, Ran b, Ran c) | a == b && b == c -> "ok"
                                  | otherwise        -> "disagree"
            _                                        -> "error"
    pure . addHeader status . addHeader runStatus $
        panes <> runPane "core" core <> runPane "anf" anf <> runPane "machine" machine

data Run = Ran Text | Crashed Text | NotRun Text

runPane :: Text -> Run -> Text
runPane ident = \case
    Ran v     -> pane ident Succeeded v
    Crashed e -> pane ident Failed e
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

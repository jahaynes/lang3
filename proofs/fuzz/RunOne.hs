{-# LANGUAGE LambdaCase, OverloadedStrings #-}
import Oracle
import Loader
import Pipeline
import Optimisation
import TypeSystem.CheckProgram
import qualified Data.ByteString.Char8 as C8
import System.Environment
import Control.Monad
main = getArgs >>= mapM_ (\f -> do
    src <- C8.readFile f
    ms <- loadSource [] src
    case ms >>= checkProgram of
        Left e -> putStrLn (f <> ": refused " <> take 150 (C8.unpack e))
        Right c -> forM_ [mempty, allOptimisations] $ \o -> case compileChecked o c of
            Left e -> putStrLn (f <> ": compile " <> C8.unpack e)
            Right p -> run 1000000 p >>= \r -> putStrLn (f <> ": " <> show r))

{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- | Makes a program that has a fault smaller, for as long as it still has one: by taking
-- lines out, and putting part of an expression in place of all of it.
module Main (main) where
import Oracle
import Quick
import Optimisation
import Pipeline
import Control.Exception
import qualified Data.ByteString.Char8 as C8
import Data.Char (isAlphaNum)
import Data.List
import System.Environment
import System.Timeout

main :: IO ()
main = getArgs >>= mapM_ (\f -> do
    src <- C8.unpack <$> C8.readFile f
    lib <- prepare "import Collections.List (List(..)) qualified as L\nimport Core.Bytes qualified as B (length)\nimport Core.Int qualified as I (toDecimal)\nmain () = ()\n"
    first <- faulty lib src
    case first of
        Nothing -> putStrLn (f <> ": no fault")
        Just why -> do
            small <- shrink (fmap (== Just (kind why)) . fmap (fmap kind) . faulty lib) (lines src)
            putStrLn ("-- " <> f <> ": " <> why)
            putStrLn (unlines small))
    where kind = takeWhile (/= ':')

faulty :: Lib -> String -> IO (Maybe String)
faulty lib src = fmap (either (\e -> const Nothing (e :: SomeException)) (maybe Nothing id)) . try . timeout 5000000 $
    case quick lib (C8.pack src) of
        Left _ -> pure Nothing
        Right ck -> go [mempty, allOptimisations] where
            go [] = pure Nothing
            go (o : os) = case compileChecked o ck of
                Left _ -> go os
                Right p -> run 100000 p >>= \case { Fault w -> pure (Just (w <> (if null o then "" else " (optimised)"))); _ -> go os }

shrink :: (String -> IO Bool) -> [String] -> IO [String]
shrink bad = go
    where
    go ls = firstOf (chunks ls <> insides ls) >>= maybe (pure ls) go
    firstOf = \case { [] -> pure Nothing; c : cs -> bad (unlines c) >>= \b -> if b then pure (Just c) else firstOf cs }

    chunks ls = [ take i ls <> drop (i + n) ls | n <- takeWhile (> 0) (iterate (`div` 2) (length ls `div` 2)), i <- [0, max 1 (n `div` 2) .. length ls - n] ]
        -- the body of an alternative or a let in place of all of it
        <> [ take i ls <> map (drop k) (take n (drop j ls)) <> drop (i + n0) ls
           | i <- [0 .. length ls - 1], let c = indent (ls !! i), let n0 = 1 + length (takeWhile ((> c) . indent) (drop (i + 1) ls)), n0 > 1
           , j <- [i + 1 .. i + n0 - 1], let k = indent (ls !! j) - c, let n = 1 + length (takeWhile ((>= c + k) . indent) (take (i + n0 - j - 1) (drop (j + 1) ls))) ]
    indent = length . takeWhile (== ' ')

    insides ls = [ take i ls <> [l'] <> drop (i + 1) ls | (i, l) <- zip [0 ..] ls, l' <- smaller l ]
    smaller l = [ a <> new <> c | (a, '(' : rest) <- zip (inits l) (tails l), Just (b, c) <- [close 0 "" rest]
                , new <- ["1", "Nil", "x"] <> parts b, length new < length b + 2 ]
    close :: Int -> String -> String -> Maybe (String, String)
    close n acc = \case
        [] -> Nothing
        ')' : r | n == 0 -> Just (reverse acc, r)
                | otherwise -> close (n - 1) (')' : acc) r
        '(' : r -> close (n + 1) ('(' : acc) r
        c : r -> close n (c : acc) r
    parts b = nub ([ "(" <> p <> ")" | ('(' : r) <- tails b, Just (p, _) <- [close 0 "" r] ] <> filter (all isAlphaNum) (words b))

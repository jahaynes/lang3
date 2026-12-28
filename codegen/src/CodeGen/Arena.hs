-- | Where things are in an arena, which starts at a multiple of its size with a
-- header. This is the only place that says so, but for lang3.h's l3_arena, which C
-- needs: ArenaTest checks that they agree.
module CodeGen.Arena ( definitions
                     , end
                     , freed
                     , freedList
                     , givenBack
                     , headerWords
                     , hp
                     , next
                     , peak
                     , regionBytes
                     , reused
                     , sizeInWords
                     ) where

import Data.List (find)

regionBytes :: Int
regionBytes = 1024 * 1024 * 1024

-- | The size of the objects in each list of freed ones, in words, from list 1. There's
-- one for each size up to 32, and then four for each time it doubles.
listSizes :: [Int]
listSizes = [1 .. 32] <> [ quarter * k | quarter <- [8, 16, 32, 64, 128], k <- [5 .. 8] ]

-- | The list that an object of this many words goes in when it's freed, unless
-- it's too big for any.
freedList :: Int -> Maybe Int
freedList n = fst <$> find ((>= n) . snd) (zip [1 ..] listSizes)

-- | How much is allocated for an object that needs this many words: as much as
-- anything in its list has.
sizeInWords :: Int -> Int
sizeInWords n = maybe n (\l -> listSizes !! (l - 1)) (freedList n)

-- | In words. The lists start at 0, though nothing is in that one.
freed, hp, end, next, reused, givenBack, peak, headerWords :: Int
freed       = 1 + length listSizes
hp          = freed
end         = hp + 1
next        = hp + 2
reused      = hp + 3
givenBack   = hp + 4
peak        = hp + 5
headerWords = hp + 6

-- | For the runtime's assembly: in bytes, but for how many lists there are.
definitions :: [(String, Int)]
definitions =
    ("arena_freed", freed)
    : [ (name, 8 * at) | (name, at) <- [ ("arena_hp", hp), ("arena_end", end), ("arena_next", next), ("arena_reused", reused)
                                       , ("arena_given_back", givenBack), ("arena_peak", peak), ("arena_size", headerWords) ] ]

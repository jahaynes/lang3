-- | Where things are in an arena's header. This is the only place that says so, but
-- for lang3.h's l3_arena, which C needs: ArenaTest checks that they agree.
module CodeGen.Arena ( definitions
                     , end
                     , headerWords
                     , hp
                     , linearSizes
                     , next
                     , regionBytes
                     ) where

regionBytes :: Int
regionBytes = 1024 * 1024 * 1024

-- | In words.
hp, end, next, headerWords :: Int
hp          = 0
end         = 1
next        = 2
headerWords = 3

-- | What's linear has a heap of its own. l3_linear has where it's been given out up to,
-- where it ends, and then the first of the freed objects of each size, in words, from 2
-- up: each has the next in its first word. This is how many words that is: lang3.h has it too.
linearSizes :: Int
linearSizes = 64

-- | For the runtime's assembly, in bytes.
definitions :: [(String, Int)]
definitions = [ ("arena_region", regionBytes) ] <> [ (name, 8 * at) | (name, at) <- [("arena_hp", hp), ("arena_end", end), ("arena_next", next), ("arena_size", headerWords), ("linear_size", linearSizes)] ]

-- | Where things are in an arena's header. This is the only place that says so, but
-- for lang3.h's l3_arena, which C needs: ArenaTest checks that they agree.
module CodeGen.Arena ( definitions
                     , end
                     , headerWords
                     , hp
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

-- | For the runtime's assembly, in bytes.
definitions :: [(String, Int)]
definitions = [ (name, 8 * at) | (name, at) <- [("arena_hp", hp), ("arena_end", end), ("arena_next", next), ("arena_size", headerWords)] ]

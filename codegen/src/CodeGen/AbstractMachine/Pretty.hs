module CodeGen.AbstractMachine.Pretty ( renderLabel
                                      , renderProgram
                                      , renderProgramWhere
                                      ) where

import CodeGen.AbstractMachine.InstructionSet (Block (..), Callee (..), Function (..), Instr (..), Label (..), Program (..), R (..), Signedness (..), Static (..), Terminator (..), Width (..))
import CodeGen.PortableHostInterface          (HostFunction (..))

import qualified Data.ByteString.Char8 as C8
import           Data.List               (intercalate, sortOn)
import qualified Data.Map.Strict as M
import           Data.String.Interpolate (i)

renderProgram :: Program Label -> String
renderProgram = renderProgramWhere (const True)

renderProgramWhere :: (Label -> Bool) -> Program Label -> String
renderProgramWhere keep prog = unlines $
       [ "statics:" ]
    <> [ [i|  #{ix :: Int}: #{static s}|] | (ix, s) <- zip [0 ..] (programStatics prog), keepStatic s ]
    <> [ "strings:" ]
    <> zipWith (\ix s -> [i|  #{ix :: Int}: #{show s}|]) [0 ..] (programStrings prog)
    <> concatMap function (filter (keep . funLabel) (M.elems (programFunctions prog)))
    where
    keepStatic = \case
        StaticClosure l -> keep l
        StaticData _    -> True
        StaticValue l   -> keep l

    order = \case
        Entry      -> (0 :: Int, "", -1)
        Fun n      -> (2, n, -1)
        Local n ix -> (2, n, ix)

    static :: Static Label -> String
    static = \case
        StaticClosure l -> [i|closure #{renderLabel l}|]
        StaticData tag  -> [i|data #{tag}|]
        StaticValue l   -> [i|value of #{renderLabel l}|]

    function (Function l ps bs) =
        "" : [i|fun #{renderLabel l}(#{intercalate ", " (map reg ps)}):|]
           : concatMap (block l) (sortOn (order . blockLabel) bs)

    block entry (Block l body exit) =
        [ [i|  #{renderLabel l}:|] | l /= entry ] <> map ("    " <>) (map instr body <> [terminator exit])

renderLabel :: Label -> String
renderLabel = \case
    Entry       -> "$entry"
    Fun n       -> C8.unpack n
    Local n ix  -> C8.unpack n <> "#" <> show ix

instr :: Instr Label -> String
instr = \case
    Mov d n          -> [i|mov #{reg d} #{n}|]
    MovR d s         -> [i|mov #{reg d} #{reg s}|]
    Bin d Signed op a b   -> [i|bin #{reg d} #{op} #{reg a} #{reg b}|]
    Bin d Unsigned op a b -> [i|ubin #{reg d} #{op} #{reg a} #{reg b}|]
    StrBin d op a b  -> [i|strbin #{reg d} #{op} #{reg a} #{reg b}|]
    LoadStr d ix     -> [i|loadstr #{reg d} #{ix}|]
    LoadStatic d ix  -> [i|loadstatic #{reg d} #{ix}|]
    LoadFunAddr d l  -> [i|loadfun #{reg d} #{renderLabel l}|]
    Call d f xs      -> [i|call #{reg d} #{callee f xs}|]
    Alloc d n        -> [i|alloc #{reg d} #{n}|]
    AllocLinear d n  -> [i|alloc linear #{reg d} #{n}|]
    Free s n         -> [i|free #{reg s} #{n}|]
    WriteHeap d o s  -> [i|write #{reg d}[#{o}] #{reg s}|]
    ReadElement d w s k  -> [i|read #{width w} #{reg d} #{reg s}[#{reg k}]|]
    WriteElement w d k s -> [i|write #{width w} #{reg d}[#{reg k}] #{reg s}|]
    ReadHeap d s o   -> [i|read #{reg d} #{reg s}[#{o}]|]
    Host d f xs      -> [i|host #{foldMap ((<> " ") . reg) d}#{hostName f}(#{intercalate ", " (map reg xs)})|]

terminator :: Terminator Label -> String
terminator = \case
    Return r      -> [i|ret #{reg r}|]
    Jump l        -> [i|jump #{renderLabel l}|]
    Branch r t f  -> [i|branch #{reg r} #{renderLabel t} #{renderLabel f}|]
    TailCall f xs -> [i|tailcall #{callee f xs}|]
    Halt r        -> [i|halt #{reg r}|]
    Trap msg      -> [i|trap #{show msg}|]

callee :: Callee Label -> [R] -> String
callee f xs = [i|#{target}(#{intercalate ", " (map reg xs)})|]
    where
    target = case f of
        Direct l   -> renderLabel l
        Indirect r -> "*" <> reg r

reg :: R -> String
reg (R n) = 'r' : show n

width :: Width -> String
width = \case
    W8  -> "byte"
    W64 -> "word"

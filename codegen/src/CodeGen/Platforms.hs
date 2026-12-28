module CodeGen.Platforms ( darwinArm64
                         , linuxX86_64
                         , platforms
                         , thisPlatform
                         ) where

import CodeGen.Arm64.Target  (arm64)
import CodeGen.Platform      (Platform (..))
import CodeGen.X86_64.Target (x86_64)

import qualified CodeGen.Arm64.Emit as Arm64
import qualified CodeGen.X86_64.Emit as X86_64

import Data.List   (find)
import System.Info (arch, os)

platforms :: [Platform]
platforms = [linuxX86_64, darwinArm64]

-- | The one the compiler is running on, if there is one for it.
thisPlatform :: Maybe Platform
thisPlatform = find ((== os <> "-" <> arch') . platformName) platforms
    where
    arch' = if arch == "aarch64" then "arm64" else arch

-- | A program needs nothing but itself, unless it asks for libc.
linuxX86_64 :: Platform
linuxX86_64 =
    Platform { platformName         = "linux-x86_64"
             , platformTarget       = x86_64
             , platformAssembly     = X86_64.emitAssembly
             , platformRuntime      = ["Core.linux-x86_64.s"]
             , platformSymbolPrefix = ""
             , platformAssembler    = ["as"]
             , platformDefine       = \s n -> ["--defsym", s <> "=" <> show n]
             , platformCompiler     = ["cc", "-c", "-O2"]
             , platformLinker       = ["ld"]
             , platformLibcLinker   = ["cc", "-no-pie"]
             }

-- | Darwin's system calls aren't stable, so every program uses libc.
darwinArm64 :: Platform
darwinArm64 =
    Platform { platformName         = "darwin-arm64"
             , platformTarget       = arm64
             , platformAssembly     = Arm64.emitAssembly
             , platformRuntime      = ["runtime.c", "Core.c"]
             , platformSymbolPrefix = "_"
             , platformAssembler    = cc <> ["-c"]
             , platformDefine       = \_ _ -> []
             , platformCompiler     = cc <> ["-c", "-O2"]
             , platformLinker       = cc
             , platformLibcLinker   = cc
             }
    where
    cc = ["cc", "-arch", "arm64"]

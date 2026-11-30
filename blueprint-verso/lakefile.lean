import Lake
open Lake DSL

-- Verso's releases for the Lean version of VersoBlueprint's line, the same as that line's own pins;
-- listed here so that they are bumped together. `lean-toolchain` must match LeanBridge's, since
-- LeanBridge is part of this workspace.
require verso from git "https://github.com/leanprover/verso"@"v4.36.0"
require «verso-slides» from git "https://github.com/leanprover/verso-slides"@"v4.36.0"
require subverso from git "https://github.com/leanprover/subverso"@"verso-v4.36.0"
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"v4.36.0"

-- The declarations that the chapters link with `(lean := ...)`. Kept last so that its (and through
-- it, Mathlib's) pins of shared dependencies take precedence.
require LeanBridge from ".."

package LeanBridgeBlueprint where
  precompileModules := false
  leanOptions := #[⟨`experimental.module, true⟩]

@[default_target]
lean_lib LeanBridgeBlueprint where

lean_exe «blueprint-gen» where
  root := `LeanBridgeBlueprintMain

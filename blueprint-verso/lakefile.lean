import Lake
open Lake DSL

-- Verso's releases for the Lean version of VersoBlueprint's line, the same as that line's own pins;
-- listed here so that they are bumped together. `lean-toolchain` must match LeanBridge's, since
-- LeanBridge is part of this workspace.
require verso from git "https://github.com/leanprover/verso"@"v4.37.0-rc1"
require «verso-slides» from git "https://github.com/leanprover/verso-slides"@"v4.37.0-rc1"
require subverso from git "https://github.com/leanprover/subverso"@"verso-v4.37.0-rc1"
require VersoBlueprint from git "https://github.com/leanprover/verso-blueprint"@"v4.37.0"

-- The declarations that the chapters link with `(lean := ...)`. Kept last so that its (and through
-- it, Mathlib's) pins of shared dependencies take precedence.
require LeanBridge from ".."

package LeanBridgeBlueprint where
  precompileModules := false
  -- Since v4.37, VersoBlueprint requires a canonical project name in every module of the
  -- blueprint (its MIGRATION_v437.md, part A); `weak.` skips the modules that do not import it.
  leanOptions := #[⟨`experimental.module, true⟩,
    ⟨`weak.verso.blueprint.project, "LeanBridgeBlueprint"⟩]
  -- As in LeanBridge's lakefile.toml: the chapters are not modules but import Mathlib, which
  -- requires the module system; without this, Lake warns at each such import and each module's
  -- saved log repeats the warnings of everything it imports, once per import path.
  allowNonModules := true

@[default_target]
lean_lib LeanBridgeBlueprint where

lean_exe «blueprint-gen» where
  root := `LeanBridgeBlueprintMain

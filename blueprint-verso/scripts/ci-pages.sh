#!/usr/bin/env bash

set -euo pipefail

lake build LeanBridgeBlueprint
# Through Lake, as VersoBlueprint's `vbp build` does: Lake loads the native code of the precompiled
# packages (VersoBlueprint, MD4Lean), which `lake env lean --run` would interpret instead. Since
# VersoBlueprint v4.37 the generator checks every attached declaration, which takes about 4 minutes
# this way and over half an hour interpreted.
lake lean LeanBridgeBlueprintMain.lean -- --run LeanBridgeBlueprintMain.lean --output _out/site

test -f _out/site/html-multi/index.html
test -f _out/site/html-multi/-verso-data/blueprint-manifest.json
test -f _out/site/html-multi/-verso-data/blueprint-html-cache.json

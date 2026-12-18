#!/usr/bin/env bash
# Install Taminator: Python environment and Lean library.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$ROOT"
echo "== Python environment (.venv, with uv)"
export PATH="$HOME/.local/bin:$PATH"      # where uv's installer puts uv
command -v uv >/dev/null || { echo "uv not found: curl -LsSf https://astral.sh/uv/install.sh | sh"; exit 1; }
[ -d .venv ] || uv venv --seed --python 3.13 .venv     # uv downloads Python 3.13 if needed; --seed: pip
uv pip install -q --python .venv -r requirements.txt pytest
echo "== Lean library (lean/)"
command -v lake >/dev/null || { echo "lake not found: install Lean via elan (https://lean-lang.org)"; exit 1; }
(cd lean && lake exe cache get && lake build)   # prebuilt Mathlib oleans, then Taminator
echo "Done. Try: bin/taminator gen examples/Tutorial.spthy"

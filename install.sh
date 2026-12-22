#!/usr/bin/env bash
# Install ai-proof-navigator for Claude Code.
#   ./install.sh            link this skill into ~/.claude/skills and run the self test
#   ./install.sh --lsp      also register lean-lsp-mcp (user scope; needs uv)
# The lean4 plugin (cameronfreer/lean4-skills) is installed from inside Claude Code:
#   /plugin marketplace add cameronfreer/lean4-skills
#   /plugin install lean4
set -euo pipefail
HERE="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
DEST="${HOME}/.claude/skills/ai-proof-navigator"

command -v lake >/dev/null || { echo "lake not found: install elan first (https://github.com/leanprover/elan)"; exit 1; }
command -v python3 >/dev/null || { echo "python3 not found"; exit 1; }

mkdir -p "${HOME}/.claude/skills"
if [ -e "$DEST" ] && [ ! -L "$DEST" ]; then
  echo "$DEST exists and is not a symlink; refusing to overwrite"; exit 1
fi
ln -sfn "$HERE" "$DEST"
echo "linked $DEST -> $HERE"

echo "running self test (no network, ~30 s)..."
python3 "$HERE/tests/selftest.py" || { echo "self test failed"; exit 1; }

if [ "${1:-}" = "--lsp" ]; then
  command -v uvx >/dev/null || { echo "uvx not found: install uv first"; exit 1; }
  claude mcp add --transport stdio --scope user lean-lsp -- uvx lean-lsp-mcp
  echo "registered lean-lsp-mcp (user scope). Run 'lake build' in each Lean project before first use."
fi

cat <<'EOF'

Done. Optional next steps inside Claude Code:
  /plugin marketplace add cameronfreer/lean4-skills
  /plugin install lean4
Then, in a Lean project, ask Claude to "use ai-proof-navigator to prove <theorem>".
EOF

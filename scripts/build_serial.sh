#!/bin/bash
# Build the import closure of LRSpectrumFull.Sext7.Final7b one module at a time, in dependency order.
# Resumable: finished modules are recorded in out/done.txt. Run `lake exe cache get` in lean/ first.
# Do not run a bare `lake build`: Lake would start many Lean processes of several GB each.
# usage: scripts/build_serial.sh [module-list]      (default: lean/modules.txt)
set -u
ROOT="$(cd "$(dirname "$0")/.." && pwd)"
LIST="${1:-$ROOT/lean/modules.txt}"
case "$LIST" in /*) ;; *) LIST="$PWD/$LIST" ;; esac
mkdir -p "$ROOT/out"
touch "$ROOT/out/done.txt"
cd "$ROOT/lean" || exit 1
n=0; total=$(wc -l < "$LIST" | tr -d ' ')
while read -r M; do
  n=$((n+1))
  grep -qxF "$M" "$ROOT/out/done.txt" && continue
  echo "[$n/$total] $M"
  if ! lake build "$M" < /dev/null > "$ROOT/out/last.log" 2>&1; then
    cat "$ROOT/out/last.log"; echo "BUILD FAIL $M"; exit 1
  fi
  case "$M" in *.Sext7.Final7b) cp "$ROOT/out/last.log" "$ROOT/out/Final7b.log"; grep "depends on axioms" "$ROOT/out/Final7b.log" ;; esac
  echo "$M" >> "$ROOT/out/done.txt"
done < "$LIST"
echo "BUILD PASS"

#!/bin/sh
# Usage: run-lean.sh <out-file> <section> [count] [<section> [count] ...] given as pairs "SEC:COUNT"
# Runs Diff.lean once per SEC:COUNT pair, appending to the output file.
D="$(cd "$(dirname "$0")" && pwd)"
OUT="$1"
shift
cd /Users/junaid/Documents/personal/git/simplex-worktrees/lean-two-phase || exit 1
: > "$OUT"
: > "$OUT.err"
for pair in "$@"; do
  sec="${pair%%:*}"
  cnt="${pair##*:}"
  nix develop -c lake env lean --run "$D/Diff.lean" "$sec" "$cnt" >> "$OUT" 2>> "$OUT.err"
done

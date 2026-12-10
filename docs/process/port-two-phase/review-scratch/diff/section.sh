#!/bin/sh
# Usage: section.sh <work-dir> <results-dir> <name> <lean SEC:COUNT> <haskell driver expression>
# Runs one section on both sides, compares the two outputs byte for byte, and
# writes <results-dir>/<name>.txt with the verdict, line count, SHA-256 and a
# few statistics. Identical outputs are deleted; differing ones are kept.
D="$(cd "$(dirname "$0")" && pwd)"
W="$1"; R="$2"; NAME="$3"; PAIR="$4"; EXPR="$5"
mkdir -p "$W" "$R"
HS="$W/$NAME.hs.out"; LN="$W/$NAME.lean.out"
"$D/run-hs.sh" "$HS" "$EXPR" &
"$D/run-lean.sh" "$LN" "$PAIR" &
wait
{
  echo "section: $NAME"
  echo "haskell driver: $EXPR"
  echo "lean driver: $PAIR"
  echo "haskell lines: $(wc -l < "$HS" | tr -d ' ')"
  echo "lean lines: $(wc -l < "$LN" | tr -d ' ')"
  echo "haskell sha256: $(shasum -a 256 < "$HS" | cut -d' ' -f1)"
  echo "lean sha256: $(shasum -a 256 < "$LN" | cut -d' ' -f1)"
  echo "haskell stderr lines (not nix, not warnings): $(grep -v -e 'fetching git input' -e 'eval-cache' "$HS.err" | grep -c -i -e error -e exception)"
  echo "lean stderr lines (not nix): $(grep -v -e 'fetching git input' -e 'eval-cache' "$LN.err" | grep -c .)"
  if cmp -s "$HS" "$LN"; then echo "verdict: IDENTICAL"; else echo "verdict: DIFFERENT"; fi
  echo "infeasible (R<Nothing>): $(grep -c 'R<Nothing>' "$HS")"
  echo "feasible with artificial variables: $(grep -c 'A([0-9]' "$HS")"
  echo "lines with an unbounded objective: $(grep -c 'Unb' "$HS")"
  echo "lines with an optimum: $(grep -c 'Opt\[' "$HS")"
  echo "NONTERM: $(grep -c 'NONTERM' "$HS")"
  echo "EXC: $(grep -c 'EXC:' "$HS")"
  echo "SKIPDIV0: $(grep -c 'SKIPDIV0' "$HS")"
  echo "MONO-FAIL (lean): $(grep -c -e 'MONO-FAIL' -e 'EXC-BELOW-CAP' -e 'NO-FUEL-FOUND' "$LN")"
  echo "fuel needed (count k):"
  grep -o ' k=[0-9]*' "$HS" | sort | uniq -c | sort -t= -k2 -n | awk '{printf "  %s x%s\n", $2, $1}' | tr '\n' ' '
  echo
} > "$R/$NAME.txt"
if cmp -s "$HS" "$LN"; then rm -f "$HS" "$LN"; fi

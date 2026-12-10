#!/bin/sh
# Usage: all.sh <work-dir> [parallel jobs]
# Runs every section of jobs.txt; results go to results/<name>.txt next to this script.
D="$(cd "$(dirname "$0")" && pwd)"
W="$1"; P="${2:-4}"
tr '\n' '\0' < "$D/jobs.txt" | xargs -0 -n 1 -P "$P" sh -c 'IFS="|"; set -- $1; unset IFS; "'"$D"'/section.sh" "'"$W"'" "'"$D"'/results" "$1" "$2" "$3"' _

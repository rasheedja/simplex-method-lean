#!/bin/sh
# expect.sh: each commit's Linear/ against its parent's with the planned edit scripts applied; what is left is hand-written prose
S=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/scratch
AS=/Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/amendment-scratch
cd /Users/junaid/Documents/personal/git/simplex-worktrees/lean-followups/docs/process/followups/impl-review-lean
one() {
  rm -rf build/expect/$2; mkdir -p build/expect/$2
  rsync -a build/$1/Linear build/expect/$2/
  python3 $S/lean_c$3.py build/expect/$2 || echo "lean_c$3.py FAILED on $1"
  if [ $3 = 3 ]; then python3 $AS/lean_amend.py build/expect/$2 || echo "lean_amend.py FAILED"; fi
  diff -ru build/expect/$2/Linear build/$2/Linear > prose-$2.diff
  echo "== $2 against $1 + scripts: +$(grep -c '^+[^+]' prose-$2.diff) -$(grep -c '^-[^-]' prose-$2.diff); files: $(grep '^diff' prose-$2.diff | sed 's/.*Linear\/Simplex\///' | tr '\n' ' ')"
}
one b487869 4caa73c 1
one 4caa73c 6d0c04a 2
one 6d0c04a dae37f9 3

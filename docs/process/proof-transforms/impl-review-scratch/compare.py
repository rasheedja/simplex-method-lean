"""Reviewer's text comparison.

1. Every `def`/`structure`/`inductive` in the Lean blocks of plan.md: is it in
   the library word for word (whitespace-normalised, doc comments included)?
2. Every `theorem` statement in the Lean blocks of plan.md and
   plan-review-round1.md (cut at the end of the block entry): is it in
   impl-check/Statements.lean word for word (as an `example`), and is it in
   the library word for word (if not, it is one of the binder changes)?
Run from the worktree root: python3 docs/process/proof-transforms/impl-review-scratch/compare.py
"""
import re, sys, pathlib
root = pathlib.Path('.')
P = root / 'docs/process/proof-transforms'

def blocks(md):
    out, cur, on = [], [], False
    for line in md.read_text().splitlines():
        if line.strip().startswith('```'):
            if on:
                out.append('\n'.join(cur)); cur = []
            on = not on
            continue
        if on:
            cur.append(line)
    return out

def norm(s):
    return re.sub(r'\s+', ' ', s).strip()

def entries(block):
    """split a block into declarations (doc comment attached)."""
    parts, cur = [], []
    for line in block.splitlines():
        if line.strip() == '':
            if cur: parts.append('\n'.join(cur)); cur = []
        else:
            cur.append(line)
    if cur: parts.append('\n'.join(cur))
    return parts

lib = {f.name: f.read_text() for f in (root / 'Linear/Simplex/Proofs').glob('*.lean')}
libnorm = {k: norm(v) for k, v in lib.items()}
stm = norm((P / 'impl-check/Statements.lean').read_text())

def strip_doc(e):
    return re.sub(r'/--.*?-/\s*', '', e, flags=re.S)

ndef = nthm = 0
for md in ['plan.md', 'plan-review-round1.md']:
    for b in blocks(P / md):
        for e in entries(b):
            body = strip_doc(e)
            m = re.match(r'\s*(@\[simp\] )?(def|structure|inductive|theorem)\s+(\S+)', body)
            if not m: continue
            kind, name = m.group(2), m.group(3)
            if kind != 'theorem':
                ndef += 1
                where = [k for k, v in libnorm.items() if norm(e) in v]
                where_nodoc = [k for k, v in libnorm.items() if norm(body) in v]
                print(f'DEF  {name:38s} with doc: {where or "NO"}; without doc: {where_nodoc or "NO"}')
            else:
                nthm += 1
                st = norm(body)
                ex = norm(re.sub(r'^\s*(@\[simp\] )?theorem\s+\S+', 'example', body, count=1))
                in_lib = [k for k, v in libnorm.items() if st in v]
                in_stm = ex in stm
                flag = '' if in_lib else '   <-- not verbatim in library'
                flag2 = '' if in_stm else '   <-- not verbatim in Statements.lean'
                print(f'THM  {md[:11]:11s} {name:44s} lib:{"yes" if in_lib else "NO "} stm:{"yes" if in_stm else "NO "}{flag}{flag2}')
print(ndef, 'definitions,', nthm, 'theorem statements')

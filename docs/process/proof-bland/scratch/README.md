# Scratch for `proof/bland`

| File | What it is |
| --- | --- |
| `Bland.lean` | The whole proof of `simplexPivot_terminates`, kernel-checked: no `sorry`, no warning, standard axioms only. Imports `Linear.Simplex.Proofs.SimplexPivot` only. Ends with a statement check and four `#print axioms`. |
| `Sanity.lean` | Evaluation, not proof: traces the loop of `simplexPivot` on the classical cycling examples and on random degenerate dictionaries, and checks that no basis repeats. |
| `sanity-results.txt` | Output of `Sanity.lean --run … 2000`. Its first three lines are the `#eval`s at the end of the file. |
| `plan.md.in`, `gen_plan.py` | The source of `../plan.md`. The script copies every statement out of `Bland.lean` and fails if one is listed twice or not at all. |

There is no file of open lemmas: nothing is open.

## Building

From the root of the worktree, after `nix develop -c lake build`:

```sh
nix develop -c lake env lean docs/process/proof-bland/scratch/Bland.lean
nix develop -c lake env lean --run docs/process/proof-bland/scratch/Sanity.lean 2000
python3 docs/process/proof-bland/scratch/gen_plan.py
```

`Bland.lean` prints four lines, each ending in
`[propext, Classical.choice, Quot.sound]`, and nothing else.

It was checked on two bases: this worktree's (`proof/simplify-system`,
97e9b3a), and the stack tip (`proof/phase-one`, d0c1c82) with its import line
changed to `import Linear`, so against every library file merged so far.

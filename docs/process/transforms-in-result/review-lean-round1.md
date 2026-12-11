Reviewed commits: 2db4457 06263d9

# Implementation review, round 1: Lean change 4, `mirror/transforms-in-result`

For `review-brief-lean.md`. Branch on `24cdc5d`: `b047bcc` (records only),
`2db4457` (the mirror of Haskell `59b3d1a`), `06263d9` (the theorems about a
further objective).

## Verdict

| Commit | Verdict |
|---|---|
| `2db4457`, the mirror | **approve** |
| `06263d9`, the theorems | **approve** |
| Overall | **approve** |

No finding asks for a change to either commit. Each tree is the agreed
plan's, the six main theorems keep their statements, every regenerated
expected value is what Haskell `59b3d1a` prints, both commits build clean,
and the new theorems say what the documents say they say. Four notes are at
the end; none is a defect of a commit.

Everything ran on `git archive` exports under `review-scratch/impl-lean/`
(`review-scratch/NOTES.md` lists them). No git write, nothing built or edited
in a worktree. Both worktrees are at their heads with a clean status, and no
file in either is newer than the brief.

## 1. The trees are the plan's and nothing else

| Check | `2db4457` | `06263d9` |
|---|---|---|
| Against the tree I rebuilt from the final scripts in plan review round 2, outside `docs/process/transforms-in-result/` | identical but for one README line | identical but for the same line |
| That line | `59b3d1a` where the scratch had the placeholder `<H4>` | the same |
| Files changed outside the records directory | the twelve the plan names | `Linear.lean`, `Proofs/FurtherObjective.lean`, `Proofs/Sound.lean`, `README.md` |
| Added under the records directory | `lean-stage1-report.md`, `scratch/stage1/` | `AxiomsFurther.lean`, `axioms-further.out` (both planned), `lean-stage2-report.md`, `scratch/stage2/` |
| `<H4>` anywhere in `README.md` | no | no |

`lean_c4.py` and `new/FurtherObjective.lean` are unchanged since that round.
`b047bcc` adds eight record files and nothing else; each is byte for byte the
file of the orchestration directory. So N1 of round 2 is met: the directory
the first commit's README names exists at that commit.

## 2. `2db4457` is a faithful mirror of Haskell `59b3d1a`

- **The edit.** `SimplexResult` gains `transforms : List VarTransform` and
  `originalVars : Std.TreeSet Var`, in the Haskell's names and order.
  `twoPhaseSimplex` fills them at its two results with the values it already
  had. Its doc comment carries the Haskell's sentence on the condition. The
  Haskell commit's other source change, the order of an export list, has no
  Lean counterpart.
- **The behaviour.** The 157 guards with the two fields, made from recordings
  at `59b3d1a`, pass in the build. On 600 random systems recorded on my export
  of `59b3d1a`, Lean returns the Haskell's whole result: 0 errors, on both
  commits.
- **The Haskell commit** is on `origin/feat/transforms-in-result`, so the
  README's reference to it resolves.

## 3. Kernel-level inventory, axioms, banned words

**The six main theorems keep their statements.** Statement hashes of
`solve_sound`, `solve_correct`, `twoPhaseSimplexTotal_sound`,
`twoPhaseSimplexTotal_agrees`, `exists_fuel_twoPhaseSimplex_eq_ok` and
`twoPhaseSimplex_error` are equal on `b047bcc`, `2db4457` and `06263d9`. Under
each statement exactly two constants of `Linear.*` move, both in the first
commit: the constructor `SimplexResult.mk` and the value of `twoPhaseSimplex`.

**`2db4457` against its parent**: 0 removed, 2 added (the two projections),
24 changed. The listing is the plan's, line for line.

| Changed | Constants | Announced by the plan |
|---|---|---|
| Statements, `Proofs/Sound.lean` | `exists_reserved_twoPhaseSimplex_iff`, `twoPhaseSimplex_eq_ok_cases` | yes, with the diff |
| Statements, `SpecSanity.lean` | `not_sound_alwaysInfeasible`, `not_sound_alwaysUnbounded`, `not_sound_noResults`, `junkSolver_eq_some` | yes, line by line |
| Statements, `SpecTerminationSanity.lean` | `terminates_and_monotone_alwaysInfeasible`, `not_correct_alwaysInfeasible` | yes, line by line |
| The type | constructor `SimplexResult.mk` | yes |
| Values | `twoPhaseSimplex`, `SpecSanity.junkSolver`, `SpecTerminationSanity.toy`, `instReprSimplexResult.repr` | yes |
| Generated with the structure (11) | `SimplexResult.rec`, `.recOn`, `.casesOn`, `.noConfusion`, `.noConfusionType`, `._sizeOf_1`, `.mk._flat_ctor`, `.mk.inj`, `.mk.injEq`, `.mk.noConfusion`, `.mk.sizeOf_spec` | as "11 generated auxiliaries" |

No statement changed that the plan did not announce.

**`06263d9` against its parent**: 0 removed, 0 changed, 13 added, all
theorems of `Proofs/FurtherObjective.lean`. It changes no existing statement.

**Axioms and banned words.**

| Check | `2db4457` | `06263d9` |
|---|---|---|
| Axioms of every constant of `Linear.*` (`AllAxioms.lean`) | 1903 constants; only `propext`, `Classical.choice`, `Quot.sound` | 1916 constants; the same three |
| `proof-total/Axioms.lean` | prints the recorded `axioms.out` | the same |
| `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/`, `Linear.lean`, `Test/`, `Test.lean` | none | none |

The `.lean` files committed under the records directory have none of those
words either.

## 4. Spec files, sanity files, `Types.lean`

- `Spec.lean` and `SpecTermination.lean` are byte for byte the blobs of
  `24cdc5d` (`5251e48`, `18a80cd`) on all three commits.
- The two sanity files change in `2db4457` only. They have `, [], ∅⟩` 7 and
  5 times, and with that taken out again they equal the parent's files up to
  line breaks. They are byte for byte the files I walked line by line in plan
  review round 1. `06263d9` does not touch them.
- `Types.lean` is byte for byte the planned file.

## 5. Tests

| Check | Result |
|---|---|
| The five recording scripts on my export of Haskell `59b3d1a` | each prints exactly the committed `.out` file (`solver`, `functions`, `fuel`, `gaps`, `errors`); the six `.ghci` scripts are unchanged since `24cdc5d` |
| The two scripts of `port-algorithm`, which the README's "recorded again at the mirrored commit" also covers | print exactly the committed `util.out` and `step0.out` |
| Tests regenerated from my recordings with the committed generators | byte for byte the committed `Test/TwoPhase.lean` and `Test/Total.lean` |
| `gen_tests.py --check`, `gen_total_tests.py --check` | both pass on both commits: 317 blocks, 343 guards; 20 guards |
| Guard counts | 343, 77, 20; the two fields are in 137 and 20 expected values |
| The generator's mutation check | 302 guards that must fail, 302 errors from Lean, on both commits |
| Only `originalVars` changed, then only `transforms`, in every regenerated guard | 137 + 20 errors each time |

`06263d9` leaves `Test/` and the recorded files unchanged.

## 6. The new theorems

- **Statements as described.** The statement the README shows is the
  statement of `twoPhaseSimplex_further_optimal` in the file, verbatim.
  `_keys` and `_unbounded` have the shape of the fields `keys` and `unbounded`
  of `Sound`, for the problem `dm objs cs` that was solved, with the fuel of
  the further run free. The hypothesis is that every key of the objective is
  in `result.originalVars`, as both documents say.
- **Not vacuous.** A concrete instance, in `impl-lean/Instance.lean`, checked
  on `06263d9`:

  | Problem | Further objective | Concluded by the committed theorems |
  |---|---|---|
  | `x1 ≥ 2`, `x1 ≤ 5`, first objective `Max x1` | `Min x1` | a map `m` with `IsOptimal … (assignmentOf m)` and every key of `m` mentioned |
  | `x1`, `x2` free, `x1 + x2 ≤ 5`, `x1 − x2 ≤ 1`, first objective `Max x1` | `Min x1` | `IsUnbounded …` |

  The step from the hypotheses to the conclusions is proved in the ordinary
  way. That the hypotheses hold together for these inputs is one Boolean,
  evaluated with `native_decide`: `decide` does not reduce the solver, with
  or without `+kernel`. So each instance depends on one such axiom, in my
  scratch only.
- **What is not proved is said.** The module doc has the three bullets: the
  further run answering, the outcome being the one a call with both
  objectives reports, and anything for a variable outside
  `result.originalVars`. The README has the first two and the reason for the
  hypothesis.

## 7. README and module docs at each commit

- **`2db4457`.** The README names nothing that only the second commit adds:
  no `Proofs/FurtherObjective.lean`, no "A further objective", no
  `AxiomsFurther`. The guard shown is the guard `simple-1` of
  `Test/Total.lean`, verbatim. The second code block is `Test/Readme.lean`,
  verbatim, and the build compiles it. The doc comments are the texts
  reviewed in the plan rounds.
- **`06263d9`.** The subsection "A further objective" and the two
  "not proved" bullets are the reviewed texts. The two files of the records
  directory that the README names exist.
- **`axioms-further.out`** is byte for byte what `AxiomsFurther.lean` prints
  on my build of `06263d9`. Its last four lines name `propext`,
  `Classical.choice` and `Quot.sound` only.

## 8. Clean builds from exports

| Commit | `lake build` | `lake build Test` | Lean warnings |
|---|---|---|---|
| `b047bcc` (parent) | 64 jobs | 76 jobs | 0 |
| `2db4457` | 64 jobs | 76 jobs | 0 |
| `06263d9` | 66 jobs | 78 jobs | 0 |

Each in a directory with no `.lake` before the run. The one line of the logs
that contains "error" is nix's own, about its evaluation cache being busy
while I ran two shells at once.

## 9. Commit messages

| | `2db4457` | `06263d9` |
|---|---|---|
| Form | `feat: …`, three bullets | `feat: …`, three bullets |
| Accuracy | fields and sanity files; no main statement changed, two lemmas of `Proofs/Sound.lean` did; 137 and 20 guards from the Haskell at `59b3d1a`. All as measured | the soundness theorems and their file; `twoPhaseSimplex_transforms_originalVars`; the axioms record. All as measured |
| Trailers and tools | no trailer; no tool, model or assistant named | the same |

Author and committer are the owner on both.

## Notes

None asks for a change to a commit.

**A. The worktree has a build directory.** `lean-followups/.lake` holds the
implementor's build (last written 18:08, before this review's brief). Git
ignores it. I did not create or touch it; remove it if the worktree is to be
left without one.

**B. Each code commit also carries its stage report and scratch logs.** That
is how the earlier mirror commits were made (`dae37f9` carries its report and
logs). The two reports were written before the commits existed, so they say
"nothing is committed", call their scratch untracked and say `59b3d1a` is on
no remote branch. All three were true when written and are not now.

**C. One sentence of the new module doc is loose.** "How it is proved" says
the theorems of `Proofs/PhaseTwo.lean` and `Proofs/Preprocess.lean` apply to
the longer list as they are. The proofs reach the phase-two theorems through
two lemmas of `Proofs/Sound.lean` that restate them. The implementor noted
this. The sentence is true of what is used, and I would leave it. If the
owner wants it exact: "so the theorems of `Proofs/PhaseTwo.lean`, through the
two lemmas of `Proofs/Sound.lean` that restate them, and of
`Proofs/Preprocess.lean` apply to the longer list as they are".

**D. The mirror is tied to the hash `59b3d1a`.** The README, the first
commit's message and the recordings all name it. If the Haskell commit is
amended in review, those three have to be redone.

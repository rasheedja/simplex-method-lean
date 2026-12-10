Reviewed commit: f8ab57c

# Review, round 1: `proof/simplex-pivot`

**Verdict: approve.**

There is no must-fix and no should-fix finding. The two definitions are the
agreed ones, every agreed statement is present at least as strongly as agreed,
nothing is cheated, and both consumers go through with the library as it is.
The report is accurate on everything I checked.

Two findings, both about a sentence in a module doc:

| # | Severity | Finding |
|---|---|---|
| 1 | nit | `Feasible.lean` says the basic solution of the phase-one dictionary is "the feasible point the solver reports"; the solver reports no such point |
| 2 | nit | `SimplexPivot.lean` says every lemma "has a hypothesis"; two do not |

Evidence is in `docs/process/proof-simplex-pivot/review-scratch/`. Each file
runs with `nix develop -c lake env lean <file>` from the worktree root, and
gives no errors and no warnings:

| File | Contents | Output |
|---|---|---|
| `Statements.lean` | the two definitions; every agreed statement, with all binders explicit, closed by the library theorem; `#print axioms` for a sample of 16; my own walk over every constant of the four modules touched | the 16 lines and a two-line summary |
| `Consumers.lean` | phase one's verdict and phase two's two answers, from the hypotheses the brief gives | none |

Nothing tracked was edited and no git writes were made. The builds wrote only
to the git-ignored `.lake/`.

---

## What was checked

### 1. Definitions

`Statements.lean:25-42`, and read against Revision 2 items 1 and 2.

- `Dict.Feasible` is a structure with the parameters `(z : Var) (dict : Dict)`
  and exactly the two fields `wellFormed` and `constant_nonneg`, with the
  agreed types. It has no field saying `z` is basic: the empty dictionary is
  `Feasible z` (`:36`).
- `Dict.FeasiblePoint` is equal by `rfl` to the agreed term.
- The doc comment of `FeasiblePoint` carries the sentence Revision 2 item 2
  asks for (`Feasible.lean:103-105`).

### 2. Statements

`Statements.lean` has 25 examples. Each statement is written as the plan or
one of the two plan reviews writes it (`Dict.Feasible z d`, `Dict.Sat d' x`,
every binder explicit) and closed by the library theorem applied to the
hypotheses. All typecheck. None is missing, none is weakened, none has an
added hypothesis.

| Deliverable | Result |
|---|---|
| `mem_ratios` | as agreed |
| `ratioTest_eq_some` | as round 2 fixes it, with the tie-break as the second conjunct under the quantifier |
| `ratioTest_eq_none` | as agreed; `v` and `r` are implicit, and the plan's fully quantified form follows by one `fun` (`:78`) |
| `pivot_feasible`, `pivot_feasible_of_constant_eq_zero` | as round 2, note 1: no `l ≠ z`, and no `c ≠ 0` |
| `simplexPivot_step` | the four bullets of item 2 |
| `simplexPivot_some` | stronger than the plan's bullet: it gives the objective row, where the plan says "for `d'[z]? = some rowz'`"; the plan's form follows (`:110`) |
| `simplexPivot_none` | as agreed |
| `simplexPivot_optimal`, `simplexPivot_unbounded` | the statements of `plan.md:90-97` |
| `simplexPivot_error` | with `(hz : z ∈ d)`, as Revision 2 item 1. The hypothesis is needed: `simplexPivot 1 0 ∅` is the "impossible" error, by `rfl` (`:176`) |
| The five certificate lemmas | as round 1 point 6 and round 2 note 2: the two "is a feasible point" lemmas take `hf` only and conclude the point only |
| `le_div_iff_mul_le`, `div_nonneg_of_pos` | as agreed, in `MapLemmas.lean` before `signum` |
| `getElem?_eq_some_coeff_of_coeff_ne_zero` | as agreed, in `LinearExpr.lean` after `getElem?_eq_some_coeff` |
| `add_mul_nonneg_of_le_div`, `exists_nonneg_lt_add_mul` | as agreed, in the new files |

The whole-run objective-constant bullet of item 3 is absent, as Revision 2
item 7 decides. The report's deviations 1 to 10 are as described: renames of
helpers the plan does not name, two strengthenings, and two small additions
(`Dict.FeasiblePoint.sat`, `.nonneg`).

### 3. No cheating

- Whole-word `grep` for `sorry`, `axiom`, `native_decide`, `unsafe`,
  `partial`, `admit`, `implemented_by`, `extern`, `opaque`, `csimp` in
  `Linear/` and `Linear.lean`: no hits.
- The two new files contain no `attribute`, `instance`, `macro`, `notation`
  or `local` line. The only non-declaration commands are
  `set_option autoImplicit false`, `open Std` and `variable` lines.
- `git diff --stat proof/pivot...HEAD`, outside `docs/`: five files. The two
  new files; two import lines in `Linear.lean`; `MapLemmas.lean` gains one
  section with the two lemmas and one bullet in its contents list;
  `LinearExpr.lean` gains the one lemma. I read the two library diffs: nothing
  existing is changed. No solver, spec or test file is touched.
- `#print axioms` for 16 declarations of my choice (the two definitions, the
  ratio-test theorems, `pivot_feasible`, the step, the loop and packaged
  theorems, two certificate lemmas, two library additions): `propext`,
  `Classical.choice`, `Quot.sound` only.
- My own walk over every constant of `Feasible`, `SimplexPivot`, `MapLemmas`
  and `LinearExpr`, auxiliary ones included: 295 theorems and 24 other
  constants, none an `axiom`, `opaque` or unsafe, none depending on any other
  axiom. The count agrees with the report (46 + 249 theorems).
- `impl-check/Axioms.lean` re-run: output identical to `axioms.out`.
  `impl-check/Statements.lean` re-run: no output.
- `lake build` and `lake build Test`: both succeed, no warnings. No bare
  `simp` in either new file.

### 4. Usability for the phase branches

`Consumers.lean`. Both consumers compiled on the first attempt, and nothing of
this branch had to be unfolded.

**(a) Phase one.** Hypotheses: `d.Feasible z`; at every solution of `d`,
`x z = -(arts.map x).sum`; `z ∉ arts`.

| Proved | From | Line |
|---|---|---|
| "Unbounded" cannot happen | `simplexPivot_unbounded` at `bound := 0`, against "the objective is at most 0 at a feasible point" | 51 |
| The constant `c` of the result's objective row is at most 0, so the solver's "positive: impossible" branch is not reached | the basic solution is a feasible point with value `c` | 66 |
| `c < 0`: no feasible point of `d` has every artificial variable at 0 | the bound of `simplexPivot_optimal` | 66 |
| `c = 0`: the basic solution of `d'` is a feasible point of `d` with every artificial variable at 0 | `sum_map_eq_zero_iff_of_nonneg` on the feasible point | 66 |
| `c = 0`: every artificial variable basic in `d'` has a row with constant 0, so `removeBasic` does not throw | `Dict.extend_zero_of_getElem?_eq_some` | 66 |

`phaseOne_verdict` is 12 lines after one `obtain` on `simplexPivot_optimal`.
It also returns `d'.Feasible z`, which `removeArtificialBasics` starts from.

**(b) Phase two.** Hypotheses: `d.Feasible z`; at every solution of `d`,
`x z = evalLinear obj x`.

| Proved | From | Line |
|---|---|---|
| "Optimal": the basic solution of `d'` is a feasible point of `d`, no feasible point has a larger value of `obj`, and its value at a basic variable is the constant `displayResults` reads | `simplexPivot_optimal`, two rewrites with the hypothesis | 99 |
| "Unbounded" | `simplexPivot_unbounded`, one rewrite | 110 |
| No "impossible" error from the phase-two start | `simplexPivot_error` with `TreeMap.mem_insert_self` | 119 |

**What is missing or awkward.** Nothing in this branch. What the two sketches
take as hypotheses is what the phase branches have to supply, and none of it
belongs here:

- the two identities about `z` (they are about `createArtificialObjectiveRow`
  and `phase2ObjectiveRow`);
- that the start dictionaries are `Feasible`, which needs `Feasible` under
  `insert`, and after phase one under `erase` and the `withoutKeys` map. The
  orchestrator has put these in the phase plans;
- a feasible point of the dictionary from a feasible point of the caller's
  problem, padded with 0 at foreign variables, as the doc of `FeasiblePoint`
  says.

Two small things I noticed while writing the sketches, neither a finding:

- `simplexPivot_optimal` returns six facts. Each consumer uses three or four
  and drops the rest with `-` in the `obtain`. That reads well enough; I would
  not split the theorem.
- The side condition "the artificial variable is not `z`" comes up at every
  use of `FeasiblePoint.nonneg` on an artificial variable. Phase one will want
  `z ∉ arts` stated once.

### 5. Quality

- **Organisation.** Good. `Feasible.lean` imports `Proofs/Dict.lean` only and
  mentions neither `pivot` nor `simplexPivot`. `SimplexPivot.lean` never
  unfolds `simplexPivot`: the loop uses `simplexPivot_zero` and the four
  conditional equations of `Proofs/Fuel.lean`. `ratios` is unfolded in
  `mem_ratios` only, and `ratioTest` in the two theorems after it.
- **Docs.** Every definition and theorem has a doc comment that says what it
  is for; the module docs state the design decisions, including why `Feasible`
  has no objective row. Two sentences are inaccurate (findings 1 and 2).
- **Names.** `Std` style and consistent with the library. `ratioLt_irrefl` and
  `ratioLt_trans` are named after an order that is not a definition; their
  statements spell the expression out, and the doc comments say what it is.
- **`simp` attributes.** None, which is right for these files.
- **Robustness.** `rw`, `simp only` with explicit lists, named lemmas; `grind`
  ten times, each on `Rat` arithmetic from hypotheses in the context.
  `ratioLt_trans` and `mem_ratios` are written out by cases where my scratch
  proofs used `grind` and bare `simp`, which is the better choice for a
  library. Five `rename_i` after `split`, all in `mem_ratios` and the two
  ratio-test theorems. Each file compiles in about a second.

---

## Findings

### 1. nit: the solver does not report the basic solution of the phase-one dictionary

**Location.** `Feasible.lean:34-37`, the first design decision.

**Evidence.** The text says of the dictionary phase one returns: "phase two
inserts its objective row into it, and its basic solution is the feasible
point the solver reports". The solver reports the dictionary itself, as
`SimplexResult.feasibleSystem`, and no point: with no objectives there is no
point in the result at all, and with objectives the reported points are the
phase-two optima. `Spec.lean` claims nothing about the contents of
`feasibleSystem`. What the basic solution of that dictionary is for is the
existence claim `Sound.feasible`.

**Change.** Replace "and its basic solution is the feasible point the solver
reports" by "and its basic solution is the witness that the system is feasible
(`Sound.feasible`)".

### 2. nit: "each has a hypothesis" is not true of two lemmas

**Location.** `SimplexPivot.lean:78`.

**Evidence.** "No lemma here is `@[simp]`: each has a hypothesis and is used
by name." `ratioLt_irrefl` (`:106`) and `mem_ratios` (`:131`) have no
hypothesis. Leaving them without the attribute is right: the first is about
one fixed expression of the solver, and the second rewrites a membership into
an `∃` with six conjuncts.

**Change.** Read: "No lemma here is `@[simp]`: each is used by name.
`mem_ratios` and `ratioLt_irrefl` have no hypothesis, but the first rewrites
into an `∃` and the second is about one expression of the solver."

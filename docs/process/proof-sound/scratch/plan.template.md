# Plan: phase two, and the solver is sound

Branch `proof/sound`. It needs `proof/transforms` (c3f0752, underneath now)
and `proof/phase-one` underneath. Commits 1 and 2 of the staging need only
phase-one commit 576da6f (`PhaseOneDefs.lean` and the library additions);
commits 3 and 4 need the finished `Proofs/PhaseOne.lean`.

Every statement in this plan is proved in
`docs/process/proof-sound/scratch/All.lean` (about 2900 lines, of which 800
are this branch; no `sorry`, standard axioms only). The Lean blocks below are
copied from that file by `scratch/plan_gen.py`, each with its line number
there. **Where the plan text and `All.lean` differ, `All.lean` is right.**

## Intention

Prove the project's soundness theorem,

```lean
@stmt solve_sound
```

with no hypothesis and no new definition between a reader and it: its
statement mentions `Sound` and `solve` only, both of which exist.

Three parts:

1. **Phase two is sound** (`Proofs/PhaseTwo.lean`). Started on a feasible
   system that phase one returned, `optimizeFeasibleSystem` answers "optimal"
   and "unbounded" truthfully about the constraints, its only error is running
   out of fuel, and it answers whenever its one run of `simplexPivot` answers.
2. **The assembly** (`Proofs/Sound.lean`). `twoPhaseSimplex` is `preprocess`,
   phase one, phase two per objective, `postprocess`. Each of the six fields
   of `Sound` follows from the transforms theorems, phase one's theorems and
   part 1.
3. **Errors and termination** (`Proofs/Termination.lean`). Two results that
   come cheaply once parts 1 and 2 are there: the solver never reports an
   "impossible" error, with no assumption; and `Terminates solve` follows from
   one statement about `simplexPivot`, which Bland's rule should give and
   nobody has proved.

No algorithm, spec or test file is edited.

## What is used

### From phase one

Names as in `docs/process/proof-phase-one/plan.md` of the phase-one worktree,
with its Revision 2. The list is exact: `scratch/reliance.py` prints which
phase-one names each part of the scratch uses.

In the library since phase-one commit 576da6f:

- the definitions `NonnegSolution` and `FeasibleSystem.Represents`
  (`Proofs/PhaseOneDefs.lean`). Of `Represents`, the fields `feasible`,
  `coeff_objective_eq_zero`, `fresh`, `extend` and `restrict` are used;
  `artificial_not_mem` and `artificial_not_key` are not.
- `FeasibleSystem.Represents.exists_nonnegSolution` (`PhaseOneDefs.lean`).
- `Dict.sat_insert_iff`, `Dict.sat_erase_iff`,
  `DictValue.value_update_of_coeff_eq_zero` (`Proofs/Dict.lean`),
  `Dict.Feasible.insert_objective` (`Proofs/Feasible.lean`), `mem_ofList_iff`
  (`Proofs/MapLemmas.lean`).

From `Proofs/PhaseOne.lean`, which is not written yet:

```lean
@stmt findFeasibleSolutionReserving_none

@stmt findFeasibleSolutionReserving_some

@stmt findFeasibleSolutionReserving_error

@stmt exists_dict_findFeasibleSolutionReserving_ok
```

The first two are used by the assembly, the third by `twoPhaseSimplex_error`,
the fourth by `terminates_of_simplexPivot`. Nothing else of phase one is
used: no helper definition (`phaseOneStart`, `IsPhaseOneStart`, ...) and no
theorem about `runPhaseOne`.

`Proofs/PhaseTwo.lean` uses the first group only. I compiled its scratch
against the real phase-one library, not the scratch one
(`scratch/PhaseTwoOnPhaseOne.lean`, run in the phase-one worktree at bab42c3:
no error).

### From the transforms branch

`Proofs/Preprocess.lean`: `not_feasible_of_preprocess`, `feasible_decode`,
`postprocess_eq_optimal`, `isUnbounded_of_preprocess`, `length_of_preprocess`.
`Proofs/Nonneg.lean`: `FeasibleNonneg`, `IsOptimalNonneg`,
`IsUnboundedNonneg`, `FeasibleNonneg.exists_nonneg`,
`feasibleNonneg_of_nonneg`, `feasibleNonneg_of_nonneg_of_ne`,
`isOptimalNonneg_of_forall_nonneg`,
`isUnboundedNonneg_of_forall_exists_nonneg`. `Proofs/LinearExpr.lean`:
`holds_congr`, `noWorse_iff`, `beats_iff`.

### From the earlier branches

`simplexPivot_optimal`, `simplexPivot_unbounded`, `simplexPivot_error`
(`Proofs/SimplexPivot.lean`); `foldr_eq_add_evalLinear` and the `coeff_*` and
`evalLinear_*` lemmas (`Proofs/LinearExpr.lean`); the `bind`, `mapM` lemmas
of `Proofs/ExceptLemmas.lean`; `solve_eq_some_iff`, `solve_fuelMonotone`,
`findFeasibleSolutionReserving_eq_ok_of_le`,
`optimizeFeasibleSystem_eq_ok_of_le` (`Proofs/Fuel.lean`).

## Definitions

**None.** This branch adds no `def`, `structure` or `abbrev`.

In particular there is no `PhaseShape` and no `PhaseSpec`. Both were written
when the phase theorems did not exist, to say what the assembly would assume
about them. Now the theorems exist, the assembly cites them. What `PhaseSpec`
bundled is four short lemmas in `Sound.lean` ("The phases, in the terms of
the transformed problem"), each a phase theorem passed through a bridge lemma
of `Nonneg.lean`.

### Design decisions, all deliberate

- **Phase two speaks of `NonnegSolution`**, like phase one: "no worse than
  every solution that is non-negative at every variable", "solutions that are
  non-negative at every variable beat every bound". `PhaseTwo.lean` does not
  import `Nonneg.lean`, knows one objective at a time, and never mentions
  `Mentions`. The step to `IsOptimalNonneg objs cs obj`, which needs the list
  of all objectives, is in `Sound.lean`.
- **One hypothesis about the objective: its keys are reserved**,
  `hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved`. With `Represents.fresh` it
  says the objective mentions no slack variable, no artificial variable and
  not the objective variable. Without it the theorems are false: phase two
  will happily "optimise" an objective that mentions the objective variable
  (`scratch/Examples.lean`, case 6).
- **Maximise and minimise meet in two lemmas.** The solver maximises
  `signedObjective obj`, which is the objective or its negation.
  `evalLinear_signedObjective` says so with `isMax`; `noWorse_iff` and
  `beats_iff` of the transforms branch read `NoWorse` and `Beats` with `isMax`
  too. No other proof splits on the direction. `restoreSign` only touches the
  value the reported map holds at the objective variable, which no statement
  reads.
- **The reported map is read off the objective variable only.** It holds the
  objective value under the key `fs.objectiveVar`.
  `exists_displayResults_eq_optimal` says what the map is at every other
  variable, and "optimal" says the point is non-negative at every other
  variable. The assembly needs no more: the objective variable is not
  mentioned by the transformed problem, and `postprocess_eq_optimal` holds for
  every map.
- **The stale phase-one objective row needs no fact.** With artificial
  variables `fs.dict` still has a row under `fs.objectiveVar`.
  `phase2ObjectiveRow obj fs.dict` would substitute it only for a term of the
  objective at `fs.objectiveVar`, and there is none.
  `Dict.Feasible.insert_objective` does not care whether the row it inserts
  replaces one.
- **The reserved set is an `∃`, not a term.** `twoPhaseSimplex` reserves the
  keys of the transformed objectives and the fixed variables. The one lemma
  that unfolds `twoPhaseSimplex` gives "a set that holds every key of every
  transformed objective" and nothing else about it. No proof uses that the
  fixed variables are reserved.
- **Fixed before the fuel.** The reserved set, and the dictionaries of
  `exists_dict_optimizeFeasibleSystem_ok` and
  `exists_dict_findFeasibleSolutionReserving_ok`, are given before the fuel is
  chosen. Termination needs that: it picks the fuel last.
- **Zero objectives and several objectives need no case.** With no objective
  the list of pairs is empty and `mapM` answers `[]`. With several, each is
  optimised over the same feasible system by its own run; `Represents` is a
  fact about the system, so it serves every run. The list of all objectives
  enters once, in `isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok`: none of
  them mentions the objective variable.
- **The termination hypothesis is written out**, twice, and not named: one
  definition fewer to read before `Terminates solve`.

## Theorems

Section variables are implicit unless a statement binds them: `fuel : Nat`,
`fs : FeasibleSystem`, `reserved : TreeSet Var`, `cs : List PolyConstraint`,
`obj : ObjectiveFunction`, `d : Dict`, `z b : Var`; in the assembly also
`dm : VarDomainMap`, `objs tObjs : List ObjectiveFunction`,
`tCs : List PolyConstraint`, `ts : List VarTransform`,
`result : SimplexResult`.

The names of the theorems marked **main** are fixed. The others may be
renamed or reshaped by the implementor, who says so in the report.

### Part 0. One library lemma

`Proofs/LinearExpr.lean`, section "Folds and tests over the entries of an
expression", after `foldr_eq_add_evalLinear`:

```lean
@stmt foldr_induction
```

### Part 1. Phase two (`Proofs/PhaseTwo.lean`)

Imports `Proofs/PhaseOneDefs` and `Proofs/SimplexPivot`.

**1a. The sign-normalised objective.**

```lean
@stmt mem_signedObjective

@stmt evalLinear_signedObjective
```

**1b. The objective row.** `phase2ObjectiveRow obj d` is a `foldr` of
`substitute d` over the sign-normalised objective.

```lean
@stmt value_phase2ObjectiveRow_substitute

@stmt value_phase2ObjectiveRow

@stmt value_phase2ObjectiveRow_of_sat

@stmt coeff_phase2ObjectiveRow_eq_zero
```

These are the three facts the phase-one planner's consumer check assumed.
`coeff_phase2ObjectiveRow_eq_zero` is two of them in one statement.

**1c. The dictionary phase two starts on**, from `Represents`.

```lean
@stmt FeasibleSystem.Represents.objectiveVar_not_mem

@stmt FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow

@stmt FeasibleSystem.Represents.of_feasiblePoint_phase2

@stmt FeasibleSystem.Represents.exists_feasiblePoint_phase2
```

**1d. `displayResults`.**

```lean
@stmt exists_displayResults_eq_optimal
```

**1e. `optimizeFeasibleSystem`, taken apart.** It is one run of
`simplexPivot` and a `pure`.

```lean
@stmt optimizeFeasibleSystem_eq_ok_unbounded

@stmt optimizeFeasibleSystem_eq_ok_optimal

@stmt optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok

@stmt optimizeFeasibleSystem_eq_error
```

**1f. The main theorems.** All four are **main**.

```lean
@stmt optimizeFeasibleSystem_optimal

@stmt optimizeFeasibleSystem_unbounded

@stmt optimizeFeasibleSystem_error

@stmt exists_dict_optimizeFeasibleSystem_ok
```

Phase two has no `.impossible` site of its own. The three it can reach are
inside `simplexPivot` and `pivot`, and `simplexPivot_error` excludes them on
a feasible dictionary that has its objective row.

**1g. `optimizeAllObjectives`.** A `mapM` of `optimizeOne`, which is phase
two and `postprocess`.

```lean
@stmt optimizeOne_eq_ok

@stmt exists_of_mem_of_optimizeAllObjectives_eq_ok

@stmt map_objectiveFunction_of_optimizeAllObjectives_eq_ok

@stmt optimizeAllObjectives_eq_ok_of_forall

@stmt exists_of_optimizeAllObjectives_eq_error
```

### Part 2. The assembly (`Proofs/Sound.lean`)

Imports `Proofs/PhaseOne`, `Proofs/PhaseTwo`, `Proofs/Preprocess`.

**2a. `twoPhaseSimplex`, taken apart.** The only place where it is unfolded.

```lean
@stmt exists_reserved_twoPhaseSimplex_iff
```

**2b. The phases, in the terms of the transformed problem.**

```lean
@stmt not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none

@stmt FeasibleSystem.Represents.exists_feasibleNonneg

@stmt isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok

@stmt isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok
```

**2c. The fields of `Sound`, for `twoPhaseSimplex`.** The five
`twoPhaseSimplex_*` field theorems are **main**.

```lean
@stmt twoPhaseSimplex_eq_ok_cases

@stmt twoPhaseSimplex_infeasible

@stmt twoPhaseSimplex_feasible

@stmt twoPhaseSimplex_objectives

@stmt exists_of_mem_objectiveResults

@stmt twoPhaseSimplex_optimal

@stmt twoPhaseSimplex_unbounded
```

**2d. The theorem.** `solve_sound`, **main**, stated under "Intention". Each
field is one of 2c through `solve_eq_some_iff`.

### Part 3. Errors and termination (`Proofs/Termination.lean`)

Imports `Proofs/Sound`. All four are **main** except `exists_fuel_forall_mem`.

```lean
@stmt twoPhaseSimplex_error

@stmt exists_fuel_forall_mem

@stmt terminates_of_simplexPivot

@stmt solve_correct_of_simplexPivot
```

`twoPhaseSimplex_error` is `only_error_is_outOfFuel` of `Proofs/Fuel.lean`
without its hypothesis `Terminates solve`. It covers all nine `.impossible`
sites of the table in `docs/process/termination-spec/review-round1.md`, on
every run.

**What remains for `Terminates solve` after this branch** is the hypothesis
of `terminates_of_simplexPivot`, one statement about `simplexPivot` alone:

```lean
∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r
```

With it, `solve_correct_of_simplexPivot` gives `Correct solve`, and
`sound_totalByDoubling` of `SpecTerminationSanity.lean` gives `Sound` of a
total solver, the end result `SpecTermination.lean` names.

## The route

How each part goes in scratch. A different route is allowed if cleaner; say so
in the report.

**Part 1.**

- The value of the row: one step of the fold adds `c * d.extend x v` to the
  value of the accumulator, whether `v` is basic in `d` or not
  (`value_phase2ObjectiveRow_substitute`; `Dict.extend` is exactly "read a
  basic variable off its row, any other variable off `x`"). Then
  `foldr_eq_add_evalLinear` with `val := fun row => row.value x` and
  `g := d.extend x`. At a solution of the rows, `d.extend x` is `x` on the
  keys of the objective.
- The coefficients: `foldr_induction` with the invariant
  `coeff acc.varMapSum b = 0`. A step on a basic variable adds a multiple of
  a row that does not read `b`; a step on a non-basic variable `v` adds to
  the coefficient of `v`, and `v ≠ b` because `b` is basic or is not a key of
  the objective.
- `optimizeFeasibleSystem_optimal`: `simplexPivot_optimal` on the start
  dictionary gives the basic solution of the last dictionary as a feasible
  point of the start dictionary, with the bound. `of_feasiblePoint_phase2`
  carries the point to the constraints; `exists_feasiblePoint_phase2` carries
  a competitor to the dictionary. The reported map agrees with the basic
  solution off the fresh ids (`exists_displayResults_eq_optimal`), and
  `fresh` says the constraints and the objective look nowhere else.
- `optimizeFeasibleSystem_unbounded`: `simplexPivot_unbounded` gives a
  feasible point of the start dictionary above the bound. It may be negative
  at the objective variable; set it to 0 there, which `fresh` allows.

**Part 2.**

- `exists_reserved_twoPhaseSimplex_iff`: give the reserved set explicitly,
  written as the solver writes it, then
  `unfold twoPhaseSimplex; dsimp only; rw [hpre]; dsimp only` and take the two
  binds apart with `bind_eq_ok` and `bind_eq_error`.
- The four lemmas of 2b are one bridge lemma of `Nonneg.lean` each. For
  "optimal", `fresh` gives `¬ Mentions objs cs fs.objectiveVar`, which
  `feasibleNonneg_of_nonneg_of_ne` asks for.
- `twoPhaseSimplex_eq_ok_cases` names the results of `preprocess`, applies 2a
  and replaces "phase one answered `some fs`" by `fs.Represents reserved tCs`.
  `exists_of_mem_objectiveResults` adds the objective pair and the outcome of
  phase two for one result. After these two no field proof is longer than
  eight lines.

**Part 3.**

- `twoPhaseSimplex_error`: the error half of 2a; an error of phase one is
  `findFeasibleSolutionReserving_error`, an error of the `mapM` is an error
  of phase two for one pair.
- `terminates_of_simplexPivot`: phase one answers with some fuel
  (`exists_dict_findFeasibleSolutionReserving_ok`). If it says "infeasible",
  done. Otherwise each objective pair answers with its own fuel
  (`exists_dict_optimizeFeasibleSystem_ok`); `exists_fuel_forall_mem` gives
  one fuel for all pairs; the larger of the two fuels serves both phases, by
  the `_eq_ok_of_le` lemmas of `Proofs/Fuel.lean`.

**Things the scratch work ran into.**

- **The `whnf` timeout** the transforms planner met when unfolding
  `twoPhaseSimplex` does not occur if the reserved set is given as a term and
  not left for Lean to find. Write it as the solver does, anonymous `fun`
  with its two alternatives included; the proof then closes with
  `bind_eq_ok.mpr ⟨_, hfs, rfl⟩`, and nothing is rewritten inside the set.
  The whole scratch file compiles in under three seconds.
- `foldr_eq_add_evalLinear` cannot be used with `rw`: its left side is `val`
  applied to the fold, with `val` a variable. Instantiate it with `have`,
  giving all five explicit arguments, and finish with `simpa only`.
- `substitute` writes `insertWith (fun new old => new + old)`; the library
  lemmas are about `insertWith (· + ·)`. They are the same term:
  `rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl]`.
- `optimizeOne` matches on its pair. Take the pair apart with `obtain` before
  `unfold`, and `dsimp only` to reduce `(obj, tObj).2`.
- `postprocess vars ts .unbounded = .optimal m` and
  `postprocess vars ts (.optimal m₀) = .unbounded` are closed by `cases`.
- `foldr_induction` needs the type of the accumulator in the invariant:
  `(fun acc : DictValue => coeff acc.varMapSum b = 0)`.

## Staging

Four commits, in order. Estimates are library lines.

| # | Commit | Files | Scratch | Lines | Needs, beyond the earlier commits |
|---|---|---|---|---|---|
| 1 | The objective row and the start dictionary: Part 0, 1a to 1d | `LinearExpr.lean` (one lemma), `PhaseTwo.lean`, `Linear.lean` | `PhaseTwo.lean.in:1-238` | 350 | phase one's first group under "What is used"; `foldr_eq_add_evalLinear` |
| 2 | Phase two's answers: 1e to 1g | `PhaseTwo.lean` | `PhaseTwo.lean.in:240-469` | 300 | `simplexPivot_optimal`, `_unbounded`, `_error`; `holds_congr`, `noWorse_iff`, `beats_iff`; the `mapM` lemmas |
| 3 | The assembly: Part 2 | `Sound.lean`, `Linear.lean` | `Sound.lean.in` | 330 | `findFeasibleSolutionReserving_none`, `_some`; `Represents.exists_nonnegSolution`; the transforms theorems under "What is used"; of commit 2: `optimizeFeasibleSystem_optimal`, `_unbounded`, `exists_of_mem_of_optimizeAllObjectives_eq_ok`, `map_objectiveFunction_of_optimizeAllObjectives_eq_ok` |
| 4 | Errors and termination: Part 3, and the checks | `Termination.lean`, `Linear.lean` | `Termination.lean.in` | 130 | `findFeasibleSolutionReserving_error`, `exists_dict_findFeasibleSolutionReserving_ok`; of commit 2: `optimizeFeasibleSystem_error`, `exists_dict_optimizeFeasibleSystem_ok`, `optimizeAllObjectives_eq_ok_of_forall`, `exists_of_optimizeAllObjectives_eq_error`; of commit 3: `exists_reserved_twoPhaseSimplex_iff`, `solve_sound`; the `_eq_ok_of_le` lemmas |

- Commits 1 and 2 can be written as soon as the branch has phase-one commit
  576da6f and the transforms branch underneath. They do not wait for
  `PhaseOne.lean`.
- Commits 3 and 4 need `Proofs/PhaseOne.lean` with the four statements under
  "What is used", in those forms. If phase one lands one of them in another
  form, stop and report.
- One implementor can do all four; no commit is over about 350 lines.

## Shared files

- `Proofs/LinearExpr.lean`: one lemma, `foldr_induction`, directly after
  `foldr_eq_add_evalLinear`. The "Contents" bullet for that section already
  names `foldr`; no new bullet. Phase one does not edit this file, and the
  transforms branch is underneath.
- `Linear.lean`: three import lines, `PhaseTwo`, `Sound`, `Termination`, after
  the phase-one lines.
- `Proofs/Fuel.lean` is not edited. The module doc of `Termination.lean` says
  that `twoPhaseSimplex_error` is `only_error_is_outOfFuel` without its
  hypothesis.
- No other existing file is edited: not `Nonneg.lean`, `Preprocess.lean`,
  `PhaseOneDefs.lean` or any phase-one file. A lemma that seems to be missing
  from one of them goes into the new file that needs it, and into the report.

## Rules

As on the other proof branches: Lean 4.36.0, core and `Std` only; no `sorry`,
`axiom`, `native_decide`, `unsafe`, `partial`; `#print axioms` of every
theorem shows at most `propext`, `Classical.choice`, `Quot.sound`; no
warnings; `set_option autoImplicit false` in every new file; a module doc per
file in the style of `Proofs/SimplexPivot.lean` (what the file proves, the
main theorems, how the proofs are organised, conventions) and a doc comment on
every theorem saying what it is for; `simp only [...]` and named lemmas, no
bare `simp`, `simp_all` or `simpa` without `only`; `Rat` arithmetic by
`grind` or a named `Rat.*` lemma; no unfolding of `evalLinear`, `Dict.Sat`,
`Dict.Feasible`, `Represents` or a `Util` stand-in outside the lemmas that
are about them. `twoPhaseSimplex` is unfolded in one lemma,
`optimizeFeasibleSystem` in the four of 1e, `optimizeAllObjectives` and
`optimizeOne` in the five of 1g, `phase2ObjectiveRow` and `substitute` in the
three of 1b that are about the fold.

No definition is added. Statements may be adjusted in form but not weakened;
every adjustment and its reason goes in the report. The scratch is in scratch
style: 11 bare `simp` or `simp_all` calls in the phase-two part, none in the
other two.

## Out of scope

Bland's rule and `Terminates solve` without a hypothesis. A total solver
(`totalByDoubling solve ..`) and its `Sound`: one line once `Terminates solve`
is proved. Any change to `Spec.lean`, `SpecTermination.lean`, the solver or
the tests. The value the reported map holds at the objective variable. The
contents of `result.feasibleSystem` beyond `none`/`some`, which `Sound` does
not speak of.

## Verification and report

Clean-directory `nix develop -c lake build` and `lake build Test`, no errors
or warnings; whole-word grep for the banned words in `Linear/`;
`#print axioms` for every new theorem in `docs/process/proof-sound/axioms.out`
with the completeness check of
`docs/process/proof-transforms/impl-check/Axioms.lean`; a statements check in
the manner of `docs/process/proof-transforms/impl-check/Statements.lean`, for
every theorem marked **main**.

Report (`docs/process/proof-sound/report.md`): every theorem with its final
statement; deviations; what was hard; build results. No git writes.

## What is proved in scratch

Everything above. From the worktree root:

    python3 docs/process/proof-sound/scratch/make_prelude.py
    python3 docs/process/proof-sound/scratch/assemble.py
    nix develop -c lake env lean docs/process/proof-sound/scratch/All.lean

`All.lean` is six parts joined, because scratch files cannot import one
another:

| Part | Lines | Contents |
|---|---|---|
| `Prelude.lean.in` | 1971 | phase one as its planner proved it: `scratch/All.lean` of the phase-one worktree at 576da6f, without its Part 6, with the field renamed as in the library and seven theorem names primed. Generated by `make_prelude.py`; not this branch's work |
| `PhaseOneLib.lean.in` | 105 | the four phase-one statements under "What is used", under their library names, proved from the prelude and `Proofs/SimplifySystem.lean` |
| `PhaseTwo.lean.in` | 469 | Parts 0 and 1 |
| `Sound.lean.in` | 249 | Part 2 |
| `Termination.lean.in` | 84 | Part 3 |
| `Axioms.lean.in` | 17 | eight `#print axioms` lines |

Expected output (`scratch/All.out`): eight lines, all
`[propext, Classical.choice, Quot.sound]`, for `solve_sound`,
`terminates_of_simplexPivot`, `solve_correct_of_simplexPivot`,
`optimizeFeasibleSystem_optimal`, `optimizeFeasibleSystem_unbounded`,
`optimizeFeasibleSystem_error`, `exists_dict_optimizeFeasibleSystem_ok` and
`twoPhaseSimplex_error`.

So `solve_sound` is proved outright in scratch, on phase one as its planner
proved it. What the scratch does not show is that the phase-one library, when
finished, states its four theorems as assumed here; that is the stop condition
under "Staging".

Other scratch files:

- `PhaseTwoOnPhaseOne.lean`: the phase-two part against the real phase-one
  library (see "What is used").
- `Examples.lean`, `Examples.out`: the solver evaluated on the cases named in
  the brief (no objective; a maximisation and a minimisation over one system;
  a variable only an objective mentions; a fixed variable; the raw answer of
  phase two with the objective variable in it).
- `reliance.py`: which phase-one names each part uses.
- `plan.template.md`, `plan_gen.py`: this plan is generated; the generator
  ends a statement at the first `:=` outside every bracket and checks that
  every theorem of the three new parts is in the plan.

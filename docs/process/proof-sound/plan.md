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
/-- **The solver is sound.** With any amount of fuel, every answer of `solve` is true. -/
theorem solve_sound (fuel : Nat) : Sound (solve fuel)
-- scratch/All.lean:2785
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
/-- **"Infeasible" is true.** -/
theorem findFeasibleSolutionReserving_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (y : Assignment) :
    ¬ NonnegSolution cs y
-- scratch/All.lean:1994

/-- **"Feasible" comes with a represented system.** -/
theorem findFeasibleSolutionReserving_some {fs : FeasibleSystem}
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok (some fs)) :
    fs.Represents reserved cs
-- scratch/All.lean:2000

/-- **The only error of phase one is running out of fuel.** -/
theorem findFeasibleSolutionReserving_error {err : SolverError}
    (h : findFeasibleSolutionReserving fuel reserved cs = .error err) : err = .outOfFuel
-- scratch/All.lean:2006

/-- Phase-one plan, Revision 2 item 3. Phase one answers with every fuel with which its one
run of `simplexPivot` answers. The dictionary of that run is feasible, has its objective row,
and is fixed by the problem before the fuel is chosen. -/
theorem exists_dict_findFeasibleSolutionReserving_ok (reserved : TreeSet Var)
    (cs : List PolyConstraint) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, findFeasibleSolutionReserving fuel reserved cs = .ok o
-- scratch/All.lean:2045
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
/-- A `foldr` over an expression keeps every invariant that each step keeps. The step is given
the entry it handles, so the invariant may depend on which variables the expression has. The
companion of `foldr_eq_add_evalLinear` for a property that is not a sum. -/
theorem foldr_induction {σ : Type u} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ)
    (init : σ) (P : σ → Prop) (h0 : P init)
    (hstep : ∀ v c acc, expr[v]? = some c → P acc → P (step v c acc)) :
    P (expr.foldr step init)
-- scratch/All.lean:2094
```

### Part 1. Phase two (`Proofs/PhaseTwo.lean`)

Imports `Proofs/PhaseOneDefs` and `Proofs/SimplexPivot`.

**1a. The sign-normalised objective.**

```lean
/-- The sign-normalised objective has the keys of the objective. -/
theorem mem_signedObjective (obj : ObjectiveFunction) (v : Var) :
    v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ v ∈ obj.objective
-- scratch/All.lean:2115

/-- Its value: the objective's for a maximisation, minus the objective's for a minimisation.
So maximising it is optimising the objective in its own direction. -/
theorem evalLinear_signedObjective (obj : ObjectiveFunction) (x : Assignment) :
    evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
      = if isMax obj then obj.value x else -obj.value x
-- scratch/All.lean:2124
```

**1b. The objective row.** `phase2ObjectiveRow obj d` is a `foldr` of
`substitute d` over the sign-normalised objective.

```lean
/-- One step of the fold: the value of the row grows by the term's coefficient times the value
of its variable, read through the dictionary. -/
theorem value_phase2ObjectiveRow_substitute (d : Dict) (x : Assignment) (v : Var)
    (c : SimplexNum) (acc : DictValue) :
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d v c acc).value x
      = acc.value x + c * d.extend x v
-- scratch/All.lean:2142

/-- **The value of the phase-two objective row** at any assignment: the sign-normalised
objective, with every basic variable read off its row. No hypothesis. -/
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (x : Assignment) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) (d.extend x)
-- scratch/All.lean:2159

/-- **At a solution of the other rows the row has the objective's value.** The objective must
not have `z` as a key: the row of `z` in `d`, if there is one, is not among the equations `x`
solves. -/
theorem value_phase2ObjectiveRow_of_sat (obj : ObjectiveFunction) (hz : z ∉ obj.objective)
    {x : Assignment} (hs : Dict.Sat (d.erase z) x) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
-- scratch/All.lean:2171

/-- **The row does not read `b`** when no row of the dictionary reads `b` and `b` is basic or
is not a key of the objective. Both uses: `b` basic in a well-formed dictionary, and `b` the
objective variable. -/
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ b ∉ obj.objective) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0
-- scratch/All.lean:2187
```

These are the three facts the phase-one planner's consumer check assumed.
`coeff_phase2ObjectiveRow_eq_zero` is two of them in one statement.

**1c. The dictionary phase two starts on**, from `Represents`.

```lean
/-- An objective whose keys are reserved does not have the objective variable as a key. -/
theorem FeasibleSystem.Represents.objectiveVar_not_mem (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) : fs.objectiveVar ∉ obj.objective
-- scratch/All.lean:2221

/-- **The dictionary phase two starts on is feasible.** It has its objective row, by
`TreeMap.mem_insert_self`. -/
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs) (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) :
    Dict.Feasible fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
-- scratch/All.lean:2227

/-- **From the dictionary to the problem.** A feasible point of the dictionary phase two starts
on satisfies the constraints, and its objective variable holds the value of the sign-normalised
objective. -/
theorem FeasibleSystem.Represents.of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {x : Assignment}
    (hx : Dict.FeasiblePoint fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x) :
    (∀ c ∈ cs, c.Holds x) ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
-- scratch/All.lean:2241

/-- **From the problem to the dictionary.** Every solution of the problem is, off the fresh
ids, a feasible point of the dictionary phase two starts on, whose objective variable holds the
value of the sign-normalised objective at the solution. -/
theorem FeasibleSystem.Represents.exists_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {y : Assignment} (hy : NonnegSolution cs y) :
    ∃ x, Dict.FeasiblePoint fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) y
-- scratch/All.lean:2255
```

**1d. `displayResults`.**

```lean
/-- **What `displayResults` reports**, read as an assignment off the objective variable: 0 at
a slack or artificial variable, the basic solution elsewhere. At the objective variable the
map holds the objective value with its sign restored; no statement needs it. -/
theorem exists_displayResults_eq_optimal (obj : ObjectiveFunction) (slack art : List Var)
    (z : Var) (d : Dict) :
    ∃ m, optimizeFeasibleSystem.displayResults obj slack art z d = .optimal m ∧
      ∀ v, v ≠ z →
        assignmentOf m v = if v ∈ slack ∨ v ∈ art then 0 else d.extend (fun _ => 0) v
-- scratch/All.lean:2295
```

**1e. `optimizeFeasibleSystem`, taken apart.** It is one run of
`simplexPivot` and a `pure`.

```lean
/-- "Unbounded" is the answer `none` of the one run of `simplexPivot`. -/
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .ok none
-- scratch/All.lean:2323

/-- "Optimal" is the answer `some d'` of the one run of `simplexPivot`, displayed. -/
theorem optimizeFeasibleSystem_eq_ok_optimal {m : VarLitMap} :
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) ↔
      ∃ d', simplexPivot fuel fs.objectiveVar
          (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
          = .ok (some d') ∧
        optimizeFeasibleSystem.displayResults obj fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m
-- scratch/All.lean:2340

/-- Phase two answers whenever its one run of `simplexPivot` answers: it adds no failure. -/
theorem optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok {r : Option Dict}
    (h : simplexPivot fuel fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
      = .ok r) :
    ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o
-- scratch/All.lean:2359

/-- An error of phase two is the error of its one run of `simplexPivot`. Phase two has no
`.impossible` site of its own. -/
theorem optimizeFeasibleSystem_eq_error {err : SolverError} :
    optimizeFeasibleSystem fuel obj fs = .error err ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .error err
-- scratch/All.lean:2372
```

**1f. The main theorems.** All four are **main**.

```lean
/-- **"Optimal" is true.** The reported map, read as an assignment, satisfies the constraints,
is non-negative at every variable but the objective variable, and is no worse for the objective
than every solution of the problem. -/
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y
-- scratch/All.lean:2399

/-- **"Unbounded" is true.** Solutions of the problem beat every bound. -/
theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound
-- scratch/All.lean:2434

/-- **The only error of phase two is running out of fuel.** -/
theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel
-- scratch/All.lean:2459

/-- **The form termination needs.** Phase two answers with every fuel with which its one run
of `simplexPivot` answers. The dictionary of that run is feasible, has its objective row, and
is fixed by the feasible system and the objective before the fuel is chosen. -/
theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o
-- scratch/All.lean:2468
```

Phase two has no `.impossible` site of its own. The three it can reach are
inside `simplexPivot` and `pivot`, and `simplexPivot_error` excludes them on
a feasible dictionary that has its objective row.

**1g. `optimizeAllObjectives`.** A `mapM` of `optimizeOne`, which is phase
two and `postprocess`.

```lean
/-- One result, traced back: the original objective of the pair, and the outcome of phase two
for the transformed objective, postprocessed. -/
theorem optimizeOne_eq_ok {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult} :
    optimizeAllObjectives.optimizeOne fuel vars ts fs pair = .ok r ↔
      ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
        r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome }
-- scratch/All.lean:2487

/-- Every result of a successful run comes from one of the pairs. -/
theorem exists_of_mem_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) {r : ObjectiveResult}
    (hr : r ∈ rs) :
    ∃ pair ∈ pairs, ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome }
-- scratch/All.lean:2503

/-- The results of a successful run carry the original objectives of the pairs, in order. -/
theorem map_objectiveFunction_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) :
    rs.map (·.objectiveFunction) = pairs.map Prod.fst
-- scratch/All.lean:2513

/-- The run answers when phase two answers for every pair, all with the same fuel. -/
theorem optimizeAllObjectives_eq_ok_of_forall
    (h : ∀ pair ∈ pairs, ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o) :
    ∃ rs, optimizeAllObjectives fuel vars ts fs pairs = .ok rs
-- scratch/All.lean:2523

/-- An error of the run is the error of phase two for one of the pairs. -/
theorem exists_of_optimizeAllObjectives_eq_error {err : SolverError}
    (h : optimizeAllObjectives fuel vars ts fs pairs = .error err) :
    ∃ pair ∈ pairs, optimizeFeasibleSystem fuel pair.2 fs = .error err
-- scratch/All.lean:2532
```

### Part 2. The assembly (`Proofs/Sound.lean`)

Imports `Proofs/PhaseOne`, `Proofs/PhaseTwo`, `Proofs/Preprocess`.

**2a. `twoPhaseSimplex`, taken apart.** The only place where it is unfolded.

```lean
/-- **`twoPhaseSimplex`, taken apart.** With the three results of `preprocess` named, a run
answers in exactly two ways: phase one says "infeasible", or phase one gives a feasible system
and every objective pair is optimised over it. The set of reserved ids is fixed by the problem
before the fuel is chosen, and it holds every key of every transformed objective. A run fails
exactly when phase one fails or the optimisation of the objective pairs does. This is the only
place where `twoPhaseSimplex` is unfolded. -/
theorem exists_reserved_twoPhaseSimplex_iff
    (hpre : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    ∃ reserved : TreeSet Var, (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      (∀ (fuel : Nat) (result : SimplexResult),
        twoPhaseSimplex fuel dm objs cs = .ok result ↔
          (findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
            result = { feasibleSystem := none, objectiveResults := [] }) ∨
          ∃ fs rs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
            optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
            result = { feasibleSystem := some fs, objectiveResults := rs }) ∧
      ∀ (fuel : Nat) (err : SolverError),
        twoPhaseSimplex fuel dm objs cs = .error err ↔
          findFeasibleSolutionReserving fuel reserved tCs = .error err ∨
          ∃ fs, findFeasibleSolutionReserving fuel reserved tCs = .ok (some fs) ∧
            optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs)
              = .error err
-- scratch/All.lean:2568
```

**2b. The phases, in the terms of the transformed problem.**

```lean
/-- Phase one's "infeasible": the transformed problem has no feasible point, whatever the
objectives. -/
theorem not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (objs : List ObjectiveFunction)
    (y : Assignment) : ¬ FeasibleNonneg objs cs y
-- scratch/All.lean:2638

/-- Phase one's "feasible": the transformed problem has a feasible point, whatever the
objectives. -/
theorem FeasibleSystem.Represents.exists_feasibleNonneg (h : fs.Represents reserved cs)
    (objs : List ObjectiveFunction) : ∃ y, FeasibleNonneg objs cs y
-- scratch/All.lean:2646

/-- Phase two's "optimal": the reported point is optimal for the transformed problem. Every
objective of the list has to have reserved keys, so that none mentions the objective variable,
at which the reported point may be negative. -/
theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hres : ∀ o ∈ objs, ∀ v, v ∈ o.objective → v ∈ reserved) (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m)
-- scratch/All.lean:2654

/-- Phase two's "unbounded": the transformed problem is unbounded for the objective. -/
theorem isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (objs : List ObjectiveFunction) :
    IsUnboundedNonneg objs cs obj
-- scratch/All.lean:2667
```

**2c. The fields of `Sound`, for `twoPhaseSimplex`.** The five
`twoPhaseSimplex_*` field theorems are **main**.

```lean
/-- **A run that answers**, with what phase one says about its answer: either "infeasible",
or a feasible system that represents the transformed constraints, and the results of
optimising every objective pair over it. -/
theorem twoPhaseSimplex_eq_ok_cases (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
          result = { feasibleSystem := none, objectiveResults := [] }) ∨
        ∃ fs rs, fs.Represents reserved tCs ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = { feasibleSystem := some fs, objectiveResults := rs })
-- scratch/All.lean:2687

/-- **`Sound.infeasible`.** -/
theorem twoPhaseSimplex_infeasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hnone : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x
-- scratch/All.lean:2705

/-- **`Sound.feasible`.** -/
theorem twoPhaseSimplex_feasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) : ∃ x, Feasible dm objs cs x
-- scratch/All.lean:2714

/-- **`Sound.objectives`.** -/
theorem twoPhaseSimplex_objectives (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs
-- scratch/All.lean:2723

/-- **One objective result**, traced back to its objective pair and the outcome of phase two
for it. -/
theorem exists_of_mem_objectiveResults (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) :
    ∃ tObjs tCs ts reserved fs tObj outcome,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      fs.Represents reserved tCs ∧
      (r.objectiveFunction, tObj) ∈ objs.zip tObjs ∧
      optimizeFeasibleSystem fuel tObj fs = .ok outcome ∧
      r.outcome = postprocess (collectAllVars objs cs) ts outcome
-- scratch/All.lean:2734

/-- **`Sound.optimal` and `Sound.keys`.** -/
theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) ∧
      ∀ var ∈ m, Mentions objs cs var
-- scratch/All.lean:2751

/-- **`Sound.unbounded`.** -/
theorem twoPhaseSimplex_unbounded (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction
-- scratch/All.lean:2767
```

**2d. The theorem.** `solve_sound`, **main**, stated under "Intention". Each
field is one of 2c through `solve_eq_some_iff`.

### Part 3. Errors and termination (`Proofs/Termination.lean`)

Imports `Proofs/Sound`. All four are **main** except `exists_fuel_forall_mem`.

```lean
/-- **The only error of the solver is running out of fuel.** No run, with any fuel, on any
problem, reaches a state the Haskell treats as impossible. Unlike `only_error_is_outOfFuel` of
`Proofs/Fuel.lean`, this does not assume that the solver terminates. -/
theorem twoPhaseSimplex_error {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {err : SolverError}
    (h : twoPhaseSimplex fuel dm objs cs = .error err) : err = .outOfFuel
-- scratch/All.lean:2807

/-- Finitely many runs that each answer with their own fuel answer with one common fuel, when
more fuel keeps an answer. -/
theorem exists_fuel_forall_mem {α : Type} {P : Nat → α → Prop}
    (hmono : ∀ {fuel fuel' : Nat} {a : α}, fuel ≤ fuel' → P fuel a → P fuel' a) (l : List α)
    (h : ∀ a ∈ l, ∃ fuel, P fuel a) : ∃ fuel, ∀ a ∈ l, P fuel a
-- scratch/All.lean:2821

/-- **Termination, reduced to one statement about `simplexPivot`.** If `simplexPivot` answers,
with some fuel, on every feasible dictionary that has its objective row, then the solver
answers every problem with some fuel. The hypothesis is what Bland's rule gives; it is not
proved in this development yet. -/
theorem terminates_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Terminates solve
-- scratch/All.lean:2838

/-- **Total correctness, given that `simplexPivot` stops.** -/
theorem solve_correct_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Correct solve
-- scratch/All.lean:2872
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

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed. **Where this
section and the text above differ, this section wins.**

1. **Base (review point 1).** The branch sits on the merged base: transforms
   (`proof/transforms`) and phase one (`proof/phase-one`) are both underneath
   and finished. Nothing waits; the four commits are written in order. The
   scratch source is the three parts `PhaseTwo.lean.in`, `Sound.lean.in`,
   `Termination.lean.in`; the prelude and `PhaseOneLib.lean.in` are not
   needed (the reviewer's `review-scratch/OnMerged.lean` compiles the three
   parts unchanged on the merged libraries). Stop and report only if a
   phase-one statement the plan uses differs from the library's.
2. **The objective hypothesis (point 5).** In `objectiveVar_not_mem`,
   `feasible_insert_phase2ObjectiveRow`, `of_feasiblePoint_phase2` (renamed,
   item 3), `exists_feasiblePoint_phase2`, `optimizeFeasibleSystem_optimal`,
   `_unbounded`, `_error` and `exists_dict_optimizeFeasibleSystem_ok`, the
   hypothesis is
   ```lean
   (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
   ```
   so the phase-two theorems are about `optimizeFeasibleSystem` for any
   objective over reserved ids or constraint variables, not only its call
   from `twoPhaseSimplex`. The assembly's lemmas keep "reserved". The
   reviewer's `review-scratch/Hkeys.lean` (from `make_hkeys.py`) is the three
   parts with this change applied and compiling: **use it as the source**.
3. **Names (point 6).** `FeasibleSystem.Represents.of_feasiblePoint_phase2`
   becomes `holds_of_feasiblePoint_phase2`. `twoPhaseSimplex_keys` is split
   off `twoPhaseSimplex_optimal`, so the six fields of `Sound` have six named
   theorems.
4. **Shared files (point 7).** Import lines go after the last import of
   `Linear.lean`. `foldr_induction` goes in `LinearExpr.lean` directly after
   `foldr_eq_add_evalLinear`. `Fuel.lean` is not edited.

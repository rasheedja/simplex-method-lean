# Report: `proof/sound` implementation

Working tree on d0c1c82. No git writes: the four stages are uncommitted.

**Done.** `theorem solve_sound (fuel : Nat) : Sound (solve fuel)` is in
`Proofs/Sound.lean`, with no hypothesis, no `sorry` and the three standard
axioms. Everything the brief lists is written and builds clean:

- `foldr_induction` in `Proofs/LinearExpr.lean`, directly after
  `foldr_eq_add_evalLinear`;
- `Proofs/PhaseTwo.lean` (24 theorems): phase two gives true answers;
- `Proofs/Sound.lean` (15 theorems): the six fields of `Sound` as six named
  theorems about `twoPhaseSimplex`, and `solve_sound`;
- `Proofs/Termination.lean` (4 theorems): `twoPhaseSimplex_error` with no
  hypothesis, and `terminates_of_simplexPivot` and
  `solve_correct_of_simplexPivot`, both conditional on the one statement about
  `simplexPivot`;
- three import lines after the last import of `Linear.lean`.

No statement of the plan (with Revision 2) is weakened. No definition is
added. Nothing else is edited.

**Still open, as planned:** `Terminates solve` and `Correct solve` are not
theorems. They follow from
`∀ z d, d.Feasible z → z ∈ d → ∃ fuel r, simplexPivot fuel z d = .ok r`, which
nobody has proved.

## Verification

| Check | Result |
|---|---|
| `nix develop -c lake clean`, then `nix develop -c lake build` | passes, 58 jobs, no Lean warning or error |
| `nix develop -c lake build Test` | passes, 18 jobs, no Lean warning or error |
| whole-word grep for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` | 0 hits each |
| `impl-check/Axioms.lean` → `axioms.out` | exit 0; 48 `#print axioms` lines (the 4 the brief names, then all 44 new theorems); 47 show `[propext, Classical.choice, Quot.sound]`, `exists_fuel_forall_mem` shows `[propext]` |
| completeness check at the end of `Axioms.lean` | every declaration Lean recorded for the three new modules and `LinearExpr` depends on at most the three axioms; the new modules hold theorems and 9 generated matchers, nothing else |
| `impl-check/Statements.lean` | exit 0, no output: the 14 main statements, as the plan, Revision 2 and review round 2 write them, each closed by the library theorem |
| `review-scratch/Revision2.lean` on the real base, before starting (review round 2 asks for it) | the two axiom lines and nothing else |
| bare `simp`, `simp_all`, `simpa` without `only`, `@[simp]` in the three new files | none |
| lines over 100 characters in the three new files | none |

The only "warning" in the build logs is nix's `Git tree ... is dirty`.

I did not re-run the reviewer's `#review_closure` on the library version, and
I did not check the solver's behaviour on examples; `lake build Test` is the
only run of the tests.

## Deviations and judgment calls

1. **Source file.** The brief names `review-scratch/Hkeys.lean` as the source.
   I used `review-scratch/Revision2.lean`, which `plan-review-round2.md` says
   to use instead: it is `Hkeys.lean` plus Revision 2 item 3 (the rename to
   `holds_of_feasiblePoint_phase2`, the split of `twoPhaseSimplex_keys`),
   which the brief asks for in its own words. The two files differ in nothing
   else.
2. **No commits.** The brief asks for "four commits" and also "no git
   writes". I made no git write. The four stages cut at file boundaries, so
   whoever commits can do it in order: `LinearExpr.lean`; `PhaseTwo.lean` and
   its import line; `Sound.lean` and its import line; `Termination.lean` and
   its import line. This is the brief's staging, not the plan's table, which
   put `foldr_induction` and parts 1a to 1d in commit 1 and 1e to 1g in
   commit 2.
3. **One statement reshaped.** `value_phase2ObjectiveRow_of_sat` takes `obj`
   implicitly; the plan has it explicit. Its hypothesis `hz : z ∉ obj.objective`
   determines it, and the brief asks for implicit arguments in that case. It
   is not a main theorem. `coeff_phase2ObjectiveRow_eq_zero` keeps `obj`
   explicit: its hypothesis is a disjunction, and `Or.inl hb` does not
   determine `obj`.
4. **A name the plan does not fix.** The joint lemma behind
   `twoPhaseSimplex_optimal` and `twoPhaseSimplex_keys` is
   `twoPhaseSimplex_optimal_and_keys`, the reviewer's name.
5. **Proofs changed from the scratch, statements not.**
   - The 11 bare `simp`/`simp_all`/`simpa` calls of the phase-two scratch are
     replaced. The two `split <;> simp_all <;> grind` endings of
     `optimizeFeasibleSystem_optimal` and `_unbounded` are now a `by_cases` on
     `isMax obj = true`, with `ite_eq_left`/`ite_eq_right` and
     `Rat.neg_le_neg_iff`/`Rat.neg_lt_neg_iff`.
   - `optimizeFeasibleSystem_eq_ok_unbounded` rules out "a displayed
     dictionary is unbounded" by citing `exists_displayResults_eq_optimal`.
     The scratch unfolded `displayResults` there; now it is unfolded in one
     lemma only.
   - `coeff_phase2ObjectiveRow_eq_zero` closes its arithmetic with
     `Rat.zero_mul` and `Rat.add_zero` where the scratch used `grind`.
6. **More than the brief's check list.** `impl-check/Axioms.lean` ends with
   the completeness check of the transforms branch, extended to fail if a new
   module holds a declaration that is neither a theorem nor a generated
   matcher. `impl-check/Statements.lean` is the statements check the plan's
   "Verification and report" section asks for; the brief does not list it. It
   also holds the reviewer's two consumer examples (`findFeasibleSolution`
   then `optimizeFeasibleSystem`, with `Or.inr`), which is what Revision 2
   item 2 is for.
7. **Doc comments** are the planner's, rewrapped to the library's width and
   in places extended (what a lemma is used for, which lemmas are the only
   place a definition is unfolded). The module docs are new.

## What was hard

Little: every proof existed in scratch and compiled on the real base
unchanged. Three things took a second pass.

- **`if_pos` and `if_neg` are deprecated** in this toolchain and warn. The
  library already uses `ite_eq_left` and `ite_eq_right`; so do the new files.
- **"No new definition" and the generated matchers.** A `let ⟨a, b⟩ := h` in
  a term-mode proof, and the `fun | .fix v _ => some v | _ => none` written in
  the witness of `exists_reserved_twoPhaseSimplex_iff`, make Lean record a
  matcher (`….match_1_1`, one `…._sparseCasesOn_1_1`). There are 9 in the new
  modules, listed in `axioms.out`. They are not written definitions, and the
  earlier branches have the same kind, but a check that counts every
  non-theorem constant will see them.
- **Counting line length.** The `hkeys` lines of `Revision2.lean` ran past
  100 columns and are rewrapped. A byte count over-reports lines with `∀`,
  `∈`, `→`; the check above counts characters. `LinearExpr.lean` has one
  older line of 102 characters (line 644), which I left alone.

## Files

Edited: `Linear/Simplex/Proofs/LinearExpr.lean` (+21 lines, one lemma),
`Linear.lean` (+3 import lines).

New: `Linear/Simplex/Proofs/PhaseTwo.lean` (640 lines),
`Linear/Simplex/Proofs/Sound.lean` (404), `Linear/Simplex/Proofs/Termination.lean`
(177). In `docs/process/proof-sound/`: `stage-notes.md`,
`impl-check/Axioms.lean`, `impl-check/Statements.lean`, `axioms.out`, this
report.

## Every theorem, with its final statement

Copied from the source files by a script, each cut at its `:=`. Variables a
statement does not bind are implicit section variables, given before each
group. **Main** theorems are marked.

### `Proofs/LinearExpr.lean` (1)

```lean
theorem foldr_induction {σ : Type u} (expr : VarLitMapSum) (step : Var → SimplexNum → σ → σ)
    (init : σ) (P : σ → Prop) (h0 : P init)
    (hstep : ∀ v c acc, expr[v]? = some c → P acc → P (step v c acc)) :
    P (expr.foldr step init)
```


### `Proofs/PhaseTwo.lean` (24)

**The sign-normalised objective.**

```lean
theorem mem_signedObjective (obj : ObjectiveFunction) (v : Var) :
    v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ v ∈ obj.objective
```

```lean
theorem evalLinear_signedObjective (obj : ObjectiveFunction) (x : Assignment) :
    evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
      = if isMax obj then obj.value x else -obj.value x
```


**The objective row.**

Implicit: `{d : Dict} {z b : Var} {obj : ObjectiveFunction}`.

```lean
theorem value_phase2ObjectiveRow_substitute (d : Dict) (x : Assignment) (v : Var)
    (c : SimplexNum) (acc : DictValue) :
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute d v c acc).value x
      = acc.value x + c * d.extend x v
```

```lean
theorem value_phase2ObjectiveRow (obj : ObjectiveFunction) (d : Dict) (x : Assignment) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj)
          (d.extend x)
```

```lean
theorem value_phase2ObjectiveRow_of_sat (hz : z ∉ obj.objective) {x : Assignment}
    (hs : Dict.Sat (d.erase z) x) :
    (optimizeFeasibleSystem.phase2ObjectiveRow obj d).value x
      = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
```

```lean
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ b ∉ obj.objective) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow obj d).varMapSum b = 0
```


**The dictionary phase two starts on.**

Implicit: `{fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint} {obj : ObjectiveFunction}`.

```lean
theorem FeasibleSystem.Represents.objectiveVar_not_mem (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    fs.objectiveVar ∉ obj.objective
```

```lean
theorem FeasibleSystem.Represents.feasible_insert_phase2ObjectiveRow
    (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    Dict.Feasible fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
```

```lean
theorem FeasibleSystem.Represents.holds_of_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {x : Assignment}
    (hx : Dict.FeasiblePoint fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x) :
    (∀ c ∈ cs, c.Holds x) ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) x
```

```lean
theorem FeasibleSystem.Represents.exists_feasiblePoint_phase2 (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {y : Assignment}
    (hy : NonnegSolution cs y) :
    ∃ x, Dict.FeasiblePoint fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict)) x ∧
      x fs.objectiveVar
        = evalLinear (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) y
```


**`displayResults`.**

```lean
theorem exists_displayResults_eq_optimal (obj : ObjectiveFunction) (slack art : List Var)
    (z : Var) (d : Dict) :
    ∃ m, optimizeFeasibleSystem.displayResults obj slack art z d = .optimal m ∧
      ∀ v, v ≠ z →
        assignmentOf m v = if v ∈ slack ∨ v ∈ art then 0 else d.extend (fun _ => 0) v
```


**`optimizeFeasibleSystem`, taken apart.**

Implicit: `{fuel : Nat} {obj : ObjectiveFunction} {fs : FeasibleSystem}`.

```lean
theorem optimizeFeasibleSystem_eq_ok_unbounded :
    optimizeFeasibleSystem fuel obj fs = .ok .unbounded ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .ok none
```

```lean
theorem optimizeFeasibleSystem_eq_ok_optimal {m : VarLitMap} :
    optimizeFeasibleSystem fuel obj fs = .ok (.optimal m) ↔
      ∃ d', simplexPivot fuel fs.objectiveVar
          (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
          = .ok (some d') ∧
        optimizeFeasibleSystem.displayResults obj fs.slackVars fs.artificialVars fs.objectiveVar d'
          = .optimal m
```

```lean
theorem optimizeFeasibleSystem_eq_ok_of_simplexPivot_eq_ok {r : Option Dict}
    (h : simplexPivot fuel fs.objectiveVar
      (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
      = .ok r) :
    ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o
```

```lean
theorem optimizeFeasibleSystem_eq_error {err : SolverError} :
    optimizeFeasibleSystem fuel obj fs = .error err ↔
      simplexPivot fuel fs.objectiveVar
        (fs.dict.insert fs.objectiveVar (optimizeFeasibleSystem.phase2ObjectiveRow obj fs.dict))
        = .error err
```


**The main theorems.** All four are **main**.

Implicit: `{fuel : Nat} {fs : FeasibleSystem} {reserved : TreeSet Var} {cs : List PolyConstraint} {obj : ObjectiveFunction}`.

```lean
theorem optimizeFeasibleSystem_optimal (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    (∀ c ∈ cs, c.Holds (assignmentOf m)) ∧ (∀ v, v ≠ fs.objectiveVar → 0 ≤ assignmentOf m v) ∧
      ∀ y, NonnegSolution cs y → obj.NoWorse (assignmentOf m) y
```

```lean
theorem optimizeFeasibleSystem_unbounded (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (bound : SimplexNum) :
    ∃ y, NonnegSolution cs y ∧ obj.Beats y bound
```

```lean
theorem optimizeFeasibleSystem_error (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) {err : SolverError}
    (hrun : optimizeFeasibleSystem fuel obj fs = .error err) : err = .outOfFuel
```

```lean
theorem exists_dict_optimizeFeasibleSystem_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    ∃ (z : Var) (d : Dict), d.Feasible z ∧ z ∈ d ∧
      ∀ fuel, (∃ r, simplexPivot fuel z d = .ok r) →
        ∃ o, optimizeFeasibleSystem fuel obj fs = .ok o
```


**`optimizeAllObjectives`.**

Implicit: `{fuel : Nat} {vars : TreeSet Var} {ts : List VarTransform} {fs : FeasibleSystem} {pairs : List (ObjectiveFunction × ObjectiveFunction)} {rs : List ObjectiveResult}`.

```lean
theorem optimizeOne_eq_ok {pair : ObjectiveFunction × ObjectiveFunction} {r : ObjectiveResult} :
    optimizeAllObjectives.optimizeOne fuel vars ts fs pair = .ok r ↔
      ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
        r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome }
```

```lean
theorem exists_of_mem_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) {r : ObjectiveResult}
    (hr : r ∈ rs) :
    ∃ pair ∈ pairs, ∃ outcome, optimizeFeasibleSystem fuel pair.2 fs = .ok outcome ∧
      r = { objectiveFunction := pair.1, outcome := postprocess vars ts outcome }
```

```lean
theorem map_objectiveFunction_of_optimizeAllObjectives_eq_ok
    (h : optimizeAllObjectives fuel vars ts fs pairs = .ok rs) :
    rs.map (·.objectiveFunction) = pairs.map Prod.fst
```

```lean
theorem optimizeAllObjectives_eq_ok_of_forall
    (h : ∀ pair ∈ pairs, ∃ o, optimizeFeasibleSystem fuel pair.2 fs = .ok o) :
    ∃ rs, optimizeAllObjectives fuel vars ts fs pairs = .ok rs
```

```lean
theorem exists_of_optimizeAllObjectives_eq_error {err : SolverError}
    (h : optimizeAllObjectives fuel vars ts fs pairs = .error err) :
    ∃ pair ∈ pairs, optimizeFeasibleSystem fuel pair.2 fs = .error err
```


### `Proofs/Sound.lean` (15)

**`twoPhaseSimplex`, taken apart.**

Implicit: `{dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint} {tObjs : List ObjectiveFunction} {tCs : List PolyConstraint} {ts : List VarTransform}`.

```lean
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
```


**The phases, in the terms of the transformed problem.**

Implicit: `{fuel : Nat} {reserved : TreeSet Var} {cs : List PolyConstraint} {fs : FeasibleSystem} {objs : List ObjectiveFunction} {obj : ObjectiveFunction}`.

```lean
theorem not_feasibleNonneg_of_findFeasibleSolutionReserving_eq_none
    (h : findFeasibleSolutionReserving fuel reserved cs = .ok none) (objs : List ObjectiveFunction)
    (y : Assignment) : ¬ FeasibleNonneg objs cs y
```

```lean
theorem FeasibleSystem.Represents.exists_feasibleNonneg (h : fs.Represents reserved cs)
    (objs : List ObjectiveFunction) : ∃ y, FeasibleNonneg objs cs y
```

```lean
theorem isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hres : ∀ o ∈ objs, ∀ v, v ∈ o.objective → v ∈ reserved) (hobj : obj ∈ objs) {m : VarLitMap}
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok (.optimal m)) :
    IsOptimalNonneg objs cs obj (assignmentOf m)
```

```lean
theorem isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok (h : fs.Represents reserved cs)
    (hkeys : ∀ v, v ∈ obj.objective → v ∈ reserved)
    (hrun : optimizeFeasibleSystem fuel obj fs = .ok .unbounded) (objs : List ObjectiveFunction) :
    IsUnboundedNonneg objs cs obj
```


**The fields of `Sound`, for `twoPhaseSimplex`.** The six named after a field (`_infeasible`, `_feasible`, `_objectives`, `_optimal`, `_keys`, `_unbounded`) are **main**.

Implicit: `{fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint} {result : SimplexResult}`.

```lean
theorem twoPhaseSimplex_eq_ok_cases (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    ∃ tObjs tCs ts reserved,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      ((findFeasibleSolutionReserving fuel reserved tCs = .ok none ∧
          result = { feasibleSystem := none, objectiveResults := [] }) ∨
        ∃ fs rs, fs.Represents reserved tCs ∧
          optimizeAllObjectives fuel (collectAllVars objs cs) ts fs (objs.zip tObjs) = .ok rs ∧
          result = { feasibleSystem := some fs, objectiveResults := rs })
```

```lean
theorem twoPhaseSimplex_infeasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hnone : result.feasibleSystem = none) (x : Assignment) : ¬ Feasible dm objs cs x
```

```lean
theorem twoPhaseSimplex_feasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) : ∃ x, Feasible dm objs cs x
```

```lean
theorem twoPhaseSimplex_objectives (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hsome : result.feasibleSystem.isSome) :
    result.objectiveResults.map (·.objectiveFunction) = objs
```

```lean
theorem exists_of_mem_objectiveResults (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) :
    ∃ tObjs tCs ts reserved fs tObj outcome,
      preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts) ∧
      (∀ o ∈ tObjs, ∀ v, v ∈ o.objective → v ∈ reserved) ∧
      fs.Represents reserved tCs ∧
      (r.objectiveFunction, tObj) ∈ objs.zip tObjs ∧
      optimizeFeasibleSystem fuel tObj fs = .ok outcome ∧
      r.outcome = postprocess (collectAllVars objs cs) ts outcome
```

```lean
theorem twoPhaseSimplex_optimal_and_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m) ∧
      ∀ var ∈ m, Mentions objs cs var
```

```lean
theorem twoPhaseSimplex_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) :
    IsOptimal dm objs cs r.objectiveFunction (assignmentOf m)
```

```lean
theorem twoPhaseSimplex_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) {m : VarLitMap}
    (hm : r.outcome = .optimal m) : ∀ var ∈ m, Mentions objs cs var
```

```lean
theorem twoPhaseSimplex_unbounded (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {r : ObjectiveResult} (hr : r ∈ result.objectiveResults) (hu : r.outcome = .unbounded) :
    IsUnbounded dm objs cs r.objectiveFunction
```


**The theorem.** **Main.**

```lean
theorem solve_sound (fuel : Nat) : Sound (solve fuel)
```


### `Proofs/Termination.lean` (4)

All **main** except `exists_fuel_forall_mem`.

```lean
theorem twoPhaseSimplex_error {fuel : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
    {cs : List PolyConstraint} {err : SolverError}
    (h : twoPhaseSimplex fuel dm objs cs = .error err) : err = .outOfFuel
```

```lean
theorem exists_fuel_forall_mem {α : Type} {P : Nat → α → Prop}
    (hmono : ∀ {fuel fuel' : Nat} {a : α}, fuel ≤ fuel' → P fuel a → P fuel' a) (l : List α)
    (h : ∀ a ∈ l, ∃ fuel, P fuel a) : ∃ fuel, ∀ a ∈ l, P fuel a
```

```lean
theorem terminates_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Terminates solve
```

```lean
theorem solve_correct_of_simplexPivot
    (hpivot : ∀ (z : Var) (d : Dict), d.Feasible z → z ∈ d →
      ∃ fuel r, simplexPivot fuel z d = .ok r) :
    Correct solve
```

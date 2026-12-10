# Stage 1 report: Part 0 and `PhaseOneDefs.lean` (commits 1 and 2)

Implementor X, branch `proof/phase-one`, on 97e9b3a. No git writes.

**Done.** Part 0 and `Proofs/PhaseOneDefs.lean` are written and build. Every
statement of the plan for these two commits is in the library in the plan's
form, with Revision 2 applied. Two lookup lemmas were added that the plan does
not have, and one lemma sits in a different section from the one the plan
names (see "Deviations").

## Verification

| Check | Result |
|---|---|
| `nix develop -c lake clean`, then `nix develop -c lake build` | passes, 38 jobs, no Lean warning or error |
| `nix develop -c lake build Test` | passes, 18 jobs, no Lean warning or error |
| `grep -rnwE "sorry\|axiom\|native_decide\|unsafe\|partial" Linear/` | no match |
| `nix develop -c lake env lean docs/process/proof-phase-one/impl-check/Stage1Check.lean` | exit 0; output in `impl-check/Stage1Check.out` |

The only line with "warning" in the build output is nix's "Git tree is dirty".

`Stage1Check.lean` restates each statement below as the plan prints it and
closes it with the library theorem, then prints the axioms of all sixteen new
theorems. Fifteen show `[propext, Classical.choice, Quot.sound]`;
`foldlM_eq_ok_of_forall_mem` shows `[propext]`.

The planner's `scratch/All.lean` no longer compiles against the library, as
expected: it imports `Linear` and defines the same names (checked: "has
already been declared" for `NonnegSolution`, `phaseOneStart`,
`phaseOneFinish` and the rest). The reviewer's `ReviewAll.lean` starts with
the same text, so the same holds for it; I did not run it.

## Files

| File | Change | Lines |
|---|---|---|
| `Linear/Simplex/Proofs/Dict.lean` | one lemma in the `DictValue.value` section; new last section "`Sat` and `WellFormed` under `insert` and `erase`"; one "Contents" bullet | +130 |
| `Linear/Simplex/Proofs/Feasible.lean` | new last section "`Feasible` under `insert` and `erase`"; one "Contents" bullet | +35 |
| `Linear/Simplex/Proofs/ExceptLemmas.lean` | `foldlM_eq_ok_of_forall_mem` after `foldlM_eq_ok_of_forall`; one "Contents" bullet | +35 |
| `Linear/Simplex/Proofs/MapLemmas.lean` | `mem_ofList_iff` directly before `mem_keysSet`; no "Contents" bullet | +9 |
| `Linear/Simplex/Proofs/PhaseOneDefs.lean` | new | 276 |
| `Linear.lean` | `import Linear.Simplex.Proofs.PhaseOneDefs` appended | +1 |
| `docs/process/proof-phase-one/impl-check/Stage1Check.lean`, `.out` | the check above | new |

Not touched: `LinearExpr.lean`, the solver, the spec files, `Test/`.
`PhaseOneRows.lean` and `PhaseOneStart.lean` were not created.

## Final statements: Part 0

All in `namespace Linear.Simplex`, with `open Std`.

### `Proofs/Dict.lean`, section `Value`

```lean
theorem DictValue.value_update_of_coeff_eq_zero (row : DictValue) (x : Assignment) (w : Var)
    (a : SimplexNum) (h : coeff row.varMapSum w = 0) :
    row.value (fun v => if v = w then a else x v) = row.value x
```

### `Proofs/Dict.lean`, section `InsertErase`

Section variables, all implicit:
`{d : Dict} {v w : Var} {row r : DictValue} {x : Assignment}`.

```lean
-- added, not in the plan
theorem Dict.getElem?_erase_eq_some_iff :
    (d.erase v)[w]? = some r ↔ w ≠ v ∧ d[w]? = some r

-- added, not in the plan
theorem Dict.getElem?_insert_eq_some_iff :
    (d.insert v row)[w]? = some r ↔ (w = v ∧ r = row) ∨ (w ≠ v ∧ d[w]? = some r)

theorem Dict.sat_erase_iff (d : Dict) (v : Var) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔
      ∀ (w : Var) (r : DictValue), d[w]? = some r → w ≠ v → x w = r.value x

theorem Dict.sat_insert_iff (d : Dict) (v : Var) (row : DictValue) (x : Assignment) :
    Dict.Sat (d.insert v row) x ↔ x v = row.value x ∧ Dict.Sat (d.erase v) x

theorem Dict.Sat.erase (hs : d.Sat x) (v : Var) : Dict.Sat (d.erase v) x

theorem Dict.sat_erase_of_not_mem (hv : v ∉ d) (x : Assignment) :
    Dict.Sat (d.erase v) x ↔ d.Sat x

theorem Dict.WellFormed.erase (hwf : d.WellFormed) (v : Var) : Dict.WellFormed (d.erase v)

theorem Dict.WellFormed.insert (hwf : d.WellFormed)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum v = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    Dict.WellFormed (d.insert v row)

theorem Dict.sat_insert_update {d : Dict} {z : Var} {row : DictValue} {x : Assignment}
    (hz : z ∉ d) (hkey : ∀ (v : Var) (r : DictValue), d[v]? = some r → coeff r.varMapSum z = 0)
    (hself : coeff row.varMapSum z = 0) (hs : d.Sat x) :
    Dict.Sat (d.insert z row) (fun v => if v = z then row.value x else x v)
```

### `Proofs/Feasible.lean`, section `InsertErase`

Section variables, all implicit: `{z : Var} {d : Dict} {row : DictValue}`.

```lean
theorem Dict.Feasible.erase (hf : d.Feasible z) (v : Var) : Dict.Feasible z (d.erase v)

theorem Dict.Feasible.insert_objective (hf : d.Feasible z)
    (hrow : ∀ b, b ∈ d → coeff row.varMapSum b = 0) (hself : coeff row.varMapSum z = 0)
    (hold : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum z = 0) :
    Dict.Feasible z (d.insert z row)
```

### `Proofs/ExceptLemmas.lean`, section `FoldlM`

Section variables: `{ε : Type u} {α : Type w} {β : Type v}` (Revision 2
item 7: the section's universes, not `Type`).

```lean
theorem foldlM_eq_ok_of_forall_mem {f : β → α → Except ε β} (P : β → Prop) (Q : α → β → Prop)
    {xs : List α} {b : β} (h0 : P b)
    (hstep : ∀ b x, x ∈ xs → P b →
      ∃ b', f b x = .ok b' ∧ P b' ∧ Q x b' ∧ ∀ y ∈ xs, Q y b → Q y b') :
    ∃ r, xs.foldlM f b = .ok r ∧ P r ∧ ∀ x ∈ xs, Q x r
```

### `Proofs/MapLemmas.lean`, section "`keysSet` and `unions`"

Not `@[simp]`, binder as the review states it.

```lean
theorem mem_ofList_iff {l : List Var} {a : Var} :
    a ∈ (TreeSet.ofList l : TreeSet Var) ↔ a ∈ l
```

## Final statements: `Proofs/PhaseOneDefs.lean`

Imports `Linear.Simplex.Solver.TwoPhase` and `Linear.Simplex.Proofs.Feasible`.
`namespace Linear.Simplex`, `set_option autoImplicit false`, `open Std`.
Every structure field has a doc comment, as in `Dict.Feasible`.

```lean
def NonnegSolution (cs : List PolyConstraint) (y : Assignment) : Prop :=
  (∀ v, 0 ≤ y v) ∧ ∀ c ∈ cs, c.Holds y

structure FeasibleSystem.Represents (fs : FeasibleSystem) (reserved : TreeSet Var)
    (cs : List PolyConstraint) : Prop where
  feasible : Dict.Feasible fs.objectiveVar fs.dict
  coeff_objective_eq_zero : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    coeff row.varMapSum fs.objectiveVar = 0
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar
  artificial_not_mem : ∀ a ∈ fs.artificialVars, a ∉ fs.dict
  artificial_not_key : ∀ (v : Var) (row : DictValue), fs.dict[v]? = some row →
    ∀ a ∈ fs.artificialVars, a ∉ row.varMapSum
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x ∧
      ∀ v, v ∉ fs.slackVars → v ∉ fs.artificialVars → v ≠ fs.objectiveVar → x v = y v
  restrict : ∀ x, Dict.FeasiblePoint fs.objectiveVar (fs.dict.erase fs.objectiveVar) x →
    ∀ c ∈ cs, c.Holds x

theorem FeasibleSystem.Represents.exists_nonnegSolution {fs : FeasibleSystem}
    {reserved : TreeSet Var} {cs : List PolyConstraint} (h : fs.Represents reserved cs) :
    ∃ y, NonnegSolution cs y

def phaseOneStart (reservedVars : TreeSet Var) (unsimplifiedSystem : List PolyConstraint) :
    Except SolverError FeasibleSystem := do
  let system := simplifySystem unsimplifiedSystem
  let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)
  let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0
  let (systemWithSlackVars, slackVars) :=
    runPhaseOne.systemInStandardForm variableConstraints maxVar
  let maxVarWithSlackVars := slackVars.max?.getD maxVar
  let (systemWithBasicVars, artificialVars) ←
    runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVarWithSlackVars
  let finalMaxVar := artificialVars.max?.getD maxVarWithSlackVars
  pure
    { dict := tableauInDictionaryForm systemWithBasicVars
      slackVars := slackVars
      artificialVars := artificialVars
      objectiveVar := finalMaxVar + 1 }

def phaseOneFinish (fuel : Nat) (start : FeasibleSystem) :
    Except SolverError (Option FeasibleSystem) :=
  if start.artificialVars.isEmpty then pure (some start)
  else do
    let artificialVarSet := Std.TreeSet.ofList start.artificialVars
    let phase1System :=
      start.dict.insert start.objectiveVar
        (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)
    let mPhase1Dict ← simplexPivot fuel start.objectiveVar phase1System
    match mPhase1Dict with
    | some phase1Dict =>
      let eliminateArtificialVarsFromPhase1Tableau :=
        phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet })
      match eliminateArtificialVarsFromPhase1Tableau[start.objectiveVar]? with
      | none => throw (.impossible "findFeasibleSolution: objective row missing after phase one")
      | some row =>
        if row.constant = 0 then
          let dict ←
            runPhaseOne.removeArtificialBasics start.artificialVars artificialVarSet phase1Dict
          pure
            (some
              { dict := dict
                slackVars := start.slackVars
                artificialVars := start.artificialVars
                objectiveVar := start.objectiveVar })
        else if row.constant < 0 then
          pure none
        else
          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none => pure none

theorem runPhaseOne_eq (fuel : Nat) (reservedVars : TreeSet Var)
    (unsimplifiedSystem : List PolyConstraint) :
    runPhaseOne fuel reservedVars unsimplifiedSystem
      = phaseOneStart reservedVars unsimplifiedSystem >>= phaseOneFinish fuel

structure IsPhaseOneStart (reserved : TreeSet Var) (cs : List PolyConstraint)
    (start : FeasibleSystem) : Prop where
  feasible : Dict.Feasible start.objectiveVar start.dict
  objective_not_mem : start.objectiveVar ∉ start.dict
  coeff_objective_eq_zero : ∀ (v : Var) (row : DictValue), start.dict[v]? = some row →
    coeff row.varMapSum start.objectiveVar = 0
  artificial_mem : ∀ a ∈ start.artificialVars, a ∈ start.dict
  objective_not_artificial : start.objectiveVar ∉ start.artificialVars
  fresh : ∀ v, (v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) →
    v ∉ start.slackVars ∧ v ∉ start.artificialVars ∧ v ≠ start.objectiveVar
  extend : ∀ y, NonnegSolution cs y →
    ∃ x, start.dict.Sat x ∧ (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar → x v = y v
  restrict : ∀ x, start.dict.Sat x → (∀ v, v ≠ start.objectiveVar → 0 ≤ x v) →
    (∀ a ∈ start.artificialVars, x a = 0) → ∀ c ∈ cs, c.Holds x
```

The definitions are the plan's with Revision 2 item 2: the field
`objective_not_key` is `coeff_objective_eq_zero` in both structures; the
module doc says `phaseOneStart`, `phaseOneFinish`, `IsPhaseOneStart` and the
helper definitions of the other phase-one files are for the proofs of the
phase-one files only; the doc comments of `phaseOneStart`, `phaseOneFinish`
and `IsPhaseOneStart` end "For the proofs of the phase-one files only."

Order in the file: `NonnegSolution`, `Represents`, `exists_nonnegSolution`;
then `phaseOneStart`, `phaseOneFinish`, `runPhaseOne_eq`; then
`IsPhaseOneStart`.

## Deviations

No statement is weakened or changed. Three things differ from the plan text.

1. **Two lookup lemmas added to `Dict.lean`:**
   `Dict.getElem?_erase_eq_some_iff` and `Dict.getElem?_insert_eq_some_iff`.
   The scratch proofs repeat the same case split on
   `TreeMap.getElem?_insert` or `TreeMap.getElem?_erase` six times, each
   ending in a bare `simp`. With the two lemmas each of those proofs is an
   `obtain` or `rcases`, and `Feasible.erase` and `WellFormed.erase` are
   terms. They are stated for `Dict` and kept in `Dict.lean`, because
   Revision 2 item 5 allows only `mem_ofList_iff` in `MapLemmas.lean`. Part B
   will use them for `removeBasic`'s `erase`.
2. **`Dict.sat_insert_update` is in the new `InsertErase` section**, not in
   the `extend` section the plan names. Its proof uses `Dict.sat_insert_iff`
   and `Dict.sat_erase_of_not_mem`, and its statement is about `insert`, not
   about `Dict.extend`. `DictValue.value_update_of_coeff_eq_zero` is in the
   `DictValue.value` section as planned, directly after `value_update`.
3. **`PhaseOneDefs.lean` holds no helper definition.** It has exactly the
   scratch ranges of the staging table (`:18-22`, `:47-115`, `:277-326`).
   `stripRows`, `phase1System` and `RemoveInv` will be defined in
   `PhaseOneFinish.lean` (stage 2), where the table puts their scratch
   ranges; the Part A helpers belong to the other implementor's files. If
   the orchestrator wants the Part B helpers in `PhaseOneDefs.lean` instead,
   that is a move of three definitions and can be done at the start of
   stage 2.

Smaller points:

- `ExceptLemmas.lean` got a bullet of its own for
  `foldlM_eq_ok_of_forall_mem` rather than a longer `List.foldlM` bullet.
- The new sections in `Dict.lean` and `Feasible.lean` are both named
  `InsertErase` and are the last section of their file.
- `exists_nonnegSolution` gets "the objective variable is not basic in the
  erased dictionary" from `TreeMap.getElem?_erase_self` and
  `not_mem_of_getElem?_eq_none`, with no `simp`.
- In `Dict.WellFormed.insert` the old row's lookup is named `hr`, not `hw`:
  after `rcases hb' with rfl | hb'` the original `hw` is reintroduced and
  shadows a second `hw`.
- `Dict.sat_insert_update` closes its two `if`s with
  `simp only [↓reduceIte]`, as the scratch does. `rw [if_pos]` is deprecated
  in this toolchain and `rw` does not see the `if` under the beta-redex.

## For the second implementor

- Build on the statements above. `IsPhaseOneStart` is the only interface to
  Part B; the field is `coeff_objective_eq_zero`.
- Part A uses none of Part 0's additions (review point 4). The two lookup
  lemmas are available if a proof needs the rows of an `insert` or `erase`.
- `Linear.lean` now ends with the `PhaseOneDefs` import; the other four
  import lines are appended after it as the files land.

## Next

Stage 2 (`Proofs/PhaseOneFinish.lean`, commits 3 and 4) starts when the
orchestrator has checked and committed this stage.

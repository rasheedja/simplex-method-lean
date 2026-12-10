# Stage 2 report: `Proofs/PhaseOneFinish.lean` (commits 3 and 4)

Implementor X, branch `proof/phase-one`, on 576da6f. No git writes.

**Done.** Part B is written and builds. Every statement of B1 to B7 is in the
library in the plan's form, with the field name of Revision 2 item 2 and the
stronger `phaseOneFinish_error` of item 3. No statement is weakened. The
route differs from the scratch in three places, all inside the file (see
"Deviations"); nine lemmas were added that the plan does not list.

## Verification

| Check | Result |
|---|---|
| `nix develop -c lake clean`, then `nix develop -c lake build` | passes, 40 jobs, no Lean warning or error |
| `nix develop -c lake build Test` | passes, 18 jobs, no Lean warning or error |
| `grep -rnwE "sorry\|axiom\|native_decide\|unsafe\|partial" Linear/` | no match |
| `nix develop -c lake env lean docs/process/proof-phase-one/impl-check/Stage2Check.lean` | exit 0; output in `impl-check/Stage2Check.out` |
| Lines over 100 characters in the new file | one: the solver's error string in `phaseOneFinish_of_some` (`TwoPhase.lean:358` has the same line) |

The only line with "warning" in the build output is nix's "Git tree is dirty".

`Stage2Check.lean` restates the 3 helper definitions and the 32 theorems of
B1 to B7 as the plan prints them and closes each with the library
declaration, then prints the axioms of all 41 theorems of the file. All 41
show `[propext, Classical.choice, Quot.sound]`.

In the file: no bare `simp`, no `classical`, no `sorry`. `grind` appears
three times, each on `Rat` arithmetic (`value_createArtificialObjectiveRow`,
`objective_nonpos`, `artificial_eq_zero`).

## Files

| File | Change | Lines |
|---|---|---|
| `Linear/Simplex/Proofs/PhaseOneFinish.lean` | new | 804 |
| `Linear.lean` | `import Linear.Simplex.Proofs.PhaseOneFinish` appended | +1 |
| `docs/process/proof-phase-one/impl-check/Stage2Check.lean`, `.out` | the check above | new |

Not touched: every other library file, the solver, the spec files, `Test/`.
`PhaseOneRows.lean` and `PhaseOneStart.lean` were not created.

The file imports `Linear.Simplex.SpecSanity` (for `SpecSanity.holds_congr`,
Revision 2 item 5), `Proofs.SimplexPivot` and `Proofs.PhaseOneDefs`.

## The two commits

The file is in the order B1, B2, B3, B5, then B4, B6, B7, so commit 3 is a
prefix of it:

- **Commit 3** is lines 1 to 503 (through `end RemoveBasic`) plus the closing
  `end Linear.Simplex`. I compiled that prefix on its own: exit 0, no
  warning. The module doc already describes the second half; if that matters
  for commit 3, items 5 to 7 of "How the proofs are organised" and "The main
  theorems" are the parts to hold back.
- **Commit 4** is the rest: sections `Verdict`, `Represents`, `Finish`.

`exists_sat_of_sat_erase_stripRows` is used only by commit 4
(`represents_of_removeInv`) but sits in the `StripRows` section of commit 3,
because it is a statement about `stripRows` and not about phase one.

## Declarations

`namespace Linear.Simplex`, `set_option autoImplicit false`, `open Std`.

### Helper definitions (the plan's forms, unchanged)

```lean
def stripRows (ks : TreeSet Var) (d : Dict) : Dict :=
  d.map (fun _ row => { row with varMapSum := withoutKeys row.varMapSum ks })

abbrev phase1System (start : FeasibleSystem) : Dict :=
  start.dict.insert start.objectiveVar
    (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)

structure RemoveInv (z : Var) (arts : List Var) (d₀ d : Dict) : Prop where
  feasible : d.Feasible z
  objective_mem : z ∈ d
  sat_iff : ∀ x, (∀ a ∈ arts, x a = 0) → (d.Sat x ↔ d₀.Sat x)
  constant_eq_zero : ∀ a ∈ arts, ∀ row, d[a]? = some row → row.constant = 0
```

Each doc comment ends "For the proofs of the phase-one files only."; the
fields of `RemoveInv` have doc comments.

### As the plan states them

Checked one by one in `Stage2Check.lean`.

| Part | Theorems |
|---|---|
| B1 | `getElem?_stripRows`, `mem_stripRows`, `Dict.WellFormed.stripRows`, `Dict.Feasible.stripRows`, `sat_stripRows_iff` |
| B2 | `mem_toList_restrictKeys_ofList`, `value_createArtificialObjectiveRow`, `coeff_createArtificialObjectiveRow_eq_zero` |
| B3 | `IsPhaseOneStart.artRow_coeff_objective`, `.feasible_phase1System`, `.sat_phase1System_iff`, `.objective_eq`, `.sum_nonneg`, `.objective_nonpos`, `.artificial_eq_zero`, `.objective_eq_zero`, `.exists_feasiblePoint` |
| B4 | `IsPhaseOneStart.verdict`, `IsPhaseOneStart.not_unbounded` |
| B5 | `removeBasic_select_some`, `removeBasic_select_none`, `removeBasic_step`, `foldlM_removeBasic` |
| B6 | `IsPhaseOneStart.represents_of_isEmpty`, `IsPhaseOneStart.represents_of_removeInv` |
| B7 | `removeArtificialBasics_eq`, `phaseOneFinish_of_some`, `phaseOneFinish_eq_some`, `phaseOneFinish_some`, `phaseOneFinish_objective_mem_iff`, `phaseOneFinish_none` |

`artRow_coeff_objective` and `sum_nonneg` are the two B3 helpers of
Revision 2 item 6, with the scratch statements (`All.lean:421`, `:451`).

### The error theorem (Revision 2 item 3)

```lean
theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel
```

Proved directly, not on top of the weaker form.

### Added, not in the plan

```lean
-- section StripRows
theorem DictValue.value_withoutKeys_of_assignment_eq_zero (row : DictValue) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, x v = 0) :
    DictValue.value { row with varMapSum := withoutKeys row.varMapSum ks } x = row.value x

theorem DictValue.value_withoutKeys (row : DictValue) (ks : TreeSet Var) (x : Assignment) :
    DictValue.value { row with varMapSum := withoutKeys row.varMapSum ks } x
      = row.value (fun v => if v ∈ ks then 0 else x v)

theorem getElem?_stripRows_eq_some_iff {ks : TreeSet Var} {v : Var} {r : DictValue} :
    (stripRows ks d)[v]? = some r ↔
      ∃ r₀, d[v]? = some r₀ ∧ { r₀ with varMapSum := withoutKeys r₀.varMapSum ks } = r

theorem exists_sat_of_sat_erase_stripRows {ks : TreeSet Var} (hwf : d.WellFormed) (hz : z ∈ d)
    (hzks : z ∉ ks) (hks : ∀ v ∈ ks, v ∉ d) (hs : Dict.Sat ((stripRows ks d).erase z) x) :
    ∃ x', d.Sat x' ∧ (∀ v ∈ ks, x' v = 0) ∧ ∀ v, v ∉ ks → v ≠ z → x' v = x v

-- section RemoveBasic
theorem value_eq_zero_of_removeBasic_select_none {row : DictValue} {S : TreeSet Var}
    {x : Assignment} (hconst : row.constant = 0)
    (h : ((withoutKeys row.varMapSum S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : row.value x = 0

-- section Finish
theorem phaseOneFinish_of_isEmpty (he : start.artificialVars.isEmpty = true) :
    phaseOneFinish fuel start = .ok (some start)

theorem phaseOneFinish_of_error (hne : start.artificialVars.isEmpty = false) {e : SolverError}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .error e) :
    phaseOneFinish fuel start = .error e

theorem phaseOneFinish_of_none (hne : start.artificialVars.isEmpty = false)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) :
    phaseOneFinish fuel start = .ok none

theorem phaseOneFinish_cases (h : IsPhaseOneStart reserved cs start) (fuel : Nat) :
    (start.artificialVars = [] ∧ phaseOneFinish fuel start = .ok (some start)) ∨
    (∃ e, simplexPivot fuel start.objectiveVar (phase1System start) = .error e ∧
      phaseOneFinish fuel start = .error e) ∨
    ((∀ y, ¬ NonnegSolution cs y) ∧ phaseOneFinish fuel start = .ok none) ∨
    (start.artificialVars ≠ [] ∧ ∃ d₂ d₃,
      (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧
      RemoveInv start.objectiveVar start.artificialVars d₂ d₃ ∧
      (∀ a ∈ start.artificialVars, a ∉ d₃) ∧
      phaseOneFinish fuel start
        = .ok (some { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
                      slackVars := start.slackVars
                      artificialVars := start.artificialVars
                      objectiveVar := start.objectiveVar }))
```

## Deviations

No statement of the plan is changed. The route differs from the scratch in
three places, each to remove repetition or a bare `simp`.

1. **B7 goes through `phaseOneFinish_cases`.** In the scratch,
   `phaseOneFinish_eq_some`, `_none` and `_error` each redo the same case
   analysis (empty or not, the three answers of `simplexPivot`, the sign of
   the constant) and each unfold `phaseOneFinish` in up to three branches.
   Here the analysis is done once, in `phaseOneFinish_cases`, which lists the
   four outcomes with what is known in each. The four theorems about the
   answers are then an `rcases` and one line per outcome, and none unfolds
   `phaseOneFinish`. It is unfolded in the four `phaseOneFinish_of_*` lemmas
   only (the plan has one of them, `phaseOneFinish_of_some`; the other three
   are new). `phaseOneFinish_error` gets its second conjunct from the second
   outcome directly.
2. **The field `restrict` of `represents_of_removeInv` is split.** The
   scratch proof is 55 lines with two `let`-bound assignments. The part that
   is about dictionaries only is now `exists_sat_of_sat_erase_stripRows`: a
   solution of the stripped dictionary without its objective row, changed at
   the removed keys and at `z`, is a solution of the dictionary. It hides the
   two assignments behind an `∃` with the three facts the caller needs. The
   field's proof is then about 15 lines with no `let`.
3. **Rows are taken apart with `…_eq_some_iff` lemmas.** The scratch has
   `cases hr : d[w]?` followed by rewriting in four proofs about `stripRows`,
   and case splits on `TreeMap.getElem?_erase` in `removeBasic_step`. Here
   they use `getElem?_stripRows_eq_some_iff` (new) and stage 1's
   `Dict.getElem?_erase_eq_some_iff`.

Smaller points:

- `DictValue.value` is unfolded in three lemmas only, each named `value_…`
  and about the value of one kind of row, as `Proofs/Pivot.lean` does:
  `DictValue.value_withoutKeys_of_assignment_eq_zero`,
  `value_createArtificialObjectiveRow`,
  `value_eq_zero_of_removeBasic_select_none`. The last one exists so that
  `removeBasic_step` does not unfold it.
- The two `DictValue.value_withoutKeys…` lemmas are in this file, not in
  `Proofs/Dict.lean`, so that stage 2 edits no file of commit 1. They are
  general and could move there.
- `removeBasic_select_none` ends with `Decidable.not_imp_self`, not
  `Classical.byContradiction`. `removeBasic_select_some` gets `e ∉ S` from
  `mem_withoutKeys`, without a case split.
- `coeff_createArtificialObjectiveRow_eq_zero` closes both branches of the
  `if` at once with `ite_self`.
- In `verdict` and `not_unbounded` the arithmetic is `Rat.not_le`, not
  `grind`.
- `phaseOneFinish_cases` takes `fuel` explicitly: no hypothesis determines
  it.
- The route note "after `rw [hd, ok_bind]` the next step is a `pure`" holds
  as the plan says (`rw [… hd₃, ok_bind, pure_eq, ok_bind, pure_eq]`). The
  note about `show … = phase1System start from rfl` is not needed:
  `phase1System` is an `abbrev`, and after `dsimp only` `rw [hrun]` finds the
  term.

## For stage 3

Part C needs from this file `phaseOneFinish_some`, `_none`, `_error`,
`_objective_mem_iff`, and `IsPhaseOneStart.feasible_phase1System` for
`exists_dict_findFeasibleSolutionReserving_ok`. From the other implementor it
needs `phaseOneStart_ok` and `phaseOneStart_spec`. `Linear.lean` now ends with
the `PhaseOneDefs` and `PhaseOneFinish` imports.

## Next

Stage 3 (`Proofs/PhaseOne.lean`, commit 7) starts when the orchestrator has
merged `PhaseOneRows.lean` and `PhaseOneStart.lean`.

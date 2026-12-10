# Stage Y1 report: `Proofs/PhaseOneRows.lean` (commit 5)

Implementor Y, side branch `proof/phase-one-start`, on 576da6f. No git writes.

**Done.** `Linear/Simplex/Proofs/PhaseOneRows.lean` is written and builds. It
has A1, A2 and A3: every statement in the form of `scratch/All.lean`, none
weakened. Four small lemmas were added that the plan does not have, and
`WellShaped.holds_iff` is in this file rather than in the next one (see
"Deviations"). Commit 6 (`PhaseOneStart.lean`) is not started.

## Verification

| Check | Result |
|---|---|
| `nix develop -c lake clean`, then `nix develop -c lake build` | passes, 40 jobs, no Lean warning or error |
| `nix develop -c lake build Test` | passes, 18 jobs, no Lean warning or error |
| `grep -rnwE "sorry\|axiom\|native_decide\|unsafe\|partial" Linear/` | no match |
| `nix develop -c lake env lean docs/process/proof-phase-one/impl-check/StageY1Check.lean` | exit 0; output in `impl-check/StageY1Check.out` |
| bare `simp`, `simpa`, `classical`, `@[simp]` in the new file | none |

The only line with "warning" in the build output is nix's "Git tree is dirty".

`StageY1Check.lean` restates each statement below as `scratch/All.lean` has it
and closes it with the library theorem, checks the five definitions against
the scratch bodies by `rfl`, and prints the axioms of all sixteen theorems.
Fifteen show `[propext, Classical.choice, Quot.sound]`; `artCoeff_ne_zero`
shows `[propext, Quot.sound]`.

One more check, not kept as a file: the scratch of commit 6 up to the
inversion lemmas (`All.lean:1354-1762`) compiles on top of the new library
file. Its only error is "`WellShaped.holds_iff` has already been declared",
which is deviation 1 below. So the statements here are in the form the next
stage uses.

## Files

| File | Change | Lines |
|---|---|---|
| `Linear/Simplex/Proofs/PhaseOneRows.lean` | new | 431 |
| `Linear.lean` | `import Linear.Simplex.Proofs.PhaseOneRows` appended after the `PhaseOneDefs` line | +1 |
| `docs/process/proof-phase-one/impl-check/StageY1Check.lean`, `.out` | the check above, in the manner of `Stage1Check.lean` | new |

Not touched: every other library file, the solver, the spec files, `Test/`.
`PhaseOneStart.lean`, `PhaseOneFinish.lean` and `PhaseOne.lean` were not
created.

The brief says to edit only the two new library files and `Linear.lean`. The
check file is not a library file and nothing imports it; it is there because
the plan's rules ask for the axioms of every theorem. Drop it if it is not
wanted.

`Linear.lean` will conflict with implementor X's import line for
`PhaseOneFinish.lean` at the same place; keep both lines.

## The file

Imports `Linear.Simplex.Solver.TwoPhase` and `Linear.Simplex.Proofs.Dict`:
nothing of this branch, as the staging table says. `namespace Linear.Simplex`,
`set_option autoImplicit false`, `open Std`. Module doc in the style of
`Proofs/Pivot.lean`: what the file is for, the definitions, how the proofs are
organised, conventions. Three sections: `StandardEquation`, `TableauRow`,
`DictionaryRow`. No lemma is `@[simp]`.

## Final statements

### Definitions

Each doc comment ends "For the proofs of the phase-one files only.", and the
module doc says the same of all five.

```lean
def IsStd (c : PolyConstraint) (e : Option Var × PolyConstraint) : Prop :=
  ∃ k, e = (runPhaseOne.systemInStandardForm.toStandardEquation k c).2

def WellShaped (e : Option Var × PolyConstraint) : Prop :=
  e.2 = .eq e.2.lhs e.2.rhs ∧ ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0

abbrev artCoeff (r : SimplexNum) : SimplexNum := if r ≥ 0 then 1 else -1

def IsRow (m m' : Var) (e : Option Var × PolyConstraint) (t : Var × Option Var × TableauRow) :
    Prop :=
  WellShaped e ∧ runPhaseOne.systemWithArtificialVars.toTableauRow m e = .ok (m', t)

abbrev dictRow (b : Var) (row : TableauRow) : DictValue :=
  { varMapSum := (row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))
    constant := row.rhs / ((row.lhs[b]?).getD 1) }
```

### A1. One constraint to one equation (section `StandardEquation`)

```lean
theorem toStandardEquation_cases (k : Var) (c : PolyConstraint) :
    (∃ v r, c = .eq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c = (k, (none, .eq v r))) ∨
    (∃ v r, c = .leq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) 1) r))) ∨
    (∃ v r, c = .geq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) (-1)) r)))

theorem toStandardEquation_state (k : Var) (c : PolyConstraint) :
    k ≤ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 ∧
      ∀ s, (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some s →
        s = k + 1 ∧ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 = k + 1

theorem IsStd.shape {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    e.2 = .eq e.2.lhs e.2.rhs ∧ (∀ w, w ∈ e.2.lhs → w ∈ c.lhs ∨ e.1 = some w) ∧
      ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0

theorem IsStd.holds_of_holds {c : PolyConstraint} {e : Option Var × PolyConstraint}
    (h : IsStd c e) {x : Assignment} (he : e.2.Holds x)
    (hs : ∀ s, e.1 = some s → s ∉ c.lhs ∧ 0 ≤ x s) : c.Holds x

-- added, not in the plan
theorem evalLinear_insert_slack (v : VarLitMapSum) (s : Var) (κ t : SimplexNum) (y : Assignment)
    (hs : s ∉ v) :
    evalLinear (v.insert s κ) (fun w => if some s = some w then t else y w)
      = evalLinear v y + κ * t

theorem toStandardEquation_holds (k : Var) (c : PolyConstraint) {y : Assignment}
    (hc : c.Holds y) (hfresh : k + 1 ∉ c.lhs) :
    ∃ t, 0 ≤ t ∧
      (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.2.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some w
          then t else y w)
```

### A2. One equation to one tableau row (section `TableauRow`)

```lean
theorem IsStd.wellShaped {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    WellShaped e

theorem WellShaped.holds_iff {e : Option Var × PolyConstraint} (h : WellShaped e)
    (x : Assignment) : e.2.Holds x ↔ evalLinear e.2.lhs x = e.2.rhs

-- added, not in the plan
theorem artCoeff_ne_zero (r : SimplexNum) : artCoeff r ≠ 0

-- added, not in the plan
theorem div_artCoeff_nonneg (r : SimplexNum) : 0 ≤ r / artCoeff r

theorem toTableauRow_cases (m : Var) {e : Option Var × PolyConstraint} (he : WellShaped e) :
    (∃ b κ, e.1 = some b ∧ e.2.lhs[b]? = some κ ∧ κ ≠ 0 ∧
        ¬(e.2.rhs ≠ 0 ∧ signum κ ≠ signum e.2.rhs) ∧
        runPhaseOne.systemWithArtificialVars.toTableauRow m e
          = .ok (m, (b, none, { lhs := e.2.lhs, rhs := e.2.rhs }))) ∨
      runPhaseOne.systemWithArtificialVars.toTableauRow m e
        = .ok (m + 1, (m + 1, some (m + 1),
            { lhs := e.2.lhs.insert (m + 1) (artCoeff e.2.rhs), rhs := e.2.rhs }))

theorem IsRow.facts {m m' : Var} {e : Option Var × PolyConstraint}
    {t : Var × Option Var × TableauRow} (h : IsRow m m' e t) :
    m ≤ m' ∧ t.2.2.rhs = e.2.rhs ∧
      (∃ β, t.2.2.lhs[t.1]? = some β ∧ β ≠ 0 ∧ 0 ≤ t.2.2.rhs / β) ∧
      (∀ w, w ∈ t.2.2.lhs → w ∈ e.2.lhs ∨ t.2.1 = some w) ∧
      (∀ a, t.2.1 = some a → t.1 = a ∧ a = m + 1 ∧ m' = m + 1) ∧
      (t.2.1 = none → e.1 = some t.1) ∧
      (∀ x : Assignment, (∀ a, t.2.1 = some a → x a = 0) →
        (evalLinear t.2.2.lhs x = t.2.2.rhs ↔ evalLinear e.2.lhs x = e.2.rhs))
```

The seven conjuncts of `IsRow.facts` are in the scratch order. The comments
the scratch has between them are in the doc comment, as a list.

### A3. One tableau row to one dictionary row (section `DictionaryRow`)

```lean
theorem getElem?_tableauInDictionaryForm (t : Tableau) (b : Var) :
    (tableauInDictionaryForm t)[b]? = t[b]?.map (dictRow b)

-- added, not in the plan
theorem value_dictRow {b : Var} {row : TableauRow} {β : SimplexNum} (hβ : row.lhs[b]? = some β)
    (x : Assignment) :
    (dictRow b row).value x = (row.rhs - (evalLinear row.lhs x - β * x b)) / β

theorem value_dictRow_iff {b : Var} {row : TableauRow} {β : SimplexNum}
    (hβ : row.lhs[b]? = some β) (hβ0 : β ≠ 0) (x : Assignment) :
    x b = (dictRow b row).value x ↔ evalLinear row.lhs x = row.rhs

theorem coeff_dictRow_eq_zero {b w : Var} {row : TableauRow} (h : w = b ∨ w ∉ row.lhs) :
    coeff (dictRow b row).varMapSum w = 0
```

## Deviations

No statement is weakened or changed. Two things differ from the staging.

1. **`WellShaped.holds_iff` is in this file.** The plan lists it under A2. In
   the scratch it sits at `All.lean:1690`, inside commit 6's range, so the
   staging table would put it in `PhaseOneStart.lean`. It is about one
   equation and is stated next to `WellShaped`, so it is here. Commit 6 will
   not redefine it.
2. **Four lemmas added**, all in this file, none `@[simp]`:
   - `evalLinear_insert_slack`: the value of an expression with a new slack
     variable, at the assignment `toStandardEquation_holds` builds. The
     scratch proves this inline twice (for `leq` and for `geq`), each time
     with a `funext` and a bare `simp`. With the lemma each case is a `show`,
     one `rw` and `grind`.
   - `artCoeff_ne_zero`, `div_artCoeff_nonneg`: the two facts about the
     artificial coefficient that `IsRow.facts` needs. The scratch proves them
     inside `IsRow.facts` with `unfold artCoeff` and `rename_i`. As lemmas
     they make the artificial case of `IsRow.facts` one `refine`.
   - `value_dictRow`: the value of a dictionary row with no hypothesis on
     `β`, as `value_pivotEnteringRow` stands before
     `value_pivotEnteringRow_iff` in `Proofs/Pivot.lean`. The scratch opens
     `value_dictRow_iff` with a bare `simp` over `DictValue.value`.
     `value_dictRow_iff` is now `Rat.div_mul_cancel` one way and
     `Rat.mul_div_cancel` the other, as in `value_pivotEnteringRow_iff`.

## Lemmas for the orchestrator to move

None is needed in another library file. One could move, if a second user
turns up: `evalLinear_insert_slack` is a statement about `evalLinear` and
could sit in `Proofs/LinearExpr.lean`, but its assignment is written with the
test `some s = some w`, which only `toStandardEquation_holds` has. I would
leave it here.

## Notes on the proofs

- **The solver has two helpers the scratch text does not name**:
  `runPhaseOne.systemInStandardForm.withSlackVar` and
  `runPhaseOne.systemWithArtificialVars.artificialRow`. Both are `let`
  bodies, so `toStandardEquation_cases` is still three `rfl`s and
  `toTableauRow_cases` still ends in `rfl`; no lemma names either helper.
- `toStandardEquation_cases` and `toTableauRow_cases` are the only places
  where the two functions are evaluated. `toTableauRow_cases` uses
  `unfold`, `simp only [hlook]` and `rw [ite_eq_left hcond]`, as
  `pivot_eq_ok` does, in place of the scratch's `show (match … ) = _`.
- `PolyConstraint.Holds` and `PolyConstraint.lhs` on a constructor are opened
  with `have … := he` and `show`, not with `simp only`. `evalLinear` and
  `DictValue.value` are not unfolded by hand: `value_dictRow` uses
  `simp only [DictValue.value, …]` with the `evalLinear_*` lemmas, the same
  way `value_pivotEnteringRow` does.
- `value_dictRow` needs two `simp only` calls. With `Rat.div_def` in the
  first, the division inside the `map` lambda is rewritten before
  `evalLinear_map_neg_div` can match.
- `IsStd.shape` closes its `leq` and `geq` cases with one `all_goals` block:
  the two differ only in the coefficient, which `by decide` settles. The
  library has no other `all_goals`; say if two bullets are preferred.
- `Rat.zero_div` does not exist in this toolchain; `coeff_dictRow_eq_zero`
  uses `Rat.div_def` and `Rat.zero_mul`.
- `grind` is used only on `Rat` arithmetic (eleven calls).

## For commit 6

- `PhaseOneStart.lean` imports `PhaseOneRows`, `PhaseOneDefs` and
  `SimplifySystem`.
- It does not define `WellShaped.holds_iff` (deviation 1). Everything else of
  `All.lean:1354-1947` goes there, with `max?_getD_bounds`,
  `pairwise_forall_mem` and `le_maxVar`.
- The three `PolyConstraint.holds_congr` sites of the scratch in that range
  become `SpecSanity.holds_congr c x y h` (Revision 2 item 5): two in
  `stdForm_extend` (`:1443`, `:1466`) and one in `phaseOneStart_spec`
  (`:1916`).
- The scratch hypothesis `S : SimplifyFacts` is replaced by
  `mem_lhs_of_mem_variableConstraints` and `variableConstraints_holds_iff`.
- The field of `IsPhaseOneStart` is `coeff_objective_eq_zero`, not the
  scratch's `objective_not_key`.

## Next

Stage Y2 (`Proofs/PhaseOneStart.lean`, commit 6) starts when the orchestrator
has checked and committed this stage.

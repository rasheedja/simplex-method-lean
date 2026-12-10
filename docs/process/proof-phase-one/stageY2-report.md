# Stage Y2 report: `Proofs/PhaseOneStart.lean` (commit 6)

Implementor Y, side branch `proof/phase-one-start`, on acffa6b (commit 5). No
git writes.

**Done.** `Linear/Simplex/Proofs/PhaseOneStart.lean` is written and builds. It
has A4 and A5 and ends with `phaseOneStart_ok` and `phaseOneStart_spec`,
neither of which keeps a `SimplifyFacts` hypothesis. Every statement is in the
form of `scratch/All.lean`; none is weakened. Two lookup lemmas were added
that the plan does not have (see "Deviations"). With this stage my two files
are complete.

## The two theorems implementor X's last stage builds on

Exact final statements. Both are in `namespace Linear.Simplex`, in
`Linear/Simplex/Proofs/PhaseOneStart.lean`, section `Spec`.

```lean
theorem phaseOneStart_ok (reserved : TreeSet Var) (cs : List PolyConstraint) :
    ∃ start, phaseOneStart reserved cs = .ok start

theorem phaseOneStart_spec {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} (hcs : contradictingConstantConstraints cs = [])
    (h : phaseOneStart reserved cs = .ok start) : IsPhaseOneStart reserved cs start
```

As Lean prints them (`impl-check/StageY2Check.out`):

```
Linear.Simplex.phaseOneStart_ok : ∀ (reserved : Std.TreeSet Linear.Simplex.Var compare)
  (cs : List Linear.Simplex.PolyConstraint), ∃ start, Linear.Simplex.phaseOneStart reserved cs = Except.ok start
@Linear.Simplex.phaseOneStart_spec : ∀ {reserved : Std.TreeSet Linear.Simplex.Var compare}
  {cs : List Linear.Simplex.PolyConstraint} {start : Linear.Simplex.FeasibleSystem},
  Linear.Simplex.contradictingConstantConstraints cs = [] →
    Linear.Simplex.phaseOneStart reserved cs = Except.ok start → Linear.Simplex.IsPhaseOneStart reserved cs start
```

- `reserved` and `cs` are explicit in `phaseOneStart_ok` and implicit in
  `phaseOneStart_spec`; `start` is implicit. Use: `phaseOneStart_ok reserved cs`
  and `phaseOneStart_spec hcs hstart`.
- These are the scratch statements (`All.lean:1771`, `:1783`) without the
  first argument `S : SimplifyFacts`. In the reviewer's R5
  (`review-scratch/Review.lean.in:404-405`) the calls
  `phaseOneStart_ok simplifyFacts reserved cs` and
  `phaseOneStart_spec simplifyFacts hcs hstart` lose `simplifyFacts` and are
  otherwise unchanged. `StageY2Check.lean` has that use as an `example`.
- `PhaseOne.lean` gets them with
  `import Linear.Simplex.Proofs.PhaseOneStart`. Nothing else of this file is
  needed by Part C.

## Verification

| Check | Result |
|---|---|
| `nix develop -c lake clean`, then `nix develop -c lake build` | passes, 42 jobs, no Lean warning or error |
| `nix develop -c lake build Test` | passes, 18 jobs, no Lean warning or error |
| `grep -rnwE "sorry\|axiom\|native_decide\|unsafe\|partial" Linear/` | no match |
| `nix develop -c lake env lean docs/process/proof-phase-one/impl-check/StageY2Check.lean` | exit 0; output in `impl-check/StageY2Check.out` |
| bare `simp`, `simpa`, `classical`, `let` in a proof, `grind`, `@[simp]` in the new file | none |
| lines over 100 characters in the new file | none |

The only line with "warning" in the build output is nix's "Git tree is dirty".

`StageY2Check.lean` restates each statement below as `scratch/All.lean` has
it and closes it with the library theorem, checks the three definitions
against the scratch bodies by `rfl`, and prints the axioms of all seventeen
theorems. Fifteen show `[propext, Classical.choice, Quot.sound]`;
`max?_getD_bounds` shows `[propext, Quot.sound]` and `pairwise_forall_mem`
shows `[propext]`.

## Files

| File | Change | Lines |
|---|---|---|
| `Linear/Simplex/Proofs/PhaseOneStart.lean` | new | 772 |
| `Linear.lean` | `import Linear.Simplex.Proofs.PhaseOneStart` appended after the `PhaseOneRows` line | +1 |
| `docs/process/proof-phase-one/impl-check/StageY2Check.lean`, `.out` | the check above | new |

Not touched: `PhaseOneRows.lean` (as committed in acffa6b), every other
library file, the solver, the spec files, `Test/`. `PhaseOneFinish.lean` and
`PhaseOne.lean` were not created.

`Linear.lean` now ends with the `PhaseOneDefs`, `PhaseOneRows` and
`PhaseOneStart` lines. It will conflict with implementor X's
`PhaseOneFinish` line at the same place; keep all four.

As in stage Y1, the check file is not a library file and nothing imports it;
drop it if it is not wanted.

## The file

Imports `Proofs/ExceptLemmas.lean` (for `bind_eq_ok` and `pure_eq_ok` in the
two inversion lemmas), `Proofs/SimplifySystem.lean`, `Proofs/PhaseOneDefs.lean`
and `Proofs/PhaseOneRows.lean`. `namespace Linear.Simplex`,
`set_option autoImplicit false`, `open Std`. Module doc in the style of
`Proofs/Pivot.lean`: the two main theorems, how the proofs are organised
(with the two ideas "ids by bounds" and "distinct basic variables"), the
definitions, conventions. Six sections: `StandardForm`, `ArtificialVars`,
`Lookup`, `Bounds`, `Inversion`, `Spec`. No lemma is `@[simp]`.

## Final statements

### Definitions

Each doc comment ends "For the proofs of the phase-one files only."

```lean
def SlackCompat (e e' : Option Var × PolyConstraint) : Prop :=
  (∀ s, e.1 = some s → s ∉ e'.2.lhs) ∧ (∀ s, e'.1 = some s → s ∉ e.2.lhs)

def RowCompat (t t' : Var × Option Var × TableauRow) : Prop :=
  t.1 ∉ t'.2.2.lhs ∧ t'.1 ∉ t.2.2.lhs

abbrev tableauOf (built : List (Var × Option Var × TableauRow)) : Tableau :=
  TreeMap.ofList (built.map (fun t => (t.1, t.2.2)))
```

### A4. The lists

Section `StandardForm`:

```lean
theorem stdForm_facts (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) :
    n ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1 ∧
    (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      (∃ c ∈ V, IsStd c e) ∧ ∀ s, e.1 = some s →
        n < s ∧ s ≤ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).1) ∧
    (∀ c ∈ V, ∃ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
      IsStd c e ∧ ∀ s, e.1 = some s → n < s) ∧
    (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.Pairwise SlackCompat

theorem stdForm_extend (n : Var) (V : List PolyConstraint)
    (hkeys : ∀ c ∈ V, ∀ w, w ∈ c.lhs → w ≤ n) {y : Assignment} (hy : ∀ c ∈ V, c.Holds y) :
    ∃ x : Assignment,
      (∀ w, (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          e.1 ≠ some w) → x w = y w) ∧
      (∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
          ∀ s, e.1 = some s → 0 ≤ x s) ∧
      ∀ e ∈ (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
        e.2.Holds x
```

Section `ArtificialVars`:

```lean
theorem RowCompat.symm {t t' : Var × Option Var × TableauRow} (h : RowCompat t t') :
    RowCompat t' t

theorem tableauRows_ok (m : Var) (eqs : List (Option Var × PolyConstraint))
    (hshape : ∀ e ∈ eqs, WellShaped e) :
    ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
      = .ok (m', built)

theorem tableauRows_facts {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    m ≤ m' ∧
    (∀ t ∈ built, (∃ e ∈ eqs, ∃ k k', IsRow k k' e t) ∧
      ∀ a, t.2.1 = some a → m < a ∧ a ≤ m') ∧
    (∀ e ∈ eqs, ∃ t ∈ built, ∃ k k', IsRow k k' e t)

theorem tableauRows_pairwise {m m' : Var} {eqs : List (Option Var × PolyConstraint)}
    {built : List (Var × Option Var × TableauRow)} (hshape : ∀ e ∈ eqs, WellShaped e)
    (hkeys : ∀ e ∈ eqs, ∀ w, w ∈ e.2.lhs → w ≤ m) (hcompat : eqs.Pairwise SlackCompat)
    (h : mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs = .ok (m', built)) :
    built.Pairwise RowCompat
```

Section `Lookup`:

```lean
theorem pairwise_forall_mem {α : Type u} {R : α → α → Prop} (hsymm : ∀ a b, R a b → R b a)
    {l : List α} (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b

theorem getElem?_tableauOf {built : List (Var × Option Var × TableauRow)}
    (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs) (hpair : built.Pairwise RowCompat) (b : Var)
    (row : TableauRow) :
    (tableauOf built)[b]? = some row ↔ ∃ t ∈ built, t.1 = b ∧ t.2.2 = row

-- added, not in the plan
theorem getElem?_tableauInDictionaryForm_tableauOf
    {built : List (Var × Option Var × TableauRow)} (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs)
    (hpair : built.Pairwise RowCompat) (b : Var) (row : DictValue) :
    (tableauInDictionaryForm (tableauOf built))[b]? = some row ↔
      ∃ t ∈ built, t.1 = b ∧ row = dictRow b t.2.2

-- added, not in the plan
theorem exists_of_mem_tableauInDictionaryForm_tableauOf
    {built : List (Var × Option Var × TableauRow)} (hself : ∀ t ∈ built, t.1 ∈ t.2.2.lhs)
    (hpair : built.Pairwise RowCompat) {b : Var}
    (hb : b ∈ tableauInDictionaryForm (tableauOf built)) : ∃ t ∈ built, t.1 = b
```

### A5. The start state

Section `Bounds`:

```lean
theorem le_maxVar {reserved : TreeSet Var} {cs : List PolyConstraint} {v : Var}
    (h : v ∈ reserved ∨ ∃ c ∈ cs, v ∈ c.lhs) :
    v ≤ (reserved ∪ collectAllVars [] cs).max?.getD 0

theorem max?_getD_bounds {l : List Var} {k : Var} (h : ∀ a ∈ l, k < a) :
    k ≤ l.max?.getD k ∧ ∀ a ∈ l, a ≤ l.max?.getD k
```

Section `Inversion`:

```lean
theorem systemInStandardForm_eq (V : List PolyConstraint) (n : Var) :
    runPhaseOne.systemInStandardForm V n
      = ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2,
         ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation n V).2.filterMap
            (fun e => e.1)).reverse)

theorem systemWithArtificialVars_eq_ok {eqs : List (Option Var × PolyConstraint)} {m : Var}
    {r : Tableau × List Var} :
    runPhaseOne.systemWithArtificialVars eqs m = .ok r ↔
      ∃ m' built, mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow m eqs
          = .ok (m', built) ∧
        r = (tableauOf built, built.filterMap (fun t => t.2.1))

theorem phaseOneStart_eq_ok {reserved : TreeSet Var} {cs : List PolyConstraint}
    {start : FeasibleSystem} :
    phaseOneStart reserved cs = .ok start ↔
      ∃ m' built,
        mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow
            (((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                  (fun e => e.1)).reverse.max?.getD ((reserved ∪ collectAllVars [] cs).max?.getD 0))
            (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
              ((reserved ∪ collectAllVars [] cs).max?.getD 0)
              ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2
          = .ok (m', built) ∧
        start =
          { dict := tableauInDictionaryForm (tableauOf built)
            slackVars :=
              ((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                  (fun e => e.1)).reverse
            artificialVars := built.filterMap (fun t => t.2.1)
            objectiveVar :=
              (built.filterMap (fun t => t.2.1)).max?.getD
                (((mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)
                  ((simplifySystem cs).filter (fun c => !isConstantConstraint c))).2.filterMap
                    (fun e => e.1)).reverse.max?.getD
                  ((reserved ∪ collectAllVars [] cs).max?.getD 0)) + 1 }
```

`phaseOneStart_eq_ok` is the full statement of `All.lean:1722-1749`, which
the plan text cuts off (Revision 2 item 6).

Section `Spec`: `phaseOneStart_ok` and `phaseOneStart_spec`, as stated at the
top of this report.

## Deviations

No statement is weakened. Four things differ from the scratch or the plan.

1. **Two lookup lemmas added**, in section `Lookup`:
   `getElem?_tableauInDictionaryForm_tableauOf` and
   `exists_of_mem_tableauInDictionaryForm_tableauOf`. In the scratch they are
   the local facts `hlook` and `hmemD` inside the proof of
   `phaseOneStart_spec`. They are about the built rows alone, so they are
   lemmas next to `getElem?_tableauOf`, with the same two hypotheses, and the
   proof of `phaseOneStart_spec` cites them.
2. **`pairwise_forall_mem` is stated for `{α : Type u}`**, not `{α : Type}`.
   The proof is unchanged. This is more general, as review point 7 asked of
   `foldlM_eq_ok_of_forall_mem`.
3. **`WellShaped.holds_iff` is not in this file.** It went into
   `PhaseOneRows.lean` with commit 5 (stage Y1 report, deviation 1).
4. **`RowCompat.symm` stands directly after `RowCompat`**, in section
   `ArtificialVars`, not in `Lookup` where the scratch has it.

Revision 2 applied, as the brief and the plan say:

- `max?_getD_bounds`, `pairwise_forall_mem` and `le_maxVar` are in this
  file, not in `MapLemmas.lean`.
- The three `PolyConstraint.holds_congr` sites are
  `SpecSanity.holds_congr c x y h`, which is one direction; each site used
  one direction.
- The scratch hypothesis `S : SimplifyFacts` is gone:
  `mem_lhs_of_mem_variableConstraints` is used in `phaseOneStart_ok` and in
  `phaseOneStart_spec`, and `variableConstraints_holds_iff` twice in
  `phaseOneStart_spec` (fields `extend` and `restrict`).
- The field is `coeff_objective_eq_zero`.

## Lemmas for the orchestrator to move

None is needed in another library file. Two are general and could move later:

- `pairwise_forall_mem` is about core `List.Pairwise`. It has one user here.
  If a second user turns up, its place is `Proofs/MapLemmas.lean`.
- `max?_getD_bounds` is about `List.max?`. Same.

Review point 5 notes that, once the transforms branch has landed
`le_max?_getD` (`MapLemmas.lean`) and `mem_collectAllVars` (`Nonneg.lean`),
the proof of `le_maxVar` becomes those two lemmas. The statement stays.

## Notes on the proofs

- **The route is the plan's.** `stdForm_facts`, `stdForm_extend`,
  `tableauRows_facts` and `tableauRows_pairwise` are the scratch inductions,
  with the state generalised. `phaseOneStart_spec` is `phaseOneStart_eq_ok`,
  then `generalize` for each piece, then one bullet per field.
- **Two more `generalize` steps than the scratch** in `phaseOneStart_spec`:
  the list of slack variables (`slacks`) and the list of artificial
  variables (`arts`) get names once their membership and bound facts are
  proved. The goal is then
  `IsPhaseOneStart reserved cs { dict := tableauInDictionaryForm (tableauOf built), slackVars := slacks, artificialVars := arts, objectiveVar := zp + 1 }`,
  and no bullet needs the scratch's `dsimp only` to read a field.
- **No `let` in a proof.** In the field `extend` the scratch names the
  assignment with `let x := …`. Here the two facts about it (`hx0`, `hxA`)
  are stated on the `if` itself, and the assignment is written once, in the
  `refine`.
- **No `grind`** in this file: it has no `Rat` arithmetic. Every comparison
  of ids is a named `Nat` lemma. `simp only` is used seven times: five to
  reduce an `if`, once to unfold `collectAllVars` in `le_maxVar`, and once
  to rewrite with `systemInStandardForm_eq` in `phaseOneStart_eq_ok`.
- **Classical logic** is used where the plan expects it: the field `extend`
  splits on whether a variable is a slack variable (`by_cases` on an `∃`).
- `le_maxVar` ends with `Nat.isLE_compare.mp`, in place of the scratch's
  `simpa [Nat.isLE_compare]`.
- `getElem?_tableauOf` no longer needs `dsimp only [Function.comp_apply]`:
  the lookup at `t.1` is stated as a `have` with its type, and compared with
  the hypothesis by `Option.some.inj (hlook.symm.trans h)`.
- The pattern-matching lambdas of `systemWithArtificialVars` are met only in
  `systemWithArtificialVars_eq_ok`, which closes by `rfl` against the
  projection forms, as the plan says.

## What was hard

Nothing blocked. The scratch proofs carry over; the work was the style: the
three `holds_congr` sites change direction, and `phaseOneStart_spec` had to
be made readable without `let` and `dsimp only`. The file compiled on the
second run; the first failed only on the missing `ExceptLemmas` import.

## State of my part

Commits 5 and 6 are both written. `PhaseOneRows.lean` is committed (acffa6b);
`PhaseOneStart.lean`, the `Linear.lean` line and the two check files of this
stage are in the working tree, uncommitted. Commit 7 (`PhaseOne.lean`) is
implementor X's.

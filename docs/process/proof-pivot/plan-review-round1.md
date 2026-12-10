# Plan review, round 1: `proof/pivot`

**Verdict: changes needed.**

The mathematics of the plan is right. Every statement of items 1 to 7 is true,
and I proved all of them, the main theorem included, from the lemma library.
The four definitions are the right foundation for the next three steps. The
changes are small:

| # | Kind | Point |
|---|---|---|
| 1 | must | `Dict.WellFormed` does not elaborate as written |
| 2 | must | The branch sits on a commit that is no longer on `proof/linear-expr` |
| 3 | none | Truth: items 1 to 7 hold; the three hypotheses are sufficient and each is needed |
| 4 | should | Item 5 carries hypotheses it does not need, and its corollary keeps `he`, which follows from `WellFormed` |
| 5 | minor | Item 3: the value formula needs `hc`, not `c ≠ 0` |
| 6 | minor | Item 4: `decide` cannot check the counterexamples |
| 7 | minor | Definitions: keep them; correct the stated reason for "coefficients, not keys" |
| 8 | none | Definitions: the solver's dictionaries are `WellFormed`, and `hc0`, `hl`, `he` hold at every call of `pivot` |
| 9 | minor | Definitions: `d.Sat x` is not found by dot notation on the result of a map operation |
| 10 | should | Coverage: six lemmas about `pivot`'s helpers and `value` belong on this branch |
| 11 | none | Coverage: what is needed later and does not belong here |
| 12 | optional | Scope: nothing to split; the two error-message lemmas have no consumer |

## Evidence

All in `docs/process/proof-pivot/scratch/`. Run from the worktree root with
`nix develop -c lake env lean <file>`.

| File | Contents | Result |
|---|---|---|
| `Pivot.lean` | the plan's definitions; items 1 to 7; the counterexamples; the key-based variant; the lemmas of point 10 | no errors, no warnings; 12 `#print axioms` lines, all `propext`, `Classical.choice`, `Quot.sound` |
| `Verbatim.lean` | the four definitions copied character for character from `plan.md:17-36` | one error, at `Dict.WellFormed` (point 1) |
| `Notation.lean` | dot notation on `Dict` (point 9) | no errors; three expected `#check_failure` messages |
| `CallSites.lean` | the solver's pipeline with checks added, run on test problems (point 8) | `mismatches := 0`, `violations := []`, twice |
| `CallSitesHeader.lean.in`, `gen_callsites.py` | the source and generator of `CallSites.lean` | `CallSites.lean` needs `lake build Test` first |

`Pivot.lean` is written against the library at a7cfde0 and uses no lemma of
the fix round. Proofs there use bare `simp` and `grind` freely; they are
evidence that the statements hold, not proofs in the style the plan's rules
ask for.

Nothing tracked was edited and no git writes were made. The builds wrote to
the git-ignored `.lake/`.

Two things in the brief did not match what I found. They do not change the
review:

- `docs/process/proof-linear-expr/review-round1.md` and
  `review-scratch/Consumers.lean` are not in this worktree. I read them in the
  sibling worktree `lean-linear-expr`.
- The fix round the brief describes as in progress has landed there (point 2).

---

## Truth

### 1. must: `Dict.WellFormed` does not elaborate as written

**Evidence.** `Verbatim.lean:26-27` is `plan.md:27-28` unchanged. Lean 4.36.0
rejects it:

```
Verbatim.lean:27:67: error: Invalid field notation: Type of
  row
is not known; cannot resolve field `varMapSum`
```

The binder `row` has no type yet when `row.varMapSum` is elaborated as the
argument of `coeff`. The error does not depend on `autoImplicit`. `value`,
`Sat` and `extend` elaborate as written (in `Sat`, `row.value x` is postponed
long enough).

The plan says of the definitions "use exactly these, or stop and report why
not" (`plan.md:112-114`), so the implementor would stop at the second
definition.

**Change.** Replace `plan.md:27-28` by

```lean
def Dict.WellFormed (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    ∀ basic, basic ∈ dict → coeff row.varMapSum basic = 0
```

This is the form `Pivot.lean:30` uses, and everything below is proved with it.
Writing the same binder types in `Sat` (`plan.md:24`) is optional and keeps
the two alike.

### 2. must: the branch sits on a commit that is no longer on `proof/linear-expr`

**Evidence.** This worktree's `HEAD` is a7cfde0. `proof/linear-expr` is now
`1d1d262`, and a7cfde0 is not an ancestor of it
(`git merge-base --is-ancestor a7cfde0 proof/linear-expr` exits 1). The
library commit was rewritten as 0af62d2, and 094c623 on top of it adds the
fix-round lemmas. The sign lemmas (`evalLinear_nonpos` and the others), the
`coeff` forms of the `minKey?` lemmas and `autoImplicit false` in the library
files exist only there.

`git diff a7cfde0 proof/linear-expr -- Linear/` touches four files: the two
library files (111 and 42 changed lines; additions, apart from 5 reworded doc
lines) and two new files,
`SpecTermination.lean` and `SpecTerminationSanity.lean`. `Solver/TwoPhase.lean`,
`Util.lean`, `Types.lean` and `Spec.lean` are identical, so what I read and ran
here is the solver the next branch will have.

**Change.** Rebase `proof/pivot` onto `proof/linear-expr` before the
implementation starts; `plan.md:3` ("stacked on `proof/linear-expr`") is then
true again. Add to the plan's rules: "`set_option autoImplicit false` in both
new files, as in the library files."

### 3. Items 1 to 7 are true; the hypotheses are sufficient and each is needed

**Evidence.** Each item, proved in `Pivot.lean`:

| Item | Theorem | Line |
|---|---|---|
| 1 inversion | `pivot_eq_ok_iff`, `pivot_eq_error_basic`, `pivot_eq_error_nonbasic` | 43, 75, 81 |
| 2 lookups | `getElem?_updatedRows`, `mem_updatedRows` | 91, 105 |
| 3 row values | `value_pivotEnteringRow_plan`, `value_pivotEnteringRow_iff`, `value_substitute` | 177, 185, 202 |
| 4 main theorem | `pivot_sat_iff`, with the statement of `plan.md:72-75` | 270 |
| 5 `WellFormed` preserved | `pivot_wellFormed` | 279 |
| 6 `extend` | `Dict.value_extend`, `Dict.sat_extend`, `Dict.extend_of_not_mem`, `Dict.extend_eq_self_of_sat`, `Dict.sat_iff_eq_extend`, `Dict.eq_of_sat_of_agree` | 363, 370, 351, 375, 381, 400 |
| 7 basic solution | `Dict.extend_zero` | 410 |

**Sufficient.** `pivot_sat_iff` is proved with exactly `hrow`, `hc`, `hc0`,
`hl`, `he`, `h`.

**Necessary.** Each counterexample is a kernel-checked theorem of the form
"the statement without this hypothesis is false", pivoting on `l = 0`,
`e = 1`:

| Dropped | Dictionary | Result of the pivot | Witness | Theorem, line |
|---|---|---|---|---|
| `hc0` (`c = 0`) | `x0 = 5 + 0·x1` | `x1 = 0` | `x = 0` solves the result, not the original; `x0 = 5, x1 = 1` solves the original, not the result | `Counter.hc0_needed_mp` 468, `_mpr` 484 |
| `hl` | `x0 = x0 + x1` | `x1 = x0` | `x ≡ 1` solves the result, not the original; `x0 = 1, x1 = 0` solves the original, not the result | `Counter.hl_needed_mp` 527, `_mpr` 543 |
| `he` | `x0 = x1`, `x1 = 5` | the single row `x1 = x0` | `x = 0` solves the result, not the original | `Counter.he_needed` 582 |

`hc0` and `hl` are needed for both directions. `he` is needed for one only:
`d.Sat x → d'.Sat x` holds without it (`pivot_sat_of_sat`, `:218`). The pivot
overwrites the old row of `e`, so an equation is lost and no solution is.

**Item 2 when `l = e` or `e` is already basic.** The statement is right in
both cases. `getElem?_updatedRows` and `mem_updatedRows` have no hypothesis on
`l`, `e` or `d` at all, and the plan's three sentences are instances of them.
What they then say:

- `l = e`: the row of `l` is replaced by the pivot row and every other row is
  substituted (`:604`). The basis is unchanged.
- `e` basic, `e ≠ l`: `d'[e]? = some pivotRow`, the old row of `e` is gone,
  and the basis loses `l` without gaining a variable (`:611`, `:615`).

**Change.** None to the statements. State item 2 on `pivot.updatedRows` for
any `p`, as `Pivot.lean:91` does: the form with `pivot l e d = .ok d'` follows
by item 1, and the general form is what every later proof rewrites with.

### 4. should: item 5 has hypotheses it does not need, and its corollary keeps `he`

**Evidence.**

- `pivot_wellFormed` (`:279`) is
  `d.WellFormed → pivot l e d = .ok d' → d'.WellFormed`. It uses none of
  `hc0`, `hl`, `he`, and not `e ≠ l` either. (When `l = e`, `WellFormed`
  makes `c = 0`, and the pivot row is the zero row.)
- `not_mem_of_wellFormed` (`:334`): from `d.WellFormed`, `hrow`, `hc` and
  `c ≠ 0`, the entering variable is not basic. So `he` follows from
  `WellFormed` exactly as `hl` does.
- `pivot_sat_iff_of_wellFormed` (`:342`) is the main theorem from
  `WellFormed`, `hrow`, `hc`, `hc0`, `h` alone.

The plan's corollary (`plan.md:80-83`) lists `he` among its hypotheses. This
matters at the call sites: the solver never tests whether the entering
variable is basic (`TwoPhase.lean:141`, `:190`), so `he` can only come from
this lemma. With it, the induction over `simplexPivot`'s fuel carries one
invariant (`WellFormed`) and needs one fact per step (`c ≠ 0`, which the
selection gives).

**Change.** Replace item 5 by:

> 5. **`WellFormed` is preserved**, with no other hypothesis:
>    `theorem pivot_wellFormed (hwf : d.WellFormed) (h : pivot l e d = .ok d') : d'.WellFormed`.
>
>    Under `WellFormed` the entering variable is not basic:
>    `(hwf : d.WellFormed) (hrow : d[l]? = some row) (hc : row.varMapSum[e]? = some c) (hc0 : c ≠ 0) : e ∉ d`.
>
>    Corollary of 4, the form the callers use:
>    `theorem pivot_sat_iff_of_wellFormed (hwf : d.WellFormed) (hrow) (hc) (hc0 : c ≠ 0) (h : pivot l e d = .ok d') (x) : d'.Sat x ↔ d.Sat x`.

All three are stronger than what the plan asks.

### 5. minor: item 3, first bullet, names the wrong hypothesis

**Evidence.** The plan gives the value formula "when `c ≠ 0` and
`coeff row.varMapSum l = 0`" (`plan.md:64-65`). The formula holds without
`c ≠ 0` (in Lean both sides are 0 when `c = 0`) and does need `hc`, which the
plan leaves out: the `c * x e` in it is `coeff row.varMapSum e * x e`
(`value_pivotEnteringRow_plan`, `:177`). Only the equivalence needs `c ≠ 0`
(`value_pivotEnteringRow_iff`, `:185`). There is also a form with no
hypothesis at all, which the counterexamples use (`value_pivotEnteringRow`,
`:167`):

```lean
(pivot.pivotEnteringRow l e row c).value x
  = (row.value x - coeff row.varMapSum e * x e
      + (-1 - (if e = l then 0 else coeff row.varMapSum l)) * x l) / (-c)
```

**Change.** In `plan.md:64-67` read: "the unconditional formula above; with
`hc` and `hl`, `= (x l - (row.value x - c * x e)) / c`; with `c ≠ 0` as well,
the equivalence."

### 6. minor: `decide` cannot check the counterexamples

**Evidence.** `plan.md:77-79` allows "`decide`/`#guard` or a short proof".
`decide` on a dictionary of `Rat` gets stuck at `Rat.add` (I tried it on the
`hl` dictionary; the library's module doc says the same). `Sat` quantifies
over all variables, so `#guard` needs a `Bool` test written beside it and
then shows only that the test passes. Short proofs work: the five theorems of
point 3 take about 30 lines each with their dictionaries (`Pivot.lean:452-596`).

**Change.** In `plan.md:77-79` read: "each counterexample is a theorem that
the statement without the hypothesis is false (the form of
`Counter.he_needed`); `decide` does not evaluate `Rat` arithmetic."

---

## Definitions

### 7. minor: the definitions are right; the reason given for "coefficients, not keys" is not

`Sat`, `value` and `extend` should stay as they are, and `WellFormed` as in
point 1. Answers to the questions of the brief:

**Coefficient-based or key-based.** Keep coefficient-based. But the plan's
reason, "the solver keeps explicit zeros" (`plan.md:40-42`), is true only of
non-basic variables. At basic variables the solver removes the key:
`pivot.filterOutEnteringVarTerm` erases the entering variable
(`TwoPhase.lean:39-41`, used at `:52` and `:69`), and
`tableauInDictionaryForm` erases the row's own basic variable
(`Util.lean:198`). So the key-based invariant holds as well:

- `pivot_wellFormedKeys` (`Pivot.lean:660`): `pivot` preserves "no basic
  variable is a key of any row", again with no side condition.
- `CallSites.lean`: of 949 dictionaries the solver built, none had a basic
  variable as a key (`basicZeroKeyDicts := 0`); 309 had a zero coefficient at
  a non-basic key.

The reason to prefer coefficients is that the key-based invariant implies the
coefficient-based one (`Dict.WellFormedKeys.wellFormed`, `:639`), and no
consumer needs more: `evalLinear_congr` asks about `coeff ≠ 0`, and the three
selections test a coefficient (`TwoPhase.lean:110`, `:141`, `:190`).

**Anything else to record in `WellFormed`.** No. The callers also maintain:
the objective row is present (a membership fact; item 2 gives it, because the
ratio test never picks the objective row, `TwoPhase.lean:107`); the constants
of the other rows are non-negative (feasibility, separate as the plan says);
the variables stay within a fixed finite set (termination, point 11). None of
these is used by `pivot_sat_iff` or by any `extend` lemma.

**`extend` for the ray and for Bland.** It is the right notion.

- Ray: `Dict.extend_single_of_getElem?_eq_some` (`:718`). The point
  `d.extend (fun w => if w = e then t else 0)` has, at a basic variable with
  row `row`, the value `row.constant + coeff row.varMapSum e * t`. With
  `Dict.sat_extend` this is the whole ray argument apart from signs.
- Bland: `Dict.extend_eq_of_sat_iff` (`:750`) and `Dict.row_eq_of_sat_iff`
  (`:759`). Two `WellFormed` dictionaries with the same basis and the same
  solutions have the same `extend`, hence equal constants and equal
  coefficients row by row. Both follow from item 6 alone. Bland's identity
  between the objective rows of two dictionaries of a run
  (`c_s = c*_s + Σ c*_i a_is`) I checked on paper only: it is `sat_extend` on
  the first dictionary, `pivot_sat_iff` along the run, and
  `DictValue.value_add_mul` (`:706`).

One thing `row_eq_of_sat_iff` shows that the termination plan must respect:
the rows are equal as coefficient functions, not as maps (a zero key on one
side may be absent on the other). So termination has to count bases, not
dictionaries. That works, because the selections depend on the dictionary only
through coefficients and constants (`TwoPhase.lean:110`, `:141`).

**Change.** Replace the first design decision (`plan.md:40-42`) by:

> **Coefficients, not keys.** `WellFormed` says the coefficient is 0, not
> that the key is absent. The solver in fact maintains the stronger key-based
> property, but every consumer reads coefficients, and the coefficient form is
> what `evalLinear_congr` takes. Rows may still hold zero coefficients at
> non-basic variables.

### 8. The solver's dictionaries are `WellFormed`, and the hypotheses hold at every call of `pivot`

**Evidence, by reading.**

- *Initial dictionary.* `toTableauRow` keys each row by the slack variable of
  its own constraint or by a new artificial variable (`TwoPhase.lean:238-265`).
  Slack ids are above every variable of the system (`:309-312`, `:211`), and
  artificial ids above those (`:314-316`, `:240`), so no basic variable occurs
  in another row. `tableauInDictionaryForm` erases each row's own basic
  variable (`Util.lean:198`).
- *Phase-one objective row.* Built from the artificial rows with the
  artificial variables removed (`:292`), so its keys are non-basic; inserted
  under `finalMaxVar + 1`, which occurs nowhere (`:320`, `:332`).
- *After phase one.* Pivots preserve `WellFormed` (point 4). `dict.erase`
  (`:192`) and the `withoutKeys` map (`:204-205`) only remove.
- *Phase-two objective row* (`:416-433`, `:441`). A non-basic term contributes
  itself and a basic term contributes its row, which has coefficient 0 at
  every basic variable.
- *`hc0`.* `simplexPivot`: the ratio test returns only rows with `coeff < 0`
  (`:108-110`). `removeBasic`: the filter is `coeff != 0` (`:190`).
- *`hl`, `he`.* From `WellFormed` (point 4). The code tests neither.

Two facts about phase two that are not this branch's problem but shape the
statements of step (ii):

- With no artificial variables, `objectiveVar` is new in the phase-two
  dictionary, and `WellFormed` needs it absent from the objective. Only the
  reservation in `twoPhaseSimplex` ensures that (`:701-708`);
  `optimizeFeasibleSystem` on its own does not.
- With artificial variables, `FeasibleSystem.dict` still holds the phase-one
  objective row under `objectiveVar` (returned at `:346-352`; see the expected
  output at `Test/TwoPhase.lean:652-659`, row 9), and `:441` overwrites it.
  The phase-two statement is therefore about `dict.erase objectiveVar`.

**Evidence, by running.** `CallSites.lean` copies `simplexPivot`,
`removeBasic`, `removeArtificialBasics`, `runPhaseOne`,
`optimizeFeasibleSystem` and `twoPhaseSimplex` with checks added, and compares
each result with the real `twoPhaseSimplex`. Before every `pivot` it checks
`hrow`, `hc`, `c ≠ 0`, `hl`, `he` and `WellFormed`; it also checks
`WellFormed` after every pivot, after `tableauInDictionaryForm`, after each
objective row is inserted, after each erased row, and on the returned
dictionary.

| | Test file (137 cases) | Extra (8 cases) |
|---|---|---|
| results differing from the real solver | 0 | 0 |
| pivots: phase one / `removeBasic` / phase two | 132 / 1 / 102 | 14 / 1 / 10 |
| rows erased by `removeBasic` | 2 | 8 |
| dictionaries checked | 856 | 93 |
| violations | none | none |

The 137 cases are every `twoPhaseSimplex` case of `Test/TwoPhase.lean`. The
8 extra cases are mine (equations with zero right-hand side, redundant
equations), written to reach `removeBasic`.

This is a test, not a proof, and it is thin at one site: `removeBasic`'s
pivot ran twice in all. The reading above is the argument for that site.

**Change.** None.

### 9. minor: `d.Sat x` needs the type to be written `Dict`

**Evidence.** `Notation.lean`. `d.Sat x` works for `d : Dict`, for
`pivot.updatedRows …` and for `fs.dict`. It fails for `(d.insert v row).Sat x`
and `(d.erase v).Sat x`, also with a `(… : Dict)` ascription: these terms have
type `TreeMap Var DictValue compare`, and Lean looks for `Std.TreeMap.Sat`.
`Dict.Sat (d.insert v row) x` works. The later statements about
`TwoPhase.lean:192`, `:204`, `:332` and `:441` are all of this shape. The same
holds for `WellFormed` and `extend`.

**Change.** No change to the definitions. Add to the plan, after the
definitions: "On the result of a map operation write
`Dict.Sat (d.insert v row) x`; dot notation finds `Sat` only on a term whose
type is written `Dict`."

---

## Coverage

### 10. should: six lemmas that belong on this branch

All proved in `Pivot.lean`. The first two are needed for item 5 on this branch
in any case; the point is to make them named deliverables with fixed
statements instead of steps inside a proof.

| Lemma | Statement | Needed by | Line |
|---|---|---|---|
| `coeff_pivotEnteringRow` | `coeff (pivot.pivotEnteringRow l e row c).varMapSum v = (if v = l then -1 else if v = e then 0 else coeff row.varMapSum v) / (-c)` | item 5; (iii) | 120 |
| `coeff_substitute` | `coeff (pivot.substitute e p r).varMapSum v = coeff r.varMapSum e * coeff p.varMapSum v + (if v = e then 0 else coeff r.varMapSum v)` | item 5; (iii) | 145 |
| `pivotEnteringRow_constant` | `(pivot.pivotEnteringRow l e row c).constant = row.constant / (-c)` | (i) | 117 |
| `substitute_constant` | `(pivot.substitute e p r).constant = r.constant + coeff r.varMapSum e * p.constant` | (i), (iii) | 134 |
| `DictValue.value_single` | `row.value (fun v => if v = e then t else 0) = row.constant + coeff row.varMapSum e * t` | (i) ray; (iii) | 712 |
| `DictValue.value_add_mul` | `row.value (fun v => x v + t * w v) = row.value x + t * evalLinear row.varMapSum w` | (iii) | 706 |

No hypothesis on any of them. The last two belong in `Dict.lean`, the first
four in `Pivot.lean`.

The three examples of the brief:

- *The row of the objective variable after a pivot.* Item 2 gives the row
  (`d'[z]? = d[z]?.map (pivot.substitute e p)`, as `z ≠ e` and `z ≠ l`); the
  first four lemmas above give its content. Nothing more is needed.
- *How a row's constant changes.* `substitute_constant` and
  `pivotEnteringRow_constant`; together, `pivot_constant` (`:724`): a row
  `r` other than the leaving one ends with constant
  `r.constant + coeff r.varMapSum e * (row.constant / (-c))`. Feasibility
  under the ratio test, the objective increase, and "a degenerate pivot
  changes no constant" are each one inequality from this. Those stay in step
  (i), as the plan says.
- *The coefficient of the leaving variable in the objective row.* An instance
  of the first two lemmas: `coeff_substitute_leaving` (`:740`) gives
  `coeff r.varMapSum e / c`. The Bland argument as I traced it does not use
  this fact; it uses "a nonzero objective coefficient means non-basic", which
  is `WellFormed`. I would not make it a deliverable.

**Change.** Add the six rows of the table to the plan as item 8, "Coefficients
and constants", with these statements.

### 11. Needed later, and not on this branch

Recorded so that the next plans can start from them. No change to this plan.

| What | For | Status |
|---|---|---|
| `Dict.extend_eq_of_sat_iff`, `Dict.row_eq_of_sat_iff`: a `WellFormed` dictionary is determined by its basis and its solutions | (iii) | proved from item 6 alone (`Pivot.lean:750`, `:759`) |
| `pivot` introduces no variable: `mem_pivotEnteringRow` (an iff), `mem_substitute` | (iii), the finite set of bases | proved (`:642`, `:647`); key-level, unrelated to `Sat` |
| `Sat` and `WellFormed` under `insert`, `erase` and the `withoutKeys` map | (ii), `TwoPhase.lean:192`, `:204`, `:332`, `:441` | not attempted |
| the ratio test's result is a row with `coeff < 0`; feasibility kept; objective increases | (i) | not attempted |
| `pivot` succeeds at every call site | termination: `Terminates` in `SpecTermination.lean` on `proof/linear-expr` asks for `some result`, so no `impossible` error may be reached | the `←` direction of item 1 is enough |

---

## Scope

### 12. optional: nothing to split, one small cut

The branch is small. Items 1 to 7 with every helper lemma are about 400 lines
in `Pivot.lean:1-416`, in scratch style. The split into `Dict.lean` and
`Pivot.lean` is right, and `Dict.lean` does not depend on `pivot`.

The two exact-message error lemmas of item 1 have no consumer that I can find:
`solve` discards the error (`TwoPhase.lean:719-720`), and termination needs
only that `pivot` succeeds, which is the `←` direction of the inversion. They
are six lines each (`Pivot.lean:75`, `:81`) and harmless.

**Change.** Optional: drop "And the two error cases, each with its exact
message" from item 1.

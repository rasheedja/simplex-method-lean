# Plan: lemmas about linear expressions and the map helpers

Branch `proof/linear-expr`, stacked on `port/two-phase`. First proof branch.

## Intention

Every later proof (pivot preserves solutions, phase one, phase two, the
transforms) is about what a coefficient map *means*: `evalLinear m x`, defined
in `Spec.lean` as a fold. The solver never touches that fold; it edits maps
with `insert`, `erase`, `map`, `filter`, `alter` and the `Util.lean` stand-ins.
This branch proves, once, how `evalLinear` responds to each of those edits, so
that no later proof unfolds `evalLinear`, `foldl`, `toList` or a `Util`
stand-in again.

No algorithm changes. `Spec.lean`, `SpecTermination.lean` and
`Solver/TwoPhase.lean` are not edited. `Util.lean` is edited only for the one
docstring sentence below.

## Design: the coefficient function

Define

```lean
/-- The coefficient of `var` in the expression: 0 when absent. -/
def coeff (expr : VarLitMapSum) (var : Var) : SimplexNum := expr.getD var 0
```

and prove the **master lemma**: `evalLinear` depends only on `coeff`.

```lean
theorem evalLinear_congr_coeff (a b : VarLitMapSum) (x : Assignment)
    (h : ∀ var, coeff a var = coeff b var) : evalLinear a x = evalLinear b x
```

Suggested route: for any list `vars` without duplicates that contains every
key of `expr`, `evalLinear expr x = (vars.map (fun v => coeff expr v * x v)).sum`;
then take the same `vars` (for instance the merged keys) for `a` and `b`.
`SpecSanity.lean` already has `evalLinear_eq_sum`, `evalLinear_insert`,
`evalLinear_congr`, `perm_sum_eq`; lift or reuse them (import `SpecSanity`,
do not copy).

With the master lemma, each edit lemma is: compute `coeff` of the edited map
pointwise (a `getElem?`/`getD` fact from `Std`), then conclude by arithmetic.
An explicit zero coefficient and an absent key are the same to `coeff`, which
is exactly the freedom the solver uses.

## Deliverables

### `Linear/Simplex/Proofs/MapLemmas.lean` : the stand-ins, with no arithmetic

Lookup and membership for every `Util.lean` stand-in, so nothing downstream
unfolds them. The `Util` reviewer proved most of these in
`docs/process/port-algorithm/review-scratch/Prove.lean` and `Probe.lean`; lift
them.

- `insertWith`: lookup at the same key, at another key; membership.
- `withoutKeys`, `restrictKeys`: lookup; membership.
- `keysSet`: membership iff the map has the key. `unions`: membership iff some
  set has it.
- `combineVarLitMapSums`: lookup is `a`'s value, `b`'s value, or their sum;
  membership iff in `a` or in `b`.
- `foldVarLitMap`: membership iff in some map of the list.
- `mapAccumL`: the two equations, output length, and
  `mapAccumL f s (xs ++ ys)`. `mapAccumLM` in `Except`: the two equations, and
  if it returns `.ok (s', ys)` then `ys.length = xs.length`.
- `minimumBy`: `none` iff the list is empty; the result is a member; for a
  `lt` that is a strict total order on the elements (state the hypotheses
  needed precisely), no element is `lt` the result.
- `signum`: `signum q = 0 ↔ q = 0`; `signum q = 1 ↔ 0 < q`;
  `signum q = -1 ↔ q < 0`; and `signum a ≠ signum b` unfolded into the sign
  cases the phase-one proof needs (`r ≠ 0`, `c = 1 ∨ c = -1`).

### `Linear/Simplex/Proofs/LinearExpr.lean` : what edits do to the value

All about `coeff` and `evalLinear`, for `x : Assignment`:

1. `coeff` of: `∅`, `insert`, `erase`, `map (fun _ c => f c)` when `f 0 = 0`
   is needed or not (say which), `filter`, `alter`, `insertWith (· + ·)`,
   `withoutKeys`, `restrictKeys`, `combineVarLitMapSums`, `foldVarLitMap`.
   Also `coeff expr var = 0` when `var ∉ expr`.
2. The master lemma, and `evalLinear ∅ x = 0`.
3. Value under edits:
   - `evalLinear (expr.insert v c) x = evalLinear expr x + (c - coeff expr v) * x v`
   - `evalLinear (expr.erase v) x = evalLinear expr x - coeff expr v * x v`
   - `evalLinear (expr.map (fun _ c => k * c)) x = k * evalLinear expr x`, and
     the forms the solver actually writes: `fun _ c => c * k`,
     `fun _ c => c / k`, `fun _ c => -c`, `fun _ c => (-c) / k`
     (division is multiplication by the inverse; no `k ≠ 0` hypothesis is
     needed for these as stated, check and say so).
   - `evalLinear (combineVarLitMapSums a b) x = evalLinear a x + evalLinear b x`
   - `evalLinear (foldVarLitMap ms) x = (ms.map (evalLinear · x)).sum`
   - `evalLinear (insertWith (· + ·) v c expr) x = evalLinear expr x + c * x v`
   - `evalLinear expr x = evalLinear (withoutKeys expr ks) x + evalLinear (restrictKeys expr ks) x`
   - `evalLinear (withoutKeys expr ks) x = evalLinear expr x` when
     `∀ v ∈ ks, x v = 0` (artificial variables at zero), and when
     `∀ v ∈ ks, coeff expr v = 0`.
   - a `filter` version of the last two if it falls out.
4. Value under a change of assignment:
   - `evalLinear expr x = evalLinear expr y` when `x` and `y` agree on every
     key of `expr` (this is `evalLinear_congr`; restate with `coeff`:
     agreement wherever `coeff expr v ≠ 0` suffices).
   - for `x' = fun v => if v = w then a else x v`:
     `evalLinear expr x' = evalLinear expr x + coeff expr w * (a - x w)`,
     hence unchanged when `w ∉ expr`.
   - linearity in the assignment:
     `evalLinear expr (fun v => x v + t * d v) = evalLinear expr x + t * evalLinear expr d`
     (the unboundedness proof walks along a ray).
5. `assignmentOf`: of `∅`, `insert`, `erase`, `restrictKeys`; and
   `assignmentOf m = coeff m` as functions (they are the same `getD`), so the
   lemmas of item 1 transfer.

Names follow the `Std` style (`evalLinear_insert`, `coeff_erase`, ...).
Mark as `@[simp]` only lemmas that are safe rewrite rules (left side more
complex than the right, no hypotheses that `simp` cannot discharge); list in
the report which are `simp` and why.

### `Util.lean`

Add to the docstring of `tableauInDictionaryForm` one sentence: a basic
coefficient of 0 gives zeros here where the Haskell throws (deferred nit from
the `Util` review). No other change.

### Wiring

`Linear.lean` imports the two new modules. They build as part of the default
target.

## Rules

- Lean 4.36.0, core and `Std` only. Arithmetic goals over `Rat` go to `grind`
  or `omega`/`simp` as appropriate. **Mathlib is not added on this branch.**
  If a lemma looks impractical without it, stop and report which and why; the
  owner has allowed Mathlib, but adding it is the orchestrator's decision.
- No `sorry`, no `axiom`, no `native_decide`, no `unsafe`, no `partial`.
  `#print axioms` of every theorem shows at most `propext`,
  `Classical.choice`, `Quot.sound`.
- No statement in this plan is weakened silently. If a statement is false as
  written (for example needs a hypothesis), fix it, and list every such change
  in the report with the counterexample.
- No warnings (unused variables, unused `simp` arguments, deprecations).
- Proofs should be robust rather than short: prefer `simp only [...]` with
  named lemmas over bare `simp` where a bare `simp` is slow or fragile.
- The `Util` review's notes apply: files that mention
  `Std.TreeMap ConstraintKey _` must open `Linear.Simplex`; write
  `Std.TreeSet Var compare` when a statement applies `++` to a set binder; the
  `alter` bodies of `insertWith`/`combineVarLitMapSums` use anonymous
  matchers, so restate with `exact`/`refine` rather than `rw` where needed.

## Out of scope

Anything about dictionaries, pivoting, feasibility or the solver. Those start
in the next branch, on top of these lemmas.

## Verification

`nix develop -c lake build` and `nix develop -c lake build Test` from a clean
build directory: no errors, no warnings. Whole-word `grep` for `sorry`,
`axiom`, `native_decide`, `unsafe`, `partial` in `Linear/`: no hits. A scratch
file with `#print axioms` for every theorem of the two modules, output kept in
`docs/process/proof-linear-expr/axioms.out`. The orchestrator reruns these.

## Report

`docs/process/proof-linear-expr/report.md`: every theorem with its final
statement; every deviation from the statements above and why; which are
`simp`; what was hard; build results (build last). No git writes.

---

# Revision 2: changes agreed in plan review round 1

Every point of `plan-review-round1.md` is accepted as proposed. **Where this
section and the text above differ, this section wins.** The review file holds
the exact statements; they are deliverables as written there.

1. **Spine (point 1).** The spine is `bound` and `evalLinear_eq_sum_range`,
   from which follow the four coefficientwise lemmas `evalLinear_congr_coeff`,
   `evalLinear_add_of_coeff`, `evalLinear_mul_of_coeff`,
   `evalLinear_single_of_coeff`. Each edit lemma is then `coeff` pointwise plus
   one of the four. Item 2 of the deliverables is: `bound`,
   `evalLinear_eq_sum_range`, the four lemmas, `evalLinear ∅ x = 0`, and
   `evalLinear_eq_zero_of_coeff`.
2. **Pinned statements (point 2).** `coeff_map` (with `f 0 = 0`), `coeff_map'`
   (membership form), `coeff_filter`, and `minimumBy_not_lt` with exactly the
   hypotheses irreflexive and transitive.
3. **`signum` (point 3).** The last clause of the `signum` bullet is replaced
   by `signum_eq_signum_iff` and `div_nonneg_of_signum_eq`.
4. **Added deliverables (point 4).** In `LinearExpr.lean`: (a) the three
   `coeff`-from-lookup lemmas; (b) `minKey?_filter_eq_some` and
   `minKey?_filter_eq_none`, replacing the vague "`filter` version" line;
   (c) `foldr_eq_add_evalLinear`, and `evalLinear_eq_sum` as a stated part of
   the library; (d) `toList_all_eq_zero_iff` and `evalLinear_eq_zero_of_coeff`;
   (e) the singleton lemma; (f) a section of named list-sum lemmas over `Rat`
   (`sum_map_add`, `sum_map_mul_left`, `sum_map_eq_zero`, `sum_map_single`);
   (g) `evalLinear_map_of_linear`. In `MapLemmas.lean`: (h) `withoutKeys` and
   `restrictKeys` lookup and membership stated generically in `α β cmp` (they
   are applied to dictionaries too); (i) `mapAccumLM_cons_eq_ok`.
   The intention is softened accordingly: later proofs do not unfold
   `evalLinear` or a `Util` stand-in; a proof about a fold over an expression
   uses `foldr_eq_add_evalLinear` or `evalLinear_eq_sum`.
5. **Names (point 6).** New lemmas take the plain names in
   `namespace Linear.Simplex`. Files under `Proofs/` do not `open SpecSanity`
   and refer to its lemmas qualified. The report lists the three clashing name
   pairs (`evalLinear_insert`, `evalLinear_empty`, `evalLinear_congr`).
6. **Tactics (point 7).** `Rat` identities and inequalities go to `grind`
   (after `simp only` has exposed them) or to named `Rat.*` lemmas; `omega` is
   for `Nat`; `simp` and `decide` do not close `Rat` arithmetic.
7. **Small (point 9).** `SpecTermination.lean` is not on this branch yet;
   ignore the mention. `SpecSanity.lean` is imported and not edited.

The reviewer's scratch files (`scratch/Master.lean`, `Edits.lean`,
`Helpers.lean`) and the `Util` reviewer's
(`../port-algorithm/review-scratch/Prove.lean`, `Probe.lean`) contain working
proofs of nearly every deliverable. The implementor's job is to turn them into
a well-organised library: lift, name consistently, state generically where
agreed, decide `simp` attributes, document, and fill what is missing. Point 5
of the review ("coverage that belongs in later branches") is not for this
branch.

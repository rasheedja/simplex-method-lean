# Implementation report: `simplexPivot` terminates (branch `proof/bland`)

**Status: done.** The library now proves

```lean
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

in `Linear/Simplex/Proofs/SimplexPivotTermination.lean`, on the three standard
axioms, with no `sorry`. All 44 statements and all 6 definition bodies are the
scratch's, unchanged. No statement was weakened, and none was adjusted in
form. The four stages each built with no warning. No git write was made, so
the four commits are still to be cut; the last section says how.

## What was checked

All of this was run on the final tree, after `lake clean`.

| Check | Result |
| --- | --- |
| `nix develop -c lake build` | success, 62 jobs, 30 modules built, no Lean warning (`impl-check/build.log`) |
| `nix develop -c lake build Test` | success, 18 jobs, no Lean warning (`impl-check/build-test.log`) |
| Whole-word search for `sorry`, `axiom`, `native_decide`, `unsafe`, `partial` in `Linear/` and `Linear.lean` | no hit |
| `impl-check/Compose.lean` (Revision 2 item 5) | exit 0, no output (`impl-check/Compose.out` is empty) |
| `impl-check/Axioms.lean`, `#print axioms` for all 44 new theorems, into `axioms.out` | 43 depend on `propext`, `Classical.choice`, `Quot.sound`; `exists_max_lt` on `propext`, `Quot.sound`; nothing else |
| Statements and definition bodies against `scratch/Bland.lean`, by script, whitespace normalised | 44 of 44 theorems and 6 of 6 definitions identical |
| Doc comment on every definition and theorem of the two new files, by script | 46 of 46 |
| Bare `simp`, `unfold`, attributes, `set_option` other than `autoImplicit false` in the two new files | none |
| Imports | `Bland.lean` imports `Linear.Simplex.Proofs.SimplexPivot` only; `SimplexPivotTermination.lean` imports `Linear.Simplex.Proofs.Bland` only |

The only "warning" in the two logs is nix's own "Git tree ... is dirty".

Each stage was also built when it was finished (`lake build` and
`lake build Test`): 58, 60, 60 and 62 jobs, no warning. `stage-notes.md` has
one paragraph per stage.

One thing to know about the searches: in this shell `grep` is a function that
does not list files in argument order. The banned-word search and every count
above were made with `command grep` or with Python.

## What is in the tree

| File | Change |
| --- | --- |
| `Linear/Simplex/Proofs/MapLemmas.lean` | +29 lines: section `RatMulSign`, heading "Signs of a product on `Rat`", between `end RatOrder` and the `signum` heading |
| `Linear/Simplex/Proofs/LinearExpr.lean` | +31 lines: section `PositiveTerm` directly after `evalLinear_nonpos`; section `LeastKey` directly after `minKey?_filter_eq_none` |
| `Linear/Simplex/Proofs/Bland.lean` | new, 721 lines (module doc 210): 3 definitions, 27 theorems |
| `Linear/Simplex/Proofs/SimplexPivotTermination.lean` | new, 370 lines (module doc 110): 3 definitions, 13 theorems |
| `Linear.lean` | +2 import lines after the last import, `Bland` then `SimplexPivotTermination` |

Nothing else under `Linear/` or `Test/` was edited. In particular
`Proofs/Termination.lean`, `Proofs/Sound.lean`, `Proofs/SimplexPivot.lean`,
`Proofs/Dict.lean`, `Proofs/Feasible.lean`, `Proofs/Pivot.lean` and
`Proofs/Fuel.lean` are untouched, and so are the contents lists in the
headers of `MapLemmas.lean` and `LinearExpr.lean`. `scratch/Bland.lean` is
not edited and, as the plan expects, no longer compiles against the library.

Written under `docs/process/proof-bland/`: `stage-notes.md`, `report.md`,
`axioms.out`, `impl-check/` (`Compose.lean`, `Compose.out`, `Axioms.lean`,
the two build logs) and `impl-stages/` (see the last section).

## Definitions and theorems, with their final statements

### Shared files (stage 1)

`Proofs/MapLemmas.lean`, section `RatMulSign`:

```lean
theorem not_mul_pos_of_pos_of_neg {a b : SimplexNum} (ha : 0 < a) (hb : b < 0) :
    ¬ 0 < a * b

theorem neg_of_mul_pos_of_nonpos {a b : SimplexNum} (h : 0 < a * b) (ha : a ≤ 0) :
    a < 0 ∧ b < 0
```

`Proofs/LinearExpr.lean`, sections `PositiveTerm` and `LeastKey`:

```lean
theorem exists_mul_pos_of_evalLinear_pos (expr : VarLitMapSum) (x : Assignment)
    (h : 0 < evalLinear expr x) : ∃ v, 0 < coeff expr v * x v

theorem le_of_minKey?_filter_eq_some (expr : VarLitMapSum) (p : Var → SimplexNum → Bool)
    (k : Var) (h : (expr.filter p).minKey? = some k) (v : Var) (c : SimplexNum)
    (hc : expr[v]? = some c) (hp : p v c = true) : k ≤ v
```

### `Proofs/Bland.lean`

Section "The direction of a ray, and Bland's identity" (stage 2).
`Dict.direction` is marked "For the proofs of this file only."

```lean
def Dict.direction (dict : Dict) (e : Var) : Assignment :=
  fun var => match dict[var]? with
    | some row => coeff row.varMapSum e
    | none => if var = e then 1 else 0

theorem Dict.direction_of_getElem?_eq_some (d : Dict) (e : Var) {v : Var} {row : DictValue}
    (h : d[v]? = some row) : d.direction e v = coeff row.varMapSum e

theorem Dict.direction_of_not_mem (d : Dict) (e : Var) {v : Var} (hv : v ∉ d) :
    d.direction e v = if v = e then 1 else 0

theorem Dict.extend_single_eq_add_mul (d : Dict) (e : Var) (t : SimplexNum) :
    d.extend (fun w => if w = e then t else 0)
      = fun v => d.extend (fun _ => 0) v + t * d.direction e v

theorem Dict.coeff_eq_evalLinear_direction {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (e : Var) :
    coeff r₁.varMapSum e = evalLinear r₂.varMapSum (d₁.direction e)

theorem Dict.exists_mul_direction_pos {d₁ d₂ : Dict} (h₁ : d₁.WellFormed)
    (hsat : ∀ x, d₁.Sat x → d₂.Sat x) {z e : Var} {r₁ r₂ : DictValue}
    (hr₁ : d₁[z]? = some r₁) (hr₂ : d₂[z]? = some r₂) (hpos : 0 < coeff r₁.varMapSum e) :
    ∃ v, 0 < coeff r₂.varMapSum v * d₁.direction e v
```

Section "One pivoting iteration of the loop" (stage 2). `PivotStep` is marked
"For the proofs of `Proofs/Bland.lean` and
`Proofs/SimplexPivotTermination.lean` only." From `PivotStep.entering` on,
the section has `variable {z e l : Var} {d d' : Dict}`.

```lean
theorem le_of_coeff_pos_of_minKey?_filter_eq_some {expr : VarLitMapSum} {e : Var}
    (h : (expr.filter (fun _ c => c > 0)).minKey? = some e) {v : Var} (hv : 0 < coeff expr v) :
    e ≤ v

def PivotStep (z : Var) (d : Dict) (e l : Var) (d' : Dict) : Prop :=
  ∃ rowz, d[z]? = some rowz ∧ (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? = some e ∧
    simplexPivot.ratioTest z d e = some l ∧ pivot l e d = .ok d'

theorem PivotStep.entering (h : PivotStep z d e l d') :
    ∃ rowz, d[z]? = some rowz ∧ 0 < coeff rowz.varMapSum e ∧
      ∀ v, 0 < coeff rowz.varMapSum v → e ≤ v

theorem PivotStep.leaving (h : PivotStep z d e l d') :
    l ≠ z ∧ ∃ row, d[l]? = some row ∧ coeff row.varMapSum e < 0 ∧ 0 ≤ row.constant ∧
      ∀ (v : Var) (r : DictValue), v ≠ z → d[v]? = some r → coeff r.varMapSum e < 0 →
        0 ≤ r.constant →
        row.constant / (-coeff row.varMapSum e) ≤ r.constant / (-coeff r.varMapSum e) ∧
        (row.constant / (-coeff row.varMapSum e) = r.constant / (-coeff r.varMapSum e) →
          l ≤ v)

theorem PivotStep.mem_iff (h : PivotStep z d e l d') (v : Var) :
    v ∈ d' ↔ v = e ∨ (v ∈ d ∧ v ≠ l)

theorem PivotStep.leaving_mem (h : PivotStep z d e l d') : l ∈ d

theorem PivotStep.entering_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : e ∉ d

theorem PivotStep.entering_mem (h : PivotStep z d e l d') : e ∈ d'

theorem PivotStep.leaving_not_mem (hwf : d.WellFormed) (h : PivotStep z d e l d') : l ∉ d'

theorem PivotStep.feasible (hf : d.Feasible z) (h : PivotStep z d e l d') : d'.Feasible z

theorem PivotStep.sat_iff (hf : d.Feasible z) (h : PivotStep z d e l d') (x : Assignment) :
    d'.Sat x ↔ d.Sat x

theorem PivotStep.constants (hf : d.Feasible z) (h : PivotStep z d e l d') :
    ∃ rowz rowz' rowe', d[z]? = some rowz ∧ d'[z]? = some rowz' ∧ d'[e]? = some rowe' ∧
      0 < coeff rowz.varMapSum e ∧ 0 ≤ rowe'.constant ∧
      rowz'.constant = rowz.constant + coeff rowz.varMapSum e * rowe'.constant

theorem PivotStep.objective_le (hf : d.Feasible z) (h : PivotStep z d e l d') :
    d.extend (fun _ => 0) z ≤ d'.extend (fun _ => 0) z

theorem PivotStep.extend_zero_eq (hf : d.Feasible z) (h : PivotStep z d e l d')
    (hobj : d'.extend (fun _ => 0) z = d.extend (fun _ => 0) z) :
    d'.extend (fun _ => 0) = d.extend (fun _ => 0)
```

Section "Runs" (stage 3). `IsRun` carries the same mark as `PivotStep`. The
section has `variable {z : Var} {n : Nat} {D : Nat → Dict} {E L : Nat → Var}`.

```lean
def IsRun (z : Var) (n : Nat) (D : Nat → Dict) (E L : Nat → Var) : Prop :=
  ∀ k, k < n → PivotStep z (D k) (E k) (L k) (D (k + 1))

theorem IsRun.feasible (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n) :
    (D k).Feasible z

theorem IsRun.sat_iff (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {k : Nat} (hk : k ≤ n)
    (x : Assignment) : (D k).Sat x ↔ (D 0).Sat x

theorem IsRun.objective_le (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {a b : Nat}
    (hab : a ≤ b) (hb : b ≤ n) :
    (D a).extend (fun _ => 0) z ≤ (D b).extend (fun _ => 0) z

theorem IsRun.mem_of_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → L k ≠ v) (hv : v ∈ D a) : v ∈ D b

theorem IsRun.not_mem_of_not_mem (hrun : IsRun z n D E L) {v : Var} {a b : Nat} (hab : a ≤ b)
    (hb : b ≤ n) (hstay : ∀ k, a ≤ k → k < b → E k ≠ v) (hv : v ∉ D a) : v ∉ D b

theorem IsRun.shift (hrun : IsRun z n D E L) {i m : Nat} (h : i + m ≤ n) :
    IsRun z m (fun k => D (i + k)) (fun k => E (i + k)) (fun k => L (i + k))

theorem exists_max_lt (f : Nat → Nat) {n : Nat} (hn : 0 < n) :
    ∃ q, q < n ∧ ∀ k, k < n → f k ≤ f q
```

Section "No basis occurs twice in a run" (stage 3), with the same `variable`
line.

```lean
theorem IsRun.basis_ne (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hn : 0 < n) :
    ¬ ∀ v, v ∈ D 0 ↔ v ∈ D n

theorem IsRun.basis_ne_of_lt (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) {i j : Nat}
    (hij : i < j) (hj : j ≤ n) : ¬ ∀ v, v ∈ D i ↔ v ∈ D j
```

### `Proofs/SimplexPivotTermination.lean` (stage 4)

Section "The bases of a run are subsets of a fixed finite set".
`Dict.VarsBelow` is not internal: the module doc lists it under "The
definitions a reader has to trust". `basisCode` is marked "For the proofs of
this file only." and has the doc comment of Revision 2 item 2.

```lean
def Dict.VarsBelow (N : Nat) (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    var < N ∧ ∀ w, w ∈ row.varMapSum → w < N

theorem exists_bound_of_list (rows : List (Var × DictValue)) :
    ∃ N, ∀ p, p ∈ rows → p.1 < N ∧ keyBound p.2.varMapSum ≤ N

theorem Dict.exists_varsBelow (d : Dict) : ∃ N, d.VarsBelow N

theorem Dict.VarsBelow.lt_of_mem {N : Nat} {d : Dict} (hN : d.VarsBelow N) {v : Var}
    (hv : v ∈ d) : v < N

theorem pivot_varsBelow {l e : Var} {d d' : Dict} {N : Nat} (hN : d.VarsBelow N)
    (h : pivot l e d = .ok d') : d'.VarsBelow N

theorem IsRun.varsBelow {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hN : (D 0).VarsBelow N) {k : Nat} (hk : k ≤ n) :
    (D k).VarsBelow N

def basisCode (d : Dict) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * basisCode d n + if n ∈ d then 1 else 0

theorem basisCode_lt (d : Dict) (n : Nat) : basisCode d n < 2 ^ n

theorem mem_iff_of_basisCode_eq {d d' : Dict} {n : Nat} (h : basisCode d n = basisCode d' n)
    {v : Var} (hv : v < n) : v ∈ d ↔ v ∈ d'

theorem not_injective_of_lt {M : Nat} (f : Nat → Nat) (hlt : ∀ k, k ≤ M → f k < M)
    (hinj : ∀ i j, i < j → j ≤ M → f i ≠ f j) : False

theorem IsRun.length_lt {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hN : (D 0).VarsBelow N) : n < 2 ^ N
```

Section "`simplexPivot` terminates". `seqCons` is marked "For the proofs of
this file only."

```lean
def seqCons {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | k + 1 => f k

theorem pivot_ne_outOfFuel (l e : Var) (d : Dict) : pivot l e d ≠ .error .outOfFuel

theorem exists_isRun_of_outOfFuel {fuel : Nat} {z : Var} {d : Dict}
    (h : simplexPivot fuel z d = .error .outOfFuel) :
    ∃ (D : Nat → Dict) (E L : Nat → Var), D 0 = d ∧ IsRun z fuel D E L

theorem simplexPivot_terminates_of_varsBelow {z : Var} {d : Dict} {N : Nat} (hf : d.Feasible z)
    (hz : z ∈ d) (hN : d.VarsBelow N) : ∃ r, simplexPivot (2 ^ N) z d = .ok r

theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r
```

## Deviations from the plan and the brief

Nothing mathematical. In order of how much a reviewer may care:

1. **No commits.** The brief forbids git writes and also asks for the plan's
   four commits. I produced four stages of the working tree and built each.
   The staging is the plan's table (`Bland.lean` over stages 2 and 3,
   `SimplexPivotTermination.lean` in stage 4). The brief's numbered list puts
   `Bland.lean` in item 2 and `SimplexPivotTermination.lean` in items 3 and
   4; I read that as shorthand for the plan's table, since the brief says
   "the plan's four commits".
2. **"What is proved", not "The main theorems", in `Bland.lean`.** Revision 2
   item 3 wants both module docs to say that no main theorem mentions
   `PivotStep` and `IsRun`. The headline result of `Bland.lean`,
   `IsRun.basis_ne_of_lt`, is stated with `IsRun`, and Bland's identity with
   `Dict.direction`. So that module doc calls its two quoted statements
   steps of the termination proof, and "main theorem" means the two theorems
   of `SimplexPivotTermination.lean`. If the reviewer would rather call
   `IsRun.basis_ne_of_lt` a main theorem, the marking sentence has to change
   with it.
3. **An empirical figure in a doc comment.** As Revision 2 item 3 asks, the
   doc comment of `simplexPivot_terminates_of_varsBelow` says `2 ^ N` is not
   a cost and cites the review's evaluation: 6.96 million dictionaries, the
   longest run 13 pivots. The planner's earlier sanity run reports a longer
   one, 16 pivots, on larger random dictionaries
   (`planner-report.md`). The comment names the review's evaluation, so it is
   true as written, but "13" is not the longest run ever observed. Dropping
   the sentence costs nothing.
4. **Longer files than estimated.** `Bland.lean` is 721 lines against the
   plan's 580, and `SimplexPivotTermination.lean` 370 against 290. The
   difference is the module docs: the brief asks that they explain the
   argument to a reader who is not a Lean expert, and `Bland.lean` has the
   five steps of the no-repeat argument in full. The code is the scratch's
   length. Each stage adds under 500 lines.
5. **No heading on the two sections of `LinearExpr.lean`.** The plan gives a
   heading for `RatMulSign` only. `PositiveTerm` and `LeastKey` sit inside
   the headed parts "The coefficientwise lemmas" and "Folds and tests over
   the entries of an expression", which already describe them.
6. **Doc comments extended.** The scratch's doc comments are kept. Besides
   the marks and the corrected comment of `basisCode`, a sentence was added
   to nine of them to say what the lemma is for or where it is used:
   `exists_mul_pos_of_evalLinear_pos`, `le_of_minKey?_filter_eq_some`,
   `le_of_coeff_pos_of_minKey?_filter_eq_some`, `exists_max_lt`,
   `IsRun.basis_ne` (the notation of its comments), `IsRun.basis_ne_of_lt`,
   `pivot_varsBelow`, `exists_isRun_of_outOfFuel` and
   `simplexPivot_terminates`.
7. **One proof differs from the scratch**: `not_mul_pos_of_pos_of_neg` has
   the one-line proof from `Rat.mul_pos_iff_of_pos_left` (Revision 2 item
   6). Every other proof is the scratch's, character for character.
8. **Module doc of `Bland.lean` written twice.** The stage 2 file has a
   module doc for the first half only (title "Bland's rule: the identity, and
   one iteration of the loop"); stage 3 replaces it. This keeps the stage 2
   commit true of its own content.

## Sentences in other files that are now out of date

None of these files was edited. Line numbers are at d9a5086.

**False once this lands** (Revision 2 item 4; for the final branch):

- `Proofs/Termination.lean` line 4, the title: "No impossible state;
  termination, given that `simplexPivot` stops".
- `Proofs/Termination.lean` lines 7 to 8: "It proves two things, and leaves
  one open."
- `Proofs/Termination.lean` lines 39 to 57, the section "What is not
  proved": "it is not proved in this development yet. So `Terminates solve`
  and `Correct solve` are not theorems here: they are conclusions of two
  implications whose hypothesis is open." The last paragraph of the section
  (the three definitions a reader of the conditional theorems has to read)
  stays true of those two theorems, and ends "they leave the statement when
  the hypothesis is proved", which is now the case.
- `Proofs/Termination.lean` lines 134 to 135, the doc comment of
  `terminates_of_simplexPivot`: "it is not proved in this development yet."
- `Proofs/Sound.lean` lines 46 to 47, in "What is not proved": "it answers
  every problem with some fuel provided `simplexPivot` stops, which is not
  proved yet."

The section heading at `Termination.lean` line 112 and the doc comment at
line 173 ("given that `simplexPivot` stops") still describe the two
conditional theorems correctly.

**Imprecise, found while reading** (not in the plan's list):

- `Proofs/SimplexPivot.lean` lines 71 to 74 and 324 to 325 say that the last
  conjunct of `simplexPivot_step` (the objective constant does not decrease)
  is there "for the termination proof". The termination proof does not use
  it. It needs the exact growth, "by the coefficient of `e` times the step",
  to conclude that an iteration with an unchanged objective value has a step
  of length 0, and `PivotStep.constants` takes that from `pivot_constant`.
  Of `simplexPivot_step` it uses the first three conjuncts. The other fact
  those lines name, the tie-break of `ratioTest_eq_some`, is used, in
  `PivotStep.leaving`.

**Contents lists not updated**, as the plan says (the orchestrator merges
them):

- `Proofs/MapLemmas.lean`: the list has no bullet for the new section. A
  bullet in its style: "Signs of a product on `Rat`: a positive times a
  negative number is not positive, and a positive product with a
  non-positive first factor has two negative factors. Not about a stand-in;
  the termination proof reads the sign of a product of two coefficients, and
  `grind` does not decide it."
- `Proofs/LinearExpr.lean`: the existing bullets "the lemmas that give the
  sign of a value from the signs of its terms" and "`minKey?` of a `filter`"
  cover the two additions.

## What was hard

Little, because the proof existed and compiled on this base. Every proof
went through unchanged at every stage; no build failed.

- **The wording of the marks** (deviation 2) took the most thought: how to
  say "no main theorem mentions them" in a file whose results are stated with
  them.
- **Writing the argument for a reader who is not a Lean expert.** The plan's
  account of the no-repeat argument is compressed. The module doc of
  `Bland.lean` spells out two steps it leaves implicit: why `s ≠ t` (the
  entering variable of an iteration is not basic and the leaving one is),
  and why the product at `t` is negative. I checked each sentence against
  the line of `IsRun.basis_ne` it describes.
- **Tooling, not mathematics.** The first `Axioms.lean` was generated with
  the shell's `grep` and listed 48 lines: the four statements quoted in the
  two module docs were counted as theorems. It is now generated by a script
  that starts at `namespace` and reads the files in order: 44 lines.

## Cutting the four commits

The working tree is stage 4. `impl-stages/` has what the earlier stages
need:

| Commit (plan's message) | Take |
| --- | --- |
| 1 `feat(proofs)`: general lemmas for the termination proof | `MapLemmas.lean` and `LinearExpr.lean` from the working tree (`impl-stages/stage1.patch` is the same diff) |
| 2 `feat(proofs)`: Bland's identity and one iteration of the loop | `impl-stages/stage2/Bland.lean` and `impl-stages/stage2/Linear.lean` |
| 3 `feat(proofs)`: no basis occurs twice in a run | `impl-stages/stage3/Bland.lean`, which is the working tree's `Bland.lean` (`Linear.lean` as in commit 2) |
| 4 `feat(proofs)`: prove `simplexPivot` terminates | `SimplexPivotTermination.lean` and `Linear.lean` from the working tree |

The stage 2 and stage 3 copies were built as they stood. One sentence of
their module docs was reworded afterwards, in the copies and in the working
tree alike (`stage-notes.md`, last paragraph); no declaration changed.

To repeat the checks, from the worktree root:

```
nix develop -c lake clean
nix develop -c lake build
nix develop -c lake build Test
nix develop -c lake env lean docs/process/proof-bland/impl-check/Compose.lean
nix develop -c lake env lean docs/process/proof-bland/impl-check/Axioms.lean
```

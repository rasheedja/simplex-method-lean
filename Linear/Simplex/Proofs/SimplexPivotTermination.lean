import Linear.Simplex.Proofs.Bland

/-!
# `simplexPivot` terminates

The pivoting loop `simplexPivot fuel z d` stops when it finds that the
dictionary is optimal or that the objective is unbounded, and it reports
`.outOfFuel` when its fuel is used up first. `Proofs/SimplexPivot.lean` proves
that its answers are true. This file proves that it answers: on a feasible
dictionary that has its objective row, some amount of fuel is enough.

## The main theorems

```
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r

theorem simplexPivot_terminates_of_varsBelow {z : Var} {d : Dict} {N : Nat} (hf : d.Feasible z)
    (hz : z ∈ d) (hN : d.VarsBelow N) : ∃ r, simplexPivot (2 ^ N) z d = .ok r
```

The first is stated with the solver and with `Dict.Feasible` of
`Proofs/Feasible.lean`, and with no definition of this file or of
`Proofs/Bland.lean`. It is the hypothesis that `terminates_of_simplexPivot`
and `solve_correct_of_simplexPivot` of `Proofs/Termination.lean` take. This
file does not import that file and does not apply them.

The hypothesis `z ∈ d` is needed: `Feasible` does not say that `z` has a row,
and without one a run with fuel reports the "impossible" error. Nothing is
claimed about a dictionary that is not feasible.

The second names an amount of fuel that is enough, and says that it depends
on the dictionary only through a bound on its variables. `2 ^ N` is a bound
for the proof and not a cost; see "What is not here".

## The definitions a reader has to trust

* `Dict.VarsBelow N d`: every basic variable of `d`, and every key of every
  row of `d`, is below `N`.

It is in the statement of `simplexPivot_terminates_of_varsBelow`, so a reader
of that theorem has to read it. A reader of `simplexPivot_terminates` does
not: there the bound comes from `Dict.exists_varsBelow` inside the proof and
is not in the statement.

Both theorems are also stated with `Dict.Feasible` (`Proofs/Feasible.lean`),
which is written with `Dict.WellFormed` (`Proofs/Dict.lean`) and `coeff`
(`Proofs/LinearExpr.lean`). A reader of either theorem has to read those
three; they are not definitions of this file.

`VarsBelow` is about keys and not about coefficients: the lemmas that say a
pivot introduces no variable are about keys, and a variable with a nonzero
coefficient is a key. A key with coefficient 0 can only make `N` larger.

## The definitions for the proofs only

* `basisCode` and `seqCons` are definitions for the proofs of this file. No
  main theorem mentions them, and a later file should not either.
* `PivotStep` and `IsRun` of `Proofs/Bland.lean` are definitions for the
  proofs of that file and of this one only. No main theorem mentions them,
  and a later file should not either.

## How the proofs are organised

`IsRun z n D E L` says that the loop, with objective variable `z`, makes `n`
pivots in a row through the dictionaries `D 0, …, D n`. `Proofs/Bland.lean`
proves that such a run from a feasible dictionary visits no basis twice
(`IsRun.basis_ne_of_lt`); that is the part of the proof that uses Bland's
rule. This file adds two things.

1. **Counting.** A pivot introduces no variable (`pivot_varsBelow`): every
   key of a new row is a key of an old row or is the leaving variable. So if
   the variables of the first dictionary are below `N`, those of every
   dictionary of the run are (`IsRun.varsBelow`), and its basis is a set of
   numbers below `N`. `Var` is `Nat`, so no finite sets are needed: such a
   set is written as a number below `2 ^ N` (`basisCode`, `basisCode_lt`),
   and dictionaries with the same number have the same basic variables below
   `N` (`mem_iff_of_basisCode_eq`). A run of `n` pivots visits `n + 1`
   dictionaries with different bases, hence `n + 1` different numbers below
   `2 ^ N`, hence `n < 2 ^ N` (`IsRun.length_lt`). The pigeonhole step is
   `not_injective_of_lt`, from core's `List.Nodup.length_le_of_subset`. Every
   dictionary has such an `N` (`Dict.exists_varsBelow`): it has finitely many
   rows, each with finitely many keys.
2. **Fuel.** A run of the loop that reports `.outOfFuel` with fuel `n` made
   `n` pivots (`exists_isRun_of_outOfFuel`), on any dictionary, feasible or
   not. The proof is an induction on the fuel with the four conditional
   equations of `Proofs/Fuel.lean`, and it is where `PivotStep` is derived
   from the solver: the hypotheses of `simplexPivot_succ_of_pivot` and the
   success of the pivot are the four parts of a `PivotStep`. So with fuel
   `2 ^ N` the loop is not out of fuel, and on a feasible dictionary with its
   objective row that is its only error (`simplexPivot_error`).

## What is not here

* `Terminates solve` and `Correct solve`. They follow by applying the two
  theorems of `Proofs/Termination.lean` to `simplexPivot_terminates`; that is
  left to the file that states them.
* A good bound on the number of pivots. `2 ^ N` counts every set of variables
  below `N` as a possible basis, including the sets of the wrong size and the
  sets of variables that the dictionary does not have. It is enough for
  "terminates" and says nothing about the running time.
* The pivots of `removeBasic`. The loop does not select them, and there are
  finitely many by construction.
* Any other pivoting rule: see `Proofs/Bland.lean`.

## Conventions

* No lemma here is `@[simp]`: each is used by name.
* As in `Proofs/SimplexPivot.lean`, an argument that a hypothesis determines
  is implicit.
* Nothing of the solver is unfolded. The fuel lemma uses the equations of
  `Proofs/Fuel.lean`, and the counting lemma `pivot_varsBelow` uses
  `pivot_eq_ok_iff` and the membership lemmas of `Proofs/Pivot.lean`.
* `omega` is used for positions in a run and for `basisCode`, which are
  written with `Nat`. Facts about variables, whose types are written with
  `Var`, are closed by named lemmas.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The bases of a run are subsets of a fixed finite set

A pivot introduces no variable, so every basic variable of a run is below a
number `N` that bounds the variables of the first dictionary. A set of
variables below `N` is a number below `2 ^ N`, and a list of distinct numbers
below `2 ^ N` has at most `2 ^ N` elements. -/

section Counting

/-- Every basic variable of the dictionary, and every key of every row, is
below `N`. -/
def Dict.VarsBelow (N : Nat) (dict : Dict) : Prop :=
  ∀ (var : Var) (row : DictValue), dict[var]? = some row →
    var < N ∧ ∀ w, w ∈ row.varMapSum → w < N

/-- A bound for a list of rows. Auxiliary, for `Dict.exists_varsBelow`. -/
theorem exists_bound_of_list (rows : List (Var × DictValue)) :
    ∃ N, ∀ p, p ∈ rows → p.1 < N ∧ keyBound p.2.varMapSum ≤ N := by
  induction rows with
  | nil => exact ⟨0, fun p hp => by cases hp⟩
  | cons a rows ih =>
    obtain ⟨N, hN⟩ := ih
    have hle : N ≤ N + (a.1 + 1) + keyBound a.2.varMapSum :=
      Nat.le_trans (Nat.le_add_right N _) (Nat.le_add_right _ _)
    refine ⟨N + (a.1 + 1) + keyBound a.2.varMapSum, fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_self p.1)
        (Nat.le_trans (Nat.le_add_left _ N) (Nat.le_add_right _ _)), Nat.le_add_left _ _⟩
    · exact ⟨Nat.lt_of_lt_of_le (hN p hp).1 hle, Nat.le_trans (hN p hp).2 hle⟩

/-- Every dictionary has such a bound: it has finitely many rows, each with
finitely many keys. -/
theorem Dict.exists_varsBelow (d : Dict) : ∃ N, d.VarsBelow N := by
  obtain ⟨N, hN⟩ := exists_bound_of_list d.toList
  refine ⟨N, fun v row hv => ?_⟩
  have h := hN (v, row) (TreeMap.mem_toList_iff_getElem?_eq_some.mpr hv)
  exact ⟨h.1, fun w hw => Nat.lt_of_lt_of_le (lt_keyBound row.varMapSum w hw) h.2⟩

/-- A basic variable is below the bound. -/
theorem Dict.VarsBelow.lt_of_mem {N : Nat} {d : Dict} (hN : d.VarsBelow N) {v : Var}
    (hv : v ∈ d) : v < N :=
  (hN v _ (TreeMap.getElem?_eq_some_getElem hv)).1

/-- **A pivot introduces no variable.** The new basic variable was a key of
the leaving row, and a key of a new row is the leaving variable or a key of an
old row. With no hypothesis on the pivot beyond that it succeeds. -/
theorem pivot_varsBelow {l e : Var} {d d' : Dict} {N : Nat} (hN : d.VarsBelow N)
    (h : pivot l e d = .ok d') : d'.VarsBelow N := by
  obtain ⟨row, c, hrow, hc, rfl⟩ := (pivot_eq_ok_iff l e d d').mp h
  have hl := hN l row hrow
  have hp : ∀ w, w ∈ (pivot.pivotEnteringRow l e row c).varMapSum → w < N := by
    intro w hw
    rcases (mem_pivotEnteringRow l e row c w).mp hw with hwl | ⟨hw', -⟩
    · rw [hwl]
      exact hl.1
    · exact hl.2 w hw'
  intro v r hv
  rcases (getElem?_updatedRows_eq_some_iff l e d _ v r).mp hv with
    ⟨hve, hr⟩ | ⟨-, -, r₀, hr₀, hr⟩
  · rw [hve, hr]
    exact ⟨hl.2 e (mem_of_getElem?_eq_some hc), hp⟩
  · refine ⟨(hN v r₀ hr₀).1, fun w hw => ?_⟩
    rw [hr] at hw
    rcases mem_substitute hw with hw' | ⟨hw', -⟩
    · exact hp w hw'
    · exact (hN v r₀ hr₀).2 w hw'

/-- Every dictionary of a run keeps the bound of the first. -/
theorem IsRun.varsBelow {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hN : (D 0).VarsBelow N) {k : Nat} (hk : k ≤ n) :
    (D k).VarsBelow N := by
  induction k with
  | zero => exact hN
  | succ k ih =>
    obtain ⟨-, -, -, -, hpiv⟩ := hrun k (Nat.lt_of_succ_le hk)
    exact pivot_varsBelow (ih (Nat.le_of_succ_le hk)) hpiv

/-- The basic variables below `n`, as a number below `2 ^ n`: its `n` binary
digits, most significant first, say whether `0, 1, …, n - 1` are basic. So
variable `v` is bit `n - 1 - v`. For the proofs of this file only. -/
def basisCode (d : Dict) : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * basisCode d n + if n ∈ d then 1 else 0

/-- The code of the basic variables below `n` is below `2 ^ n`. -/
theorem basisCode_lt (d : Dict) (n : Nat) : basisCode d n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [basisCode, Nat.pow_succ]
    split <;> omega

/-- Dictionaries with the same code have the same basic variables below
`n`. -/
theorem mem_iff_of_basisCode_eq {d d' : Dict} {n : Nat} (h : basisCode d n = basisCode d' n)
    {v : Var} (hv : v < n) : v ∈ d ↔ v ∈ d' := by
  induction n with
  | zero => exact absurd hv (Nat.not_lt_zero v)
  | succ n ih =>
    rw [basisCode, basisCode] at h
    have hsplit : basisCode d n = basisCode d' n ∧ (n ∈ d ↔ n ∈ d') := by
      by_cases hd : n ∈ d
      · by_cases hd' : n ∈ d'
        · rw [ite_eq_left hd, ite_eq_left hd'] at h
          exact ⟨by omega, iff_of_true hd hd'⟩
        · rw [ite_eq_left hd, ite_eq_right hd'] at h
          exact absurd h (by omega)
      · by_cases hd' : n ∈ d'
        · rw [ite_eq_right hd, ite_eq_left hd'] at h
          exact absurd h (by omega)
        · rw [ite_eq_right hd, ite_eq_right hd'] at h
          exact ⟨by omega, iff_of_false hd hd'⟩
    by_cases hvn : v = n
    · rw [hvn]
      exact hsplit.2
    · exact ih hsplit.1 (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hv) hvn)

/-- **Pigeonhole.** There are no `M + 1` distinct numbers below `M`. -/
theorem not_injective_of_lt {M : Nat} (f : Nat → Nat) (hlt : ∀ k, k ≤ M → f k < M)
    (hinj : ∀ i j, i < j → j ≤ M → f i ≠ f j) : False := by
  have hnodup : ((List.range (M + 1)).map f).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact List.Pairwise.imp_of_mem
      (fun _ hb hab => hinj _ _ hab (Nat.le_of_lt_succ (List.mem_range.mp hb)))
      List.pairwise_lt_range
  have hsub : (List.range (M + 1)).map f ⊆ List.range M := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hlt k (Nat.le_of_lt_succ (List.mem_range.mp hk)))
  have hlen := hnodup.length_le_of_subset hsub
  rw [List.length_map, List.length_range, List.length_range] at hlen
  exact Nat.not_succ_le_self M hlen

/-- **A run from a feasible dictionary whose variables are below `N` has
fewer than `2 ^ N` iterations.** Its `n + 1` bases are distinct sets of
variables below `N`. -/
theorem IsRun.length_lt {z : Var} {n N : Nat} {D : Nat → Dict} {E L : Nat → Var}
    (hrun : IsRun z n D E L) (hf : (D 0).Feasible z) (hN : (D 0).VarsBelow N) : n < 2 ^ N := by
  refine Nat.lt_of_not_le fun hle => ?_
  refine not_injective_of_lt (M := 2 ^ N) (fun k => basisCode (D k) N)
    (fun k _ => basisCode_lt _ _) fun i j hij hj heq => ?_
  refine hrun.basis_ne_of_lt hf hij (Nat.le_trans hj hle) fun v => ?_
  by_cases hv : v < N
  · exact mem_iff_of_basisCode_eq heq hv
  · exact iff_of_false
      (fun h => hv ((hrun.varsBelow hN (by omega)).lt_of_mem h))
      (fun h => hv ((hrun.varsBelow hN (by omega)).lt_of_mem h))

end Counting

/-! ## `simplexPivot` terminates

A run of the loop that reports `.outOfFuel` with fuel `n` made `n` pivoting
iterations. A run from a feasible dictionary cannot make `2 ^ N` of them. -/

section Terminates

/-- A sequence with one more element in front. For the proofs of this file
only. -/
def seqCons {α : Type} (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | k + 1 => f k

/-- `pivot` does not report `.outOfFuel`: its errors are the two "impossible"
ones. -/
theorem pivot_ne_outOfFuel (l e : Var) (d : Dict) : pivot l e d ≠ .error .outOfFuel := by
  intro h
  cases hrow : d[l]? with
  | none =>
    rw [pivot_eq_error_basic l e d hrow] at h
    cases h
  | some row =>
    cases hc : row.varMapSum[e]? with
    | none =>
      rw [pivot_eq_error_nonbasic l e d row hrow hc] at h
      cases h
    | some c =>
      rw [pivot_eq_ok hrow hc] at h
      cases h

/-- **A run that is out of fuel made as many pivots as it had fuel.** On any
dictionary, feasible or not. This is where `PivotStep` comes from the solver:
in the pivoting case of a step, the hypotheses of `simplexPivot_succ_of_pivot`
and the success of the pivot are its four parts. -/
theorem exists_isRun_of_outOfFuel {fuel : Nat} {z : Var} {d : Dict}
    (h : simplexPivot fuel z d = .error .outOfFuel) :
    ∃ (D : Nat → Dict) (E L : Nat → Var), D 0 = d ∧ IsRun z fuel D E L := by
  induction fuel generalizing d with
  | zero =>
    exact ⟨fun _ => d, fun _ => 0, fun _ => 0, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ fuel ih =>
    cases hz : d[z]? with
    | none =>
      rw [simplexPivot_succ_of_missing hz] at h
      cases h
    | some rowz =>
      cases he : (rowz.varMapSum.filter (fun _ c => c > 0)).minKey? with
      | none =>
        rw [simplexPivot_succ_of_optimal hz he] at h
        cases h
      | some e =>
        cases hl : simplexPivot.ratioTest z d e with
        | none =>
          rw [simplexPivot_succ_of_unbounded hz he hl] at h
          cases h
        | some l =>
          rw [simplexPivot_succ_of_pivot hz he hl] at h
          cases hpiv : pivot l e d with
          | error err =>
            rw [hpiv, error_bind] at h
            cases h
            exact absurd hpiv (pivot_ne_outOfFuel l e d)
          | ok d' =>
            rw [hpiv, ok_bind] at h
            obtain ⟨D, E, L, hD0, hrun⟩ := ih h
            rw [← hD0] at hpiv
            refine ⟨seqCons d D, seqCons e E, seqCons l L, rfl, fun k hk => ?_⟩
            cases k with
            | zero => exact (show PivotStep z d e l (D 0) from ⟨rowz, hz, he, hl, hpiv⟩)
            | succ k => exact hrun k (Nat.lt_of_succ_lt_succ hk)

/-- **`simplexPivot` answers with fuel `2 ^ N`** on a feasible dictionary with
its objective row whose variables are all below `N`.

`2 ^ N` is a bound for the proof, not a cost: it counts every set of
variables below `N` as a possible basis. -/
theorem simplexPivot_terminates_of_varsBelow {z : Var} {d : Dict} {N : Nat} (hf : d.Feasible z)
    (hz : z ∈ d) (hN : d.VarsBelow N) : ∃ r, simplexPivot (2 ^ N) z d = .ok r := by
  cases h : simplexPivot (2 ^ N) z d with
  | ok r => exact ⟨r, rfl⟩
  | error err =>
    have herr := simplexPivot_error hf hz h
    rw [herr] at h
    obtain ⟨D, E, L, hD0, hrun⟩ := exists_isRun_of_outOfFuel h
    rw [← hD0] at hf hN
    exact absurd (hrun.length_lt hf hN) (Nat.lt_irrefl _)

/-- **`simplexPivot` terminates** on every feasible dictionary with its
objective row: with enough fuel it answers. The answer is `some d'`
("optimal") or `none` ("unbounded"), and `simplexPivot_optimal` and
`simplexPivot_unbounded` say that it is true. -/
theorem simplexPivot_terminates (z : Var) (d : Dict) (hf : d.Feasible z) (hz : z ∈ d) :
    ∃ fuel r, simplexPivot fuel z d = .ok r := by
  obtain ⟨N, hN⟩ := d.exists_varsBelow
  exact ⟨2 ^ N, simplexPivot_terminates_of_varsBelow hf hz hN⟩

end Terminates

end Linear.Simplex

#!/usr/bin/env python3
"""Amendment to change 3 (a clashing key with coefficient 0 is accepted): lean_amend.py <dir>.
Applies on top of the planner's stage 3 (lean_c1.py, lean_c2.py, lean_c3.py)."""
import pathlib, sys
root = pathlib.Path(sys.argv[1])

def edit(path, pairs):
    p = root / path
    s = p.read_text()
    for pair in pairs:
        old, new = pair[0], pair[1]
        want = pair[2] if len(pair) > 2 else 1
        assert s.count(old) == want, (path, s.count(old), want, old[:70])
        s = s.replace(old, new)
    p.write_text(s)

# ---------------------------------------------------------------- the solver
edit("Linear/Simplex/Solver/TwoPhase.lean", [
("""/-- The terms of the objective on ids that phase one allocated for its own
slack, artificial and objective variables. Such an id does not name a variable
of the caller's in the feasible system, so an objective that uses one cannot
be optimised over it. `findFeasibleSolutionReserving` keeps the allocated ids
off the objective's variables. -/
def optimizeFeasibleSystem.clashingTerms (objFunction : ObjectiveFunction)
    (slackVars artificialVars : List Var) (objectiveVar : Var) : VarLitMapSum :=
  restrictKeys objFunction.objective
    (Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars))
""", """/-- The terms of the objective, with a nonzero coefficient, on ids that phase
one allocated for its own slack, artificial and objective variables. Such an id
does not name a variable of the caller's in the feasible system, so an
objective that uses one cannot be optimised over it.
`findFeasibleSolutionReserving` keeps the allocated ids off the objective's
variables. A term with coefficient 0 is left out: it adds nothing to the
objective row, whatever its variable. -/
def optimizeFeasibleSystem.clashingTerms (objFunction : ObjectiveFunction)
    (slackVars artificialVars : List Var) (objectiveVar : Var) : VarLitMapSum :=
  (restrictKeys objFunction.objective
    (Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars))).filter
    (fun _ coeff => coeff != 0)
"""),
("""Gives an `impossible` error if the objective mentions a slack, artificial or
objective variable id of the feasible system. That happens when a variable of
the objective is in no constraint and phase one did not reserve its id: build
the feasible system with `findFeasibleSolutionReserving`, passing the
objective's variables. -/
""", """Gives an `impossible` error if the objective has a nonzero coefficient on a
slack, artificial or objective variable id of the feasible system. That happens
when a variable of the objective is in no constraint and phase one did not
reserve its id: build the feasible system with `findFeasibleSolutionReserving`,
passing the objective's variables. A key with coefficient 0 does not count. -/
"""),
])

# ------------------------------------------------------------- the proofs
FRESH_OLD = "v ∈ obj.objective →"
FRESH_NEW = "coeff obj.objective v ≠ 0 →"
TAIL = "v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar"

edit("Linear/Simplex/Proofs/PhaseTwo.lean", [
# the sign-normalised objective: coefficients, not keys
("""/-- The sign-normalised objective has the keys of the objective. -/
theorem mem_signedObjective (obj : ObjectiveFunction) (v : Var) :
    v ∈ optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj ↔ v ∈ obj.objective := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective
  split
  · exact Iff.rfl
  · exact TreeMap.mem_map
""", """/-- The sign-normalised objective has coefficient 0 wherever the objective
has: negating keeps a 0. A variable that the objective does not read, as a key
with coefficient 0 or as no key at all, is one the solver's objective does not
read either. -/
theorem coeff_signedObjective_eq_zero {obj : ObjectiveFunction} {v : Var}
    (h : coeff obj.objective v = 0) :
    coeff (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective obj) v = 0 := by
  unfold optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective
  split
  · exact h
  · rw [coeff_map _ (fun c => -c) Rat.neg_zero, h]
    exact Rat.neg_zero
"""),
# the value of the row at a solution of the other rows
("""/-- **At a solution of the other rows the row has the objective's value.** The
objective must not have `z` as a key: the row of `z` in `d`, if there is one,
is not among the equations `x` solves. -/
theorem value_phase2ObjectiveRow_of_sat (hz : z ∉ obj.objective) {x : Assignment}
""", """/-- **At a solution of the other rows the row has the objective's value.** The
objective must have coefficient 0 at `z`: the row of `z` in `d`, if there is
one, is not among the equations `x` solves. -/
theorem value_phase2ObjectiveRow_of_sat (hz : coeff obj.objective z = 0) {x : Assignment}
"""),
("""  rw [value_phase2ObjectiveRow]
  refine evalLinear_congr_of_mem _ _ _ fun v hv => ?_
  have hvz : v ≠ z := fun e => hz (e ▸ (mem_signedObjective obj v).mp hv)
""", """  rw [value_phase2ObjectiveRow]
  refine evalLinear_congr _ _ _ fun v hv => ?_
  have hvz : v ≠ z := fun e => hv (e ▸ coeff_signedObjective_eq_zero hz)
"""),
# the row does not read b
("""/-- **The row does not read `b`** when no row of the dictionary reads `b` and
`b` is basic or is not a key of the objective. It has two uses: `b` a basic
variable of a well-formed dictionary, and `b` the objective variable. -/
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ b ∉ obj.objective) :
""", """/-- **The row does not read `b`** when no row of the dictionary reads `b` and
`b` is basic or has coefficient 0 in the objective. It has two uses: `b` a
basic variable of a well-formed dictionary, and `b` the objective variable. -/
theorem coeff_phase2ObjectiveRow_eq_zero (obj : ObjectiveFunction)
    (hrow : ∀ (v : Var) (row : DictValue), d[v]? = some row → coeff row.varMapSum b = 0)
    (hb : b ∈ d ∨ coeff obj.objective b = 0) :
"""),
("""    -- a term of a non-basic variable `v` adds to the coefficient of `v`, and `v` is not `b`
    have hvb : v ≠ b := by
      rcases hb with hb | hb
      · exact fun e => not_mem_of_getElem?_eq_none h (e ▸ hb)
      · exact fun e => hb (e ▸ (mem_signedObjective obj v).mp (mem_of_getElem?_eq_some hv))
    dsimp only
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, coeff_insertWith_add,
      hacc, ite_eq_right hvb]
    exact Rat.add_zero 0
""", """    -- a term of a non-basic variable `v` adds its coefficient `c` to the coefficient of `v`;
    -- `v` is not `b`, or `c` is 0
    have hadd : (if v = b then c else 0) = 0 := by
      split
      · next e =>
        rcases hb with hb | hb
        · exact absurd (e ▸ hb) (not_mem_of_getElem?_eq_none h)
        · rw [← coeff_of_getElem?_eq_some hv, e]
          exact coeff_signedObjective_eq_zero hb
      · rfl
    dsimp only
    rw [show (fun new old : SimplexNum => new + old) = (· + ·) from rfl, coeff_insertWith_add,
      hacc, hadd]
    exact Rat.add_zero 0
"""),
# hkeys gives the new hypothesis
("""/-- An objective whose keys are reserved or are keys of a constraint mentions
no id that phase one allocated. This is where `hkeys` meets `Represents.fresh`;
the lemmas below ask for the conclusion, which is also what the check of
`optimizeFeasibleSystem` decides (`isEmpty_clashingTerms_iff`). -/
""", """/-- An objective whose keys are reserved or are keys of a constraint has no
nonzero coefficient on an id that phase one allocated. This is where `hkeys`
meets `Represents.fresh`; the lemmas below ask for the conclusion, which is
also what the check of `optimizeFeasibleSystem` decides
(`isEmpty_clashingTerms_iff`). It speaks of coefficients and not of keys: a key
with coefficient 0 passes the check. -/
"""),
("""    ∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar :=
  fun v hv => h.fresh v (hkeys v hv)
""", """    ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar :=
  fun v hv => h.fresh v (hkeys v (mem_of_coeff_ne_zero hv))
"""),
# the six lemmas that take the hypothesis on two lines
("(hfresh : ∀ v, " + FRESH_OLD + "\n      " + TAIL + ")",
 "(hfresh : ∀ v, " + FRESH_NEW + "\n      " + TAIL + ")", 6),
("""      (Or.inr fun hm => (hfresh _ hm).2.2 rfl))
""", """      (Or.inr (Decidable.of_not_not fun hne => (hfresh _ hne).2.2 rfl)))
"""),
("""    hz.trans (value_phase2ObjectiveRow_of_sat (fun hm => (hfresh _ hm).2.2 rfl) hs)⟩
""", """    hz.trans (value_phase2ObjectiveRow_of_sat
      (Decidable.of_not_not fun hne => (hfresh _ hne).2.2 rfl) hs)⟩
"""),
("""  have hz : fs.objectiveVar ∉ obj.objective := fun hm => (hfresh _ hm).2.2 rfl
""", """  have hz : coeff obj.objective fs.objectiveVar = 0 :=
    Decidable.of_not_not fun hne => (hfresh _ hne).2.2 rfl
"""),
("""    evalLinear_congr_of_mem _ x₀ y fun v hv => by
      obtain ⟨h1, h2, h3⟩ := hfresh v ((mem_signedObjective obj v).mp hv)
      exact hagree v h1 h2 h3
""", """    evalLinear_congr _ x₀ y fun v hv => by
      obtain ⟨h1, h2, h3⟩ := hfresh v fun h0 => hv (coeff_signedObjective_eq_zero h0)
      exact hagree v h1 h2 h3
"""),
# the check
("""/-- **What the check of `optimizeFeasibleSystem` decides**: the objective has
no term on a slack variable, an artificial variable or the objective variable
exactly when none of its keys is one of them. This is the only place where
`clashingTerms` is unfolded. -/
theorem isEmpty_clashingTerms_iff (obj : ObjectiveFunction) (slack art : List Var) (z : Var) :
    (optimizeFeasibleSystem.clashingTerms obj slack art z).isEmpty = true ↔
      ∀ v, v ∈ obj.objective → v ∉ slack ∧ v ∉ art ∧ v ≠ z := by
  rw [TreeMap.isEmpty_iff_forall_not_mem]
  refine forall_congr' fun v => ?_
  rw [optimizeFeasibleSystem.clashingTerms, mem_restrictKeys, mem_ofList_iff, List.cons_append,
    List.mem_cons, List.mem_append]
  constructor
  · exact fun hn hv => ⟨fun hs => hn ⟨hv, Or.inr (Or.inl hs)⟩,
      fun ha => hn ⟨hv, Or.inr (Or.inr ha)⟩, fun e => hn ⟨hv, Or.inl e⟩⟩
  · rintro hf ⟨hv, e | hs | ha⟩
    · exact (hf hv).2.2 e
    · exact (hf hv).1 hs
    · exact (hf hv).2.1 ha
""", """/-- **What the check of `optimizeFeasibleSystem` decides**: the objective has
no term with a nonzero coefficient on a slack variable, an artificial variable
or the objective variable exactly when every variable it has a nonzero
coefficient at is none of them. This is the only place where `clashingTerms`
is unfolded. -/
theorem isEmpty_clashingTerms_iff (obj : ObjectiveFunction) (slack art : List Var) (z : Var) :
    (optimizeFeasibleSystem.clashingTerms obj slack art z).isEmpty = true ↔
      ∀ v, coeff obj.objective v ≠ 0 → v ∉ slack ∧ v ∉ art ∧ v ≠ z := by
  rw [TreeMap.isEmpty_iff_forall_not_mem]
  refine forall_congr' fun v => ?_
  -- `v` is a key of the clashing terms when it is one of the ids and its coefficient is not 0
  have hmem : v ∈ optimizeFeasibleSystem.clashingTerms obj slack art z ↔
      (v = z ∨ v ∈ slack ∨ v ∈ art) ∧ coeff obj.objective v ≠ 0 := by
    have hset : v ∈ (TreeSet.ofList (z :: slack ++ art) : TreeSet Var) ↔
        v = z ∨ v ∈ slack ∨ v ∈ art := by
      rw [mem_ofList_iff, List.cons_append, List.mem_cons, List.mem_append]
    rw [optimizeFeasibleSystem.clashingTerms, TreeMap.mem_iff_isSome_getElem?,
      TreeMap.getElem?_filter', getElem?_restrictKeys, coeff_eq_getElem?_getD]
    by_cases hS : v = z ∨ v ∈ slack ∨ v ∈ art
    · rw [ite_eq_left (hset.mpr hS)]
      cases obj.objective[v]? with
      | none => simp only [Option.filter_none, Option.isSome_none, Bool.false_eq_true,
          Option.getD_none, ne_eq, not_true_eq_false, and_false]
      | some c =>
        by_cases hc : c = 0
        · simp only [Option.filter, hc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            Option.isSome_none, Option.getD_some, ne_eq, not_true_eq_false, and_false]
        · simp only [Option.filter, bne_iff_ne, ne_eq, hc, not_false_eq_true, ↓reduceIte,
            Option.isSome_some, Option.getD_some, hS, and_self]
    · rw [ite_eq_right (fun hm => hS (hset.mp hm))]
      simp only [Option.filter_none, Option.isSome_none, Bool.false_eq_true, hS, false_and]
  rw [hmem]
  constructor
  · exact fun hn hv => ⟨fun hs => hn ⟨Or.inr (Or.inl hs), hv⟩,
      fun ha => hn ⟨Or.inr (Or.inr ha), hv⟩, fun e => hn ⟨Or.inl e, hv⟩⟩
  · rintro hf ⟨e | hs | ha, hv⟩
    · exact (hf hv).2.2 e
    · exact (hf hv).1 hs
    · exact (hf hv).2.1 ha
"""),
# the inversion lemmas: the hypothesis and conjunct, and their doc comments
("""/-- When the objective mentions an id that phase one allocated, phase two
reports the "impossible" error, whatever the fuel. -/
theorem optimizeFeasibleSystem_of_not_fresh
    (hn : ¬ ∀ v, v ∈ obj.objective →
""", """/-- When the objective has a nonzero coefficient on an id that phase one
allocated, phase two reports the "impossible" error, whatever the fuel. -/
theorem optimizeFeasibleSystem_of_not_fresh
    (hn : ¬ ∀ v, coeff obj.objective v ≠ 0 →
"""),
("""/-- When the objective mentions no id that phase one allocated, phase two is
its one run of `simplexPivot`, displayed. -/
""", """/-- When the objective has no nonzero coefficient on an id that phase one
allocated, phase two is its one run of `simplexPivot`, displayed. -/
"""),
("""/-- A run of phase two that answers passed the check: the objective mentions
no id that phase one allocated. -/
theorem fresh_of_optimizeFeasibleSystem_eq_ok {o : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel obj fs = .ok o) :
    ∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar := by
""", """/-- A run of phase two that answers passed the check: the objective has no
nonzero coefficient on an id that phase one allocated. -/
theorem fresh_of_optimizeFeasibleSystem_eq_ok {o : OptimisationOutcome}
    (h : optimizeFeasibleSystem fuel obj fs = .ok o) :
    ∀ v, coeff obj.objective v ≠ 0 →
      v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar := by
"""),
("""      (∀ v, v ∈ obj.objective → v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
""", """      (∀ v, coeff obj.objective v ≠ 0 →
        v ∉ fs.slackVars ∧ v ∉ fs.artificialVars ∧ v ≠ fs.objectiveVar) ∧
""", 2),
# the main theorems: the objective is compared where its coefficients are not 0
("""      evalLinear_congr_of_mem _ _ _ fun v hv => by
        obtain ⟨h1, h2, h3⟩ := hfresh v hv
""", """      evalLinear_congr _ _ _ fun v hv => by
        obtain ⟨h1, h2, h3⟩ := hfresh v hv
"""),
("""      evalLinear_congr_of_mem _ _ _ fun v hv => ite_eq_right (hfresh v hv).2.2
""", """      evalLinear_congr _ _ _ fun v hv => ite_eq_right (hfresh v hv).2.2
"""),
])

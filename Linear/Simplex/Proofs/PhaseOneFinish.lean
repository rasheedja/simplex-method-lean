import Linear.Simplex.SpecSanity
import Linear.Simplex.Proofs.SimplexPivot
import Linear.Simplex.Proofs.PhaseOneDefs

/-!
# The second half of phase one, from its start state

`phaseOneFinish fuel start` is the part of `runPhaseOne` after the start state
is built (`Proofs/PhaseOneDefs.lean`): with artificial variables it inserts the
phase-one objective row, runs `simplexPivot`, reads the verdict off the
objective row and removes the artificial variables. This file proves that,
from a start state that satisfies `IsPhaseOneStart`, its answers are true and
its only error is running out of fuel. Nothing here looks at how the start
state was built; that is `Proofs/PhaseOneStart.lean`.

## The main theorems

```
theorem phaseOneFinish_some (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok (some fs)) : fs.Represents reserved cs

theorem phaseOneFinish_none (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok none) (y : Assignment) : ¬ NonnegSolution cs y

theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel
```

The second conjunct of `phaseOneFinish_error` is what termination uses: the
second half fails only when its one run of `simplexPivot` runs out of fuel, so
it answers with every fuel with which that run answers.

## How the proofs are organised

Throughout, `z` is the objective variable, `arts` the list of artificial
variables, `start` the start state, `d₂` the dictionary `simplexPivot` returns
and `d₃` the last state of the fold of `removeBasic`.

1. **The key-stripping map** (`stripRows`): the map `runPhaseOne` and
   `removeArtificialBasics` apply to every row. It keeps `Feasible`, and at an
   assignment that is 0 on the removed keys it changes no equation.
2. **The phase-one objective row**
   (`value_createArtificialObjectiveRow`): at every solution of the
   dictionary its value is minus the sum of the artificial variables. This is
   the only place `createArtificialObjectiveRow` is unfolded.
3. **The start dictionary with its objective row** (`phase1System`): it is
   feasible, a feasible point has objective value at most 0, and the value is
   0 exactly when every artificial variable is 0.
4. **`removeBasic` and its fold** (`removeBasic_step`, `foldlM_removeBasic`):
   from a state that satisfies `RemoveInv` a step does not throw and keeps
   `RemoveInv`, and after the fold no artificial variable is basic.
5. **The verdict** (`IsPhaseOneStart.verdict`): what the constant of the
   objective row of `d₂` says. This is `simplexPivot_optimal` and part 3.
6. **The returned system** (`IsPhaseOneStart.represents_of_isEmpty`,
   `IsPhaseOneStart.represents_of_removeInv`): the seven fields of
   `FeasibleSystem.Represents`.
7. **`phaseOneFinish`**: `phaseOneFinish_cases` lists its four outcomes, each
   with what is known in it. The theorems above read it off; none of them
   unfolds `phaseOneFinish`.

## Conventions

* `stripRows`, `phase1System` and `RemoveInv` are definitions for the proofs
  of the phase-one files only. No main theorem of `Proofs/PhaseOne.lean`
  mentions them, and a later file should not either.
* No lemma here is `@[simp]`; they are used by name.
* As in `Proofs/Pivot.lean`: an argument that a hypothesis determines is
  implicit, and `Rat` arithmetic is closed by `grind` or a named `Rat.*`
  lemma.
* A row of `d.insert v row`, `d.erase v` or `stripRows ks d` is taken apart
  with the `…_eq_some_iff` lemma of that operation, not by cases on the
  lookup.
* The set of artificial variables is written `TreeSet.ofList arts`, as the
  solver computes it; `mem_ofList_iff` goes between it and the list.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The key-stripping map

`stripRows ks d` removes the keys `ks` from every row of `d`. It is by `rfl`
the map `runPhaseOne` applies to the dictionary `simplexPivot` returns and
`removeArtificialBasics` applies to the last state of its fold. -/

section StripRows

variable {d : Dict} {z : Var} {x : Assignment}

/-- A row without the keys `ks` has the value of the row, at an assignment
that is 0 on `ks`. -/
theorem DictValue.value_withoutKeys_of_assignment_eq_zero (row : DictValue) (ks : TreeSet Var)
    (x : Assignment) (h : ∀ v ∈ ks, x v = 0) :
    DictValue.value { row with varMapSum := withoutKeys row.varMapSum ks } x = row.value x := by
  rw [DictValue.value, DictValue.value, evalLinear_withoutKeys_of_assignment_eq_zero _ _ x h]

/-- A row without the keys `ks` does not read them: its value at `x` is the
value of the row at `x` with the variables of `ks` set to 0. -/
theorem DictValue.value_withoutKeys (row : DictValue) (ks : TreeSet Var) (x : Assignment) :
    DictValue.value { row with varMapSum := withoutKeys row.varMapSum ks } x
      = row.value (fun v => if v ∈ ks then 0 else x v) := by
  rw [← DictValue.value_withoutKeys_of_assignment_eq_zero row ks
    (fun v => if v ∈ ks then 0 else x v) (fun v hv => ite_eq_left hv)]
  refine DictValue.value_congr _ _ _ fun v hv => ?_
  rw [coeff_withoutKeys] at hv
  by_cases hvk : v ∈ ks
  · exact absurd (ite_eq_left hvk) hv
  · exact (ite_eq_right hvk).symm

/-- The map `runPhaseOne` and `removeArtificialBasics` apply to a dictionary:
remove the keys `ks` from every row. For the proofs of the phase-one files
only. -/
def stripRows (ks : TreeSet Var) (d : Dict) : Dict :=
  d.map (fun _ row => { row with varMapSum := withoutKeys row.varMapSum ks })

/-- Lookup in `stripRows ks d`: the row of `d`, without the keys `ks`. -/
theorem getElem?_stripRows (ks : TreeSet Var) (d : Dict) (v : Var) :
    (stripRows ks d)[v]?
      = d[v]?.map (fun row => { row with varMapSum := withoutKeys row.varMapSum ks }) := by
  rw [stripRows, TreeMap.getElem?_map]

/-- The rows of `stripRows ks d` are the rows of `d` without the keys `ks`.
The form a proof uses to take a row of the stripped dictionary apart. -/
theorem getElem?_stripRows_eq_some_iff {ks : TreeSet Var} {v : Var} {r : DictValue} :
    (stripRows ks d)[v]? = some r ↔
      ∃ r₀, d[v]? = some r₀ ∧ { r₀ with varMapSum := withoutKeys r₀.varMapSum ks } = r := by
  rw [getElem?_stripRows, Option.map_eq_some_iff]

/-- Stripping keys from the rows does not change the basic variables. -/
theorem mem_stripRows (ks : TreeSet Var) (d : Dict) (v : Var) : v ∈ stripRows ks d ↔ v ∈ d := by
  rw [stripRows, TreeMap.mem_map]

/-- Stripping keys keeps `WellFormed`: a removed key has coefficient 0. -/
theorem Dict.WellFormed.stripRows (hwf : d.WellFormed) (ks : TreeSet Var) :
    (Linear.Simplex.stripRows ks d).WellFormed := by
  intro w r hw b hb
  obtain ⟨r₀, hr₀, rfl⟩ := getElem?_stripRows_eq_some_iff.mp hw
  rw [coeff_withoutKeys, hwf w r₀ hr₀ b ((mem_stripRows ks d b).mp hb), ite_self]

/-- Stripping keys keeps `Feasible`: the constants are not touched. -/
theorem Dict.Feasible.stripRows (hf : d.Feasible z) (ks : TreeSet Var) :
    (Linear.Simplex.stripRows ks d).Feasible z := by
  refine ⟨hf.wellFormed.stripRows ks, fun w r hw hwz => ?_⟩
  obtain ⟨r₀, hr₀, rfl⟩ := getElem?_stripRows_eq_some_iff.mp hw
  exact hf.constant_nonneg w r₀ hr₀ hwz

/-- At an assignment that is 0 on the removed keys, stripping changes no
equation. -/
theorem sat_stripRows_iff (ks : TreeSet Var) (d : Dict) (x : Assignment)
    (hx : ∀ v ∈ ks, x v = 0) : (stripRows ks d).Sat x ↔ d.Sat x := by
  constructor
  · intro hs w r hw
    rw [hs w _ (getElem?_stripRows_eq_some_iff.mpr ⟨r, hw, rfl⟩),
      DictValue.value_withoutKeys_of_assignment_eq_zero r ks x hx]
  · intro hs w r hw
    obtain ⟨r₀, hr₀, rfl⟩ := getElem?_stripRows_eq_some_iff.mp hw
    rw [DictValue.value_withoutKeys_of_assignment_eq_zero r₀ ks x hx]
    exact hs w r₀ hr₀

/-- From the stripped dictionary without its objective row back to the
dictionary: a solution of the first, set to 0 at the removed keys and to the
value of the objective row at `z`, is a solution of the second. It needs no
removed key to be basic, so that only `z` and the removed keys change. This is
how a feasible point of the system phase one returns becomes a solution of
the last state of the fold of `removeBasic`. -/
theorem exists_sat_of_sat_erase_stripRows {ks : TreeSet Var} (hwf : d.WellFormed) (hz : z ∈ d)
    (hzks : z ∉ ks) (hks : ∀ v ∈ ks, v ∉ d) (hs : Dict.Sat ((stripRows ks d).erase z) x) :
    ∃ x', d.Sat x' ∧ (∀ v ∈ ks, x' v = 0) ∧ ∀ v, v ∉ ks → v ≠ z → x' v = x v := by
  obtain ⟨rowz, hrowz⟩ := Option.isSome_iff_exists.mp (TreeMap.mem_iff_isSome_getElem?.mp hz)
  refine ⟨fun v => if v = z then rowz.value (fun v => if v ∈ ks then 0 else x v)
      else if v ∈ ks then 0 else x v, fun w r hw => ?_, fun v hv => ?_, fun v hvks hvz => ?_⟩
  · -- no row reads `z`, so the value of a row is its value before `z` was set
    rw [DictValue.value_update_of_coeff_eq_zero r _ z _ (hwf w r hw z hz)]
    by_cases hwz : w = z
    · subst hwz
      obtain rfl := Option.some.inj (hw.symm.trans hrowz)
      simp only [↓reduceIte]
    · have hwks : w ∉ ks := fun hm => hks w hm (mem_of_getElem?_eq_some hw)
      simp only [hwz, hwks, ↓reduceIte]
      rw [← DictValue.value_withoutKeys]
      exact hs w _ (Dict.getElem?_erase_eq_some_iff.mpr
        ⟨hwz, getElem?_stripRows_eq_some_iff.mpr ⟨r, hw, rfl⟩⟩)
  · have hvz : v ≠ z := fun e => hzks (e ▸ hv)
    simp only [hvz, hv, ↓reduceIte]
  · simp only [hvz, hvks, ↓reduceIte]

end StripRows

/-! ## The phase-one objective row

`runPhaseOne.createArtificialObjectiveRow d arts` adds up the negated rows of
the artificial variables, without the artificial keys. The two lemmas about
its value and its coefficients are the only places it is unfolded. The sum is
over `(restrictKeys d (TreeSet.ofList arts)).toList`, as the solver computes
it. -/

section ObjectiveRow

variable {d : Dict} {arts : List Var}

/-- The rows `createArtificialObjectiveRow` adds up are the rows of the
artificial variables. -/
theorem mem_toList_restrictKeys_ofList {p : Var × DictValue} :
    p ∈ (restrictKeys d (TreeSet.ofList arts)).toList ↔ d[p.1]? = some p.2 ∧ p.1 ∈ arts := by
  rw [TreeMap.mem_toList_iff_getElem?_eq_some, getElem?_restrictKeys]
  by_cases h : p.1 ∈ arts
  · simp only [mem_ofList_iff, h, ↓reduceIte, and_true]
  · simp only [mem_ofList_iff, h, ↓reduceIte, reduceCtorEq, and_false]

/-- **At every solution, the objective row is minus the sum of the artificial
variables.** It needs every artificial variable to be basic, so that no row
mentions one (`WellFormed`) and removing the artificial keys changes no
value. -/
theorem value_createArtificialObjectiveRow (hwf : d.WellFormed) (hmem : ∀ a ∈ arts, a ∈ d)
    {x : Assignment} (hs : d.Sat x) :
    (runPhaseOne.createArtificialObjectiveRow d arts).value x
      = -((restrictKeys d (TreeSet.ofList arts)).toList.map (fun p => x p.1)).sum := by
  simp only [runPhaseOne.createArtificialObjectiveRow, DictValue.value, evalLinear_foldVarLitMap,
    List.map_map]
  rw [← sum_map_add, ← sum_map_neg]
  congr 1
  apply List.map_congr_left
  intro p hp
  obtain ⟨hrow, -⟩ := mem_toList_restrictKeys_ofList.mp hp
  have hstrip : evalLinear (withoutKeys p.2.varMapSum (TreeSet.ofList arts)) x
      = evalLinear p.2.varMapSum x :=
    evalLinear_withoutKeys_of_coeff_eq_zero _ _ x fun v hv =>
      hwf p.1 p.2 hrow v (hmem v (mem_ofList_iff.mp hv))
  have hp1 := hs p.1 p.2 hrow
  simp only [Function.comp_apply, evalLinear_map_neg, hstrip]
  rw [hp1, DictValue.value]
  grind

/-- The objective row has coefficient 0 wherever every row of the dictionary
has. For the basic variables and for the objective variable, which are what
`Dict.Feasible.insert_objective` asks about. -/
theorem coeff_createArtificialObjectiveRow_eq_zero {v : Var}
    (h : ∀ (w : Var) (r : DictValue), d[w]? = some r → coeff r.varMapSum v = 0) :
    coeff (runPhaseOne.createArtificialObjectiveRow d arts).varMapSum v = 0 := by
  simp only [runPhaseOne.createArtificialObjectiveRow, coeff_foldVarLitMap, List.map_map]
  refine sum_map_eq_zero _ _ fun p hp => ?_
  obtain ⟨hrow, -⟩ := mem_toList_restrictKeys_ofList.mp hp
  simp only [Function.comp_apply]
  rw [coeff_map _ (fun c => -c) Rat.neg_zero, coeff_withoutKeys, h p.1 p.2 hrow, ite_self]
  exact Rat.neg_zero

end ObjectiveRow

/-! ## The start dictionary with its objective row

`phase1System start` is the dictionary phase one runs `simplexPivot` on. At a
solution of it the objective variable is minus the sum of the artificial
variables, and these are non-negative at a feasible point. So the objective
value of a feasible point is at most 0, and it is 0 exactly when every
artificial variable is 0. -/

section Start

variable {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem}

/-- The dictionary `simplexPivot` is started on in phase one: the start
dictionary with the phase-one objective row. For the proofs of the phase-one
files only. -/
abbrev phase1System (start : FeasibleSystem) : Dict :=
  start.dict.insert start.objectiveVar
    (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars)

/-- The phase-one objective row does not read the objective variable. -/
theorem IsPhaseOneStart.artRow_coeff_objective (h : IsPhaseOneStart reserved cs start) :
    coeff (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).varMapSum
      start.objectiveVar = 0 :=
  coeff_createArtificialObjectiveRow_eq_zero h.coeff_objective_eq_zero

/-- `simplexPivot` may be started on the start dictionary with its objective
row. -/
theorem IsPhaseOneStart.feasible_phase1System (h : IsPhaseOneStart reserved cs start) :
    (phase1System start).Feasible start.objectiveVar :=
  h.feasible.insert_objective
    (fun b hb => coeff_createArtificialObjectiveRow_eq_zero fun w r hw =>
      h.feasible.wellFormed w r hw b hb)
    h.artRow_coeff_objective h.coeff_objective_eq_zero

/-- A solution of the start dictionary with its objective row is a solution of
the start dictionary at which the objective variable has the value of the
objective row. -/
theorem IsPhaseOneStart.sat_phase1System_iff (h : IsPhaseOneStart reserved cs start)
    (x : Assignment) :
    (phase1System start).Sat x ↔
      x start.objectiveVar
          = (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).value x ∧
        start.dict.Sat x := by
  rw [phase1System, Dict.sat_insert_iff, Dict.sat_erase_of_not_mem h.objective_not_mem]

/-- **At every solution of the start dictionary with its objective row, the
objective variable is minus the sum of the artificial variables.** -/
theorem IsPhaseOneStart.objective_eq (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) :
    x start.objectiveVar
      = -((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum := by
  obtain ⟨hz, hs0⟩ := (h.sat_phase1System_iff x).mp hs
  rw [hz, value_createArtificialObjectiveRow h.feasible.wellFormed h.artificial_mem hs0]

/-- At a point that is non-negative off the objective variable, the sum of the
artificial variables is non-negative. -/
theorem IsPhaseOneStart.sum_nonneg (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hn : ∀ v, v ≠ start.objectiveVar → 0 ≤ x v) :
    0 ≤ ((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
          (fun p => x p.1)).sum :=
  sum_map_nonneg _ _ fun p hp =>
    hn p.1 fun hz => h.objective_not_artificial (hz ▸ (mem_toList_restrictKeys_ofList.mp hp).2)

/-- A feasible point of the start dictionary with its objective row has
objective value at most 0. So phase one is not unbounded, and the constant of
the last objective row is at most 0. -/
theorem IsPhaseOneStart.objective_nonpos (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hx : (phase1System start).FeasiblePoint start.objectiveVar x) : x start.objectiveVar ≤ 0 := by
  have h1 := h.objective_eq hx.sat
  have h2 := h.sum_nonneg fun v hv => hx.nonneg hv
  grind

/-- At a feasible point with objective value 0, every artificial variable is
0: a sum of non-negative numbers is 0 only if each is. -/
theorem IsPhaseOneStart.artificial_eq_zero (h : IsPhaseOneStart reserved cs start)
    {x : Assignment} (hx : (phase1System start).FeasiblePoint start.objectiveVar x)
    (hzero : x start.objectiveVar = 0) : ∀ a ∈ start.artificialVars, x a = 0 := by
  have hsum : ((restrictKeys start.dict (TreeSet.ofList start.artificialVars)).toList.map
      (fun p => x p.1)).sum = 0 := by
    have h1 := h.objective_eq hx.sat
    grind
  have hall := (sum_map_eq_zero_iff_of_nonneg _ _ fun p hp =>
    hx.nonneg fun hz => h.objective_not_artificial
      (hz ▸ (mem_toList_restrictKeys_ofList.mp hp).2)).mp hsum
  intro a ha
  obtain ⟨row, hrow⟩ :=
    Option.isSome_iff_exists.mp (TreeMap.mem_iff_isSome_getElem?.mp (h.artificial_mem a ha))
  exact hall (a, row) (mem_toList_restrictKeys_ofList.mpr ⟨hrow, ha⟩)

/-- At a solution with every artificial variable at 0, the objective value is
0. -/
theorem IsPhaseOneStart.objective_eq_zero (h : IsPhaseOneStart reserved cs start) {x : Assignment}
    (hs : (phase1System start).Sat x) (hart : ∀ a ∈ start.artificialVars, x a = 0) :
    x start.objectiveVar = 0 := by
  rw [h.objective_eq hs, sum_map_eq_zero _ _ fun p hp =>
    hart p.1 (mem_toList_restrictKeys_ofList.mp hp).2]
  exact Rat.neg_zero

/-- A solution of the constraints is, off the fresh ids, a feasible point of
the start dictionary with its objective row, with every artificial variable
at 0. -/
theorem IsPhaseOneStart.exists_feasiblePoint (h : IsPhaseOneStart reserved cs start)
    {y : Assignment} (hy : NonnegSolution cs y) :
    ∃ x, (phase1System start).FeasiblePoint start.objectiveVar x ∧
      (∀ a ∈ start.artificialVars, x a = 0) ∧
      ∀ v, v ∉ start.slackVars → v ∉ start.artificialVars → v ≠ start.objectiveVar →
        x v = y v := by
  obtain ⟨x, hs, hn, hart, hagree⟩ := h.extend y hy
  refine ⟨fun v => if v = start.objectiveVar then
      (runPhaseOne.createArtificialObjectiveRow start.dict start.artificialVars).value x
    else x v, ⟨?_, fun v hv => ?_⟩, fun a ha => ?_, fun v h1 h2 h3 => ?_⟩
  · exact Dict.sat_insert_update h.objective_not_mem h.coeff_objective_eq_zero
      h.artRow_coeff_objective hs
  · simp only [hv, ↓reduceIte]
    exact hn v hv
  · have haz : a ≠ start.objectiveVar := fun e => h.objective_not_artificial (e ▸ ha)
    simp only [haz, ↓reduceIte]
    exact hart a ha
  · simp only [h3, ↓reduceIte]
    exact hagree v h1 h2 h3

end Start

/-! ## `removeBasic` and its fold

`removeArtificialBasics` folds `removeBasic` over the artificial variables.
On a basic artificial variable whose row has constant 0, `removeBasic` pivots
it out on the first non-artificial variable with a nonzero coefficient, and
erases the row when there is none. `RemoveInv` is what every state of the
fold satisfies; with it no step throws. -/

section RemoveBasic

variable {z : Var} {arts : List Var}

/-- The selection of `removeBasic` found a variable: it is not in the set, and
it is a key of the row with a nonzero coefficient. So the pivot on it does not
fail and keeps the solutions. -/
theorem removeBasic_select_some {row : VarLitMapSum} {S : TreeSet Var} {e : Var}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = some e) :
    e ∉ S ∧ ∃ c, row[e]? = some c ∧ c ≠ 0 := by
  obtain ⟨c, hc, hp⟩ := minKey?_filter_eq_some _ _ e h
  have he : e ∉ S := ((mem_withoutKeys row S e).mp (mem_of_getElem?_eq_some hc)).2
  rw [getElem?_withoutKeys, ite_eq_right he] at hc
  exact ⟨he, c, hc, by simpa only [bne_iff_ne, ne_eq] using hp⟩

/-- The selection of `removeBasic` found nothing: the row is 0 at every
assignment that is 0 on the set. -/
theorem removeBasic_select_none {row : VarLitMapSum} {S : TreeSet Var} {x : Assignment}
    (h : ((withoutKeys row S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : evalLinear row x = 0 := by
  rw [← evalLinear_withoutKeys_of_assignment_eq_zero row S x hx]
  refine evalLinear_eq_zero_of_coeff _ _ fun v => ?_
  have hv := coeff_eq_zero_of_minKey?_filter_eq_none _ _ h v
  simp only [bne_iff_ne, ne_eq] at hv
  exact Decidable.not_imp_self.mp hv

/-- The row `removeBasic` erases has value 0 at every assignment that is 0 on
the set: its constant is 0 and nothing was selected. Its equation `a = row`
therefore holds wherever the artificial variables are 0, which is why erasing
it gains no such solution. -/
theorem value_eq_zero_of_removeBasic_select_none {row : DictValue} {S : TreeSet Var}
    {x : Assignment} (hconst : row.constant = 0)
    (h : ((withoutKeys row.varMapSum S).filter (fun _ coeff => coeff != 0)).minKey? = none)
    (hx : ∀ v ∈ S, x v = 0) : row.value x = 0 := by
  rw [DictValue.value, hconst, removeBasic_select_none h hx, Rat.add_zero]

/-- The invariant of the fold of `removeBasic` over the artificial variables
`arts`, relative to the dictionary `d₀` the fold starts from. For the proofs
of the phase-one files only. -/
structure RemoveInv (z : Var) (arts : List Var) (d₀ d : Dict) : Prop where
  /-- The state is a feasible dictionary. -/
  feasible : d.Feasible z
  /-- The objective row is still there. -/
  objective_mem : z ∈ d
  /-- Among the assignments with every artificial variable at 0, the state has
  the solutions the fold started with. -/
  sat_iff : ∀ x, (∀ a ∈ arts, x a = 0) → (d.Sat x ↔ d₀.Sat x)
  /-- The row of a basic artificial variable has constant 0. This is what
  `removeBasic` tests before it pivots. -/
  constant_eq_zero : ∀ a ∈ arts, ∀ row, d[a]? = some row → row.constant = 0

/-- **One step of the fold.** From a state that satisfies the invariant,
`removeBasic` on an artificial variable does not throw, keeps the invariant,
leaves that variable non-basic, and makes no artificial variable basic. -/
theorem removeBasic_step {d₀ d : Dict} {a : Var} (hz : z ∉ arts) (ha : a ∈ arts)
    (hinv : RemoveInv z arts d₀ d) :
    ∃ d', runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts) d a = .ok d' ∧
      RemoveInv z arts d₀ d' ∧ a ∉ d' ∧ ∀ b ∈ arts, b ∉ d → b ∉ d' := by
  have haz : a ≠ z := fun e => hz (e ▸ ha)
  unfold runPhaseOne.removeArtificialBasics.removeBasic
  cases hrow : d[a]? with
  | none =>
    -- `a` is not basic: nothing to do
    exact ⟨d, rfl, hinv, not_mem_of_getElem?_eq_none hrow, fun _ _ hb => hb⟩
  | some row =>
    have hconst : row.constant = 0 := hinv.constant_eq_zero a ha row hrow
    dsimp only
    rw [ite_eq_right (not_not_intro hconst)]
    cases hsel : ((withoutKeys row.varMapSum (TreeSet.ofList arts)).filter
        (fun _ coeff => coeff != 0)).minKey? with
    | none =>
      -- the row of `a` reads artificial variables only: erase it
      refine ⟨d.erase a, rfl, ⟨hinv.feasible.erase a, ?_, fun x hx => ?_, fun b hb r hr => ?_⟩,
        not_mem_of_getElem?_eq_none TreeMap.getElem?_erase_self,
        fun b _ hb hb' => hb (TreeMap.mem_erase.mp hb').2⟩
      · exact TreeMap.mem_erase.mpr ⟨fun h => haz (compare_eq_iff_eq.mp h), hinv.objective_mem⟩
      · rw [← hinv.sat_iff x hx]
        refine ⟨fun hs w r hw => ?_, fun hs => hs.erase a⟩
        by_cases hwa : w = a
        · -- the erased equation holds: both sides are 0
          subst hwa
          obtain rfl := Option.some.inj (hrow.symm.trans hw)
          rw [hx w ha, value_eq_zero_of_removeBasic_select_none hconst hsel
            fun v hv => hx v (mem_ofList_iff.mp hv)]
        · exact (Dict.sat_erase_iff d a x).mp hs w r hw hwa
      · exact hinv.constant_eq_zero b hb r (Dict.getElem?_erase_eq_some_iff.mp hr).2
    | some e =>
      -- pivot `a` out on the non-artificial variable `e`; the constants stay
      obtain ⟨heS, c, hc, hc0⟩ := removeBasic_select_some hsel
      have heart : e ∉ arts := fun h => heS (mem_ofList_iff.mpr h)
      have hpiv := pivot_eq_ok hrow hc
      refine ⟨_, hpiv, ⟨pivot_feasible_of_constant_eq_zero hinv.feasible hrow hc hconst hpiv, ?_,
        fun x hx => ?_, fun b hb r hr => ?_⟩, fun hm => ?_, fun b hb hbd hbd' => ?_⟩
      · exact (mem_of_pivot_eq_ok hpiv z).mpr (Or.inr ⟨hinv.objective_mem, Ne.symm haz⟩)
      · rw [pivot_sat_iff_of_wellFormed hinv.feasible.wellFormed hrow hc hc0 hpiv x]
        exact hinv.sat_iff x hx
      · rw [getElem?_updatedRows_eq_some_iff] at hr
        rcases hr with ⟨hbe, -⟩ | ⟨-, -, r₀, hr₀, rfl⟩
        · exact absurd (hbe ▸ hb) heart
        · rw [substitute_constant, pivotEnteringRow_constant, hinv.constant_eq_zero b hb r₀ hr₀,
            hconst, Rat.div_def, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
      · rcases (mem_updatedRows a e d _ a).mp hm with h | ⟨-, h⟩
        · exact heart (h ▸ ha)
        · exact h rfl
      · rcases (mem_updatedRows a e d _ b).mp hbd' with h | ⟨h, -⟩
        · exact heart (h ▸ hb)
        · exact hbd h

/-- **The fold.** From a state that satisfies the invariant, the fold of
`removeBasic` over the artificial variables answers, keeps the invariant, and
leaves no artificial variable basic. -/
theorem foldlM_removeBasic {d₀ d : Dict} (hz : z ∉ arts) (hinv : RemoveInv z arts d₀ d) :
    ∃ d', arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic (TreeSet.ofList arts)) d
        = .ok d' ∧ RemoveInv z arts d₀ d' ∧ ∀ a ∈ arts, a ∉ d' :=
  foldlM_eq_ok_of_forall_mem (RemoveInv z arts d₀) (fun a s => a ∉ s) hinv fun _ _ ha hb =>
    removeBasic_step hz ha hb

end RemoveBasic

/-! ## The verdict

`simplexPivot` on the start dictionary with its objective row answers with a
last dictionary `d₂` or with "unbounded". The second cannot happen. In the
first, the constant of the objective row of `d₂` is the largest objective
value of a feasible point, which is minus the least sum of the artificial
variables. -/

section Verdict

variable {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem} {fuel : Nat}

/-- **The verdict of phase one**, read off the constant of the objective row
of the dictionary `simplexPivot` returned: it is at most 0; if it is negative
the constraints have no solution; if it is 0 the fold of `removeBasic` may
start, because the basic solution has every artificial variable at 0. -/
theorem IsPhaseOneStart.verdict (h : IsPhaseOneStart reserved cs start) {d₂ : Dict}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂)) :
    ∃ rowz, d₂[start.objectiveVar]? = some rowz ∧
      (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧ rowz.constant ≤ 0 ∧
      (rowz.constant < 0 → ∀ y, ¬ NonnegSolution cs y) ∧
      (rowz.constant = 0 → RemoveInv start.objectiveVar start.artificialVars d₂ d₂) := by
  obtain ⟨rowz, hz, hf, hsat, hpoint, hval, hbound⟩ :=
    simplexPivot_optimal h.feasible_phase1System hrun
  refine ⟨rowz, hz, hsat, hval ▸ h.objective_nonpos hpoint, fun hneg y hy => ?_, fun hzero => ?_⟩
  · -- a solution gives a feasible point with objective value 0
    obtain ⟨x, hx, hart, -⟩ := h.exists_feasiblePoint hy
    have hb := hbound x hx
    rw [h.objective_eq_zero hx.sat hart] at hb
    exact Rat.not_le.mpr hneg hb
  · refine ⟨hf, mem_of_getElem?_eq_some hz, fun _ _ => Iff.rfl, fun a ha row hrow => ?_⟩
    rw [← d₂.extend_zero_of_getElem?_eq_some hrow]
    exact h.artificial_eq_zero hpoint (hval.trans hzero) a ha

/-- **Phase one cannot be unbounded**: no feasible point has a positive
objective value. -/
theorem IsPhaseOneStart.not_unbounded (h : IsPhaseOneStart reserved cs start)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) : False := by
  obtain ⟨x, hx, hlt⟩ := simplexPivot_unbounded h.feasible_phase1System hrun 0
  exact Rat.not_le.mpr hlt (h.objective_nonpos hx)

end Verdict

/-! ## The returned system

The two systems `phaseOneFinish` can return, each with the seven fields of
`FeasibleSystem.Represents`: the start state when there are no artificial
variables, and otherwise the last state of the fold of `removeBasic` with the
artificial keys stripped from its rows. -/

section Represents

variable {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem}

/-- With no artificial variables the start state is a represented system. -/
theorem IsPhaseOneStart.represents_of_isEmpty (h : IsPhaseOneStart reserved cs start)
    (he : start.artificialVars.isEmpty = true) : start.Represents reserved cs := by
  have hnone : ∀ a, a ∉ start.artificialVars := fun a ha => by
    rw [List.isEmpty_iff.mp he] at ha
    cases ha
  refine ⟨h.feasible, h.coeff_objective_eq_zero, h.fresh, fun a ha => absurd ha (hnone a),
    fun v row _ a ha => absurd ha (hnone a), fun y hy => ?_, fun x hx => ?_⟩
  · obtain ⟨x, hs, hn, -, hagree⟩ := h.extend y hy
    exact ⟨x, ⟨hs.erase _, hn⟩, hagree⟩
  · exact h.restrict x ((Dict.sat_erase_of_not_mem h.objective_not_mem x).mp hx.sat)
      (fun v hv => hx.nonneg hv) fun a ha => absurd ha (hnone a)

/-- **The system returned after `removeArtificialBasics` is a represented
system**: the last state `d₃` of the fold with the artificial keys stripped
from its rows. `d₂` is the dictionary `simplexPivot` returned, which has the
solutions of the start dictionary with its objective row.

For `restrict`, a feasible point of the returned dictionary without its
objective row is changed at the artificial variables and at the objective
variable into a solution of `d₃`, taken back through the fold, `simplexPivot`
and the insertion to the start dictionary, and the constraints do not see the
change (`fresh`). -/
theorem IsPhaseOneStart.represents_of_removeInv (h : IsPhaseOneStart reserved cs start)
    {d₂ d₃ : Dict} (hsat₂ : ∀ x, d₂.Sat x ↔ (phase1System start).Sat x)
    (hinv : RemoveInv start.objectiveVar start.artificialVars d₂ d₃)
    (hnot : ∀ a ∈ start.artificialVars, a ∉ d₃) :
    FeasibleSystem.Represents
      { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
        slackVars := start.slackVars
        artificialVars := start.artificialVars
        objectiveVar := start.objectiveVar } reserved cs := by
  refine ⟨hinv.feasible.stripRows _, fun v row hrow => ?_, h.fresh, fun a ha hm => ?_,
    fun v row hrow a ha hm => ?_, fun y hy => ?_, fun x hx c hc => ?_⟩
  · -- `coeff_objective_eq_zero`: the objective variable is basic
    exact (hinv.feasible.stripRows _).wellFormed v row hrow _
      ((mem_stripRows _ _ _).mpr hinv.objective_mem)
  · -- `artificial_not_mem`
    exact hnot a ha ((mem_stripRows _ _ _).mp hm)
  · -- `artificial_not_key`: the keys were stripped
    obtain ⟨r₀, -, rfl⟩ := getElem?_stripRows_eq_some_iff.mp hrow
    exact ((mem_withoutKeys _ _ _).mp hm).2 (mem_ofList_iff.mpr ha)
  · -- `extend`
    obtain ⟨x, hx, hart, hagree⟩ := h.exists_feasiblePoint hy
    refine ⟨x, ⟨Dict.Sat.erase ?_ _, fun v hv => hx.nonneg hv⟩, hagree⟩
    exact (sat_stripRows_iff _ _ x fun v hv => hart v (mem_ofList_iff.mp hv)).mpr
      ((hinv.sat_iff x hart).mpr ((hsat₂ x).mpr hx.sat))
  · -- `restrict`
    obtain ⟨x₁, hs₃, hzero, hagree⟩ := exists_sat_of_sat_erase_stripRows hinv.feasible.wellFormed
      hinv.objective_mem (fun hm => h.objective_not_artificial (mem_ofList_iff.mp hm))
      (fun v hv => hnot v (mem_ofList_iff.mp hv)) hx.sat
    have hart₁ : ∀ a ∈ start.artificialVars, x₁ a = 0 := fun a ha =>
      hzero a (mem_ofList_iff.mpr ha)
    have hs₀ : start.dict.Sat x₁ :=
      ((h.sat_phase1System_iff x₁).mp ((hsat₂ x₁).mp ((hinv.sat_iff x₁ hart₁).mp hs₃))).2
    have hnn : ∀ v, v ≠ start.objectiveVar → 0 ≤ x₁ v := fun v hv => by
      by_cases hvart : v ∈ start.artificialVars
      · rw [hart₁ v hvart]
        exact Rat.le_refl
      · rw [hagree v (fun hm => hvart (mem_ofList_iff.mp hm)) hv]
        exact hx.nonneg hv
    refine SpecSanity.holds_congr c x₁ x (fun v hv => ?_) (h.restrict x₁ hs₀ hnn hart₁ c hc)
    obtain ⟨-, hvart, hvz⟩ := h.fresh v (Or.inr ⟨c, hc, hv⟩)
    exact hagree v (fun hm => hvart (mem_ofList_iff.mp hm)) hvz

end Represents

/-! ## `phaseOneFinish`

Four lemmas evaluate `phaseOneFinish`, one per way its first steps can go;
they are the only places it is unfolded. `phaseOneFinish_cases` then lists the
four outcomes from a start state that satisfies `IsPhaseOneStart`, and the
theorems about the three answers read it off. -/

section Finish

variable {reserved : TreeSet Var} {cs : List PolyConstraint} {start : FeasibleSystem} {fuel : Nat}

/-- `removeArtificialBasics` is the fold of `removeBasic` followed by
`stripRows`. -/
theorem removeArtificialBasics_eq (arts : List Var) (S : TreeSet Var) (d : Dict) :
    runPhaseOne.removeArtificialBasics arts S d
      = arts.foldlM (runPhaseOne.removeArtificialBasics.removeBasic S) d >>=
          fun w => pure (stripRows S w) := rfl

/-- `phaseOneFinish` with no artificial variables: the start state. -/
theorem phaseOneFinish_of_isEmpty (he : start.artificialVars.isEmpty = true) :
    phaseOneFinish fuel start = .ok (some start) := by
  rw [phaseOneFinish, ite_eq_left he, pure_eq]

/-- `phaseOneFinish` when `simplexPivot` failed: the same error. -/
theorem phaseOneFinish_of_error (hne : start.artificialVars.isEmpty = false) {e : SolverError}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .error e) :
    phaseOneFinish fuel start = .error e := by
  rw [phaseOneFinish, ite_eq_right (Bool.ne_true_of_eq_false hne)]
  dsimp only
  rw [hrun, error_bind]

/-- `phaseOneFinish` when `simplexPivot` answered "unbounded": an "impossible"
error. `IsPhaseOneStart.not_unbounded` shows this does not happen. -/
theorem phaseOneFinish_of_none (hne : start.artificialVars.isEmpty = false)
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok none) :
    phaseOneFinish fuel start
      = .error (.impossible
          "findFeasibleSolution: Objective is unbounded in phase one. This should be impossible. System that could not be pivoted (in Dict form)") := by
  rw [phaseOneFinish, ite_eq_right (Bool.ne_true_of_eq_false hne)]
  dsimp only
  rw [hrun, ok_bind]
  rfl

/-- `phaseOneFinish` when `simplexPivot` answered with a dictionary whose
objective row is known: the three branches on the constant of that row. -/
theorem phaseOneFinish_of_some (hne : start.artificialVars.isEmpty = false) {d₂ : Dict}
    {rowz : DictValue}
    (hrun : simplexPivot fuel start.objectiveVar (phase1System start) = .ok (some d₂))
    (hz : d₂[start.objectiveVar]? = some rowz) :
    phaseOneFinish fuel start
      = if rowz.constant = 0 then
          runPhaseOne.removeArtificialBasics start.artificialVars
              (TreeSet.ofList start.artificialVars) d₂ >>= fun dict =>
            pure (some { dict := dict, slackVars := start.slackVars,
                         artificialVars := start.artificialVars,
                         objectiveVar := start.objectiveVar })
        else if rowz.constant < 0 then pure none
        else throw (.impossible
          "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)") := by
  rw [phaseOneFinish, ite_eq_right (Bool.ne_true_of_eq_false hne)]
  dsimp only
  rw [hrun, ok_bind]
  simp only [TreeMap.getElem?_map, hz, Option.map_some]

/-- **The four outcomes of the second half**, from a start state that
satisfies `IsPhaseOneStart`:

* no artificial variables, and the start state is returned;
* `simplexPivot` failed, and its error is returned;
* the constraints have no solution, and "infeasible" is returned;
* `simplexPivot` answered with `d₂`, the fold of `removeBasic` answered with
  `d₃`, and `d₃` with the artificial keys stripped is returned.

No other error is possible: the fold does not throw, the objective row is
present, its constant is not positive, and the run is not unbounded. -/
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
                      objectiveVar := start.objectiveVar })) := by
  cases he : start.artificialVars.isEmpty with
  | true => exact Or.inl ⟨List.isEmpty_iff.mp he, phaseOneFinish_of_isEmpty he⟩
  | false =>
    have hne : start.artificialVars ≠ [] := fun hnil =>
      Bool.false_ne_true (he.symm.trans (List.isEmpty_iff.mpr hnil))
    cases hsp : simplexPivot fuel start.objectiveVar (phase1System start) with
    | error e => exact Or.inr (Or.inl ⟨e, rfl, phaseOneFinish_of_error he hsp⟩)
    | ok m =>
      cases m with
      | none => exact (h.not_unbounded hsp).elim
      | some d₂ =>
        obtain ⟨rowz, hz, hsat₂, hle, hneg, hzero⟩ := h.verdict hsp
        rw [phaseOneFinish_of_some he hsp hz]
        by_cases hc : rowz.constant = 0
        · obtain ⟨d₃, hd₃, hinv, hnot⟩ :=
            foldlM_removeBasic h.objective_not_artificial (hzero hc)
          refine Or.inr (Or.inr (Or.inr ⟨hne, d₂, d₃, hsat₂, hinv, hnot, ?_⟩))
          rw [ite_eq_left hc, removeArtificialBasics_eq, hd₃, ok_bind, pure_eq, ok_bind, pure_eq]
        · have hlt : rowz.constant < 0 := Rat.lt_of_le_of_ne hle hc
          refine Or.inr (Or.inr (Or.inl ⟨hneg hlt, ?_⟩))
          rw [ite_eq_right hc, ite_eq_left hlt, pure_eq]

/-- A successful second half that answers "feasible", taken apart: either
there were no artificial variables and the start state is returned, or
`simplexPivot` and the fold of `removeBasic` answered and the last state is
returned with the artificial keys stripped. -/
theorem phaseOneFinish_eq_some (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    (start.artificialVars = [] ∧ fs = start) ∨
      (start.artificialVars ≠ [] ∧ ∃ d₂ d₃,
        (∀ x, d₂.Sat x ↔ (phase1System start).Sat x) ∧
        RemoveInv start.objectiveVar start.artificialVars d₂ d₃ ∧
        (∀ a ∈ start.artificialVars, a ∉ d₃) ∧
        fs = { dict := stripRows (TreeSet.ofList start.artificialVars) d₃
               slackVars := start.slackVars
               artificialVars := start.artificialVars
               objectiveVar := start.objectiveVar }) := by
  rcases phaseOneFinish_cases h fuel with
    ⟨hnil, hfin⟩ | ⟨e, -, hfin⟩ | ⟨-, hfin⟩ | ⟨hne, d₂, d₃, hsat₂, hinv, hnot, hfin⟩
  · exact Or.inl ⟨hnil, (Option.some.inj (Except.ok.inj (hfin.symm.trans hrun))).symm⟩
  · cases hfin.symm.trans hrun
  · cases hfin.symm.trans hrun
  · exact Or.inr ⟨hne, d₂, d₃, hsat₂, hinv, hnot,
      (Option.some.inj (Except.ok.inj (hfin.symm.trans hrun))).symm⟩

/-- **"Feasible" comes with a represented system.** -/
theorem phaseOneFinish_some (h : IsPhaseOneStart reserved cs start) {fs : FeasibleSystem}
    (hrun : phaseOneFinish fuel start = .ok (some fs)) : fs.Represents reserved cs := by
  rcases phaseOneFinish_eq_some h hrun with ⟨hnil, rfl⟩ | ⟨-, d₂, d₃, hsat₂, hinv, hnot, rfl⟩
  · exact h.represents_of_isEmpty (List.isEmpty_iff.mpr hnil)
  · exact h.represents_of_removeInv hsat₂ hinv hnot

/-- The returned dictionary has a row for the objective variable exactly when
there are artificial variables: the phase-one objective row is left in it, and
without artificial variables none was inserted. -/
theorem phaseOneFinish_objective_mem_iff (h : IsPhaseOneStart reserved cs start)
    {fs : FeasibleSystem} (hrun : phaseOneFinish fuel start = .ok (some fs)) :
    fs.objectiveVar ∈ fs.dict ↔ fs.artificialVars ≠ [] := by
  rcases phaseOneFinish_eq_some h hrun with ⟨hnil, rfl⟩ | ⟨hne, d₂, d₃, -, hinv, -, rfl⟩
  · exact ⟨fun hm => absurd hm h.objective_not_mem, fun hne => absurd hnil hne⟩
  · exact ⟨fun _ => hne, fun _ => (mem_stripRows _ _ _).mpr hinv.objective_mem⟩

/-- **"Infeasible" is true**: the constraints have no non-negative solution. -/
theorem phaseOneFinish_none (h : IsPhaseOneStart reserved cs start)
    (hrun : phaseOneFinish fuel start = .ok none) (y : Assignment) : ¬ NonnegSolution cs y := by
  rcases phaseOneFinish_cases h fuel with
    ⟨-, hfin⟩ | ⟨e, -, hfin⟩ | ⟨hnone, -⟩ | ⟨-, d₂, d₃, -, -, -, hfin⟩
  · cases hfin.symm.trans hrun
  · cases hfin.symm.trans hrun
  · exact hnone y
  · cases hfin.symm.trans hrun

/-- **The only error of the second half is running out of fuel, and it is the
error of its one run of `simplexPivot`.** So the second half answers with
every fuel with which that run answers; none of the "impossible" errors on its
path is reached. -/
theorem phaseOneFinish_error (h : IsPhaseOneStart reserved cs start) {err : SolverError}
    (hrun : phaseOneFinish fuel start = .error err) :
    err = .outOfFuel ∧
      simplexPivot fuel start.objectiveVar (phase1System start) = .error .outOfFuel := by
  rcases phaseOneFinish_cases h fuel with
    ⟨-, hfin⟩ | ⟨e, hsp, hfin⟩ | ⟨-, hfin⟩ | ⟨-, d₂, d₃, -, -, -, hfin⟩
  · cases hfin.symm.trans hrun
  · obtain rfl := Except.error.inj (hfin.symm.trans hrun)
    obtain rfl := simplexPivot_error h.feasible_phase1System TreeMap.mem_insert_self hsp
    exact ⟨rfl, hsp⟩
  · cases hfin.symm.trans hrun
  · cases hfin.symm.trans hrun

end Finish

end Linear.Simplex

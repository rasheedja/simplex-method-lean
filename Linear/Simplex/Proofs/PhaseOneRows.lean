import Linear.Simplex.Solver.TwoPhase
import Linear.Simplex.Proofs.Dict

/-!
# Phase one, one constraint at a time: from a constraint to a dictionary row

The first half of `runPhaseOne` takes every constraint through three steps:

* `toStandardEquation` turns it into an equation, with a slack variable for a
  `leq` or a `geq`;
* `toTableauRow` gives the equation a basic variable: its slack variable when
  that can be non-negative, and a new artificial variable otherwise;
* `tableauInDictionaryForm` solves the row for its basic variable.

This file proves what each step does to one constraint: which ids it uses,
which keys the result has, and that the result says what the constraint says.
Nothing here is about a list. `Proofs/PhaseOneStart.lean` runs the three steps
over the constraint list and builds the start state of phase one from the
statements of this file.

## The definitions, for the proofs only

* `IsStd c e`: `e` is the equation `toStandardEquation` makes of `c`, from
  some state.
* `WellShaped e`: `e` is an equation, and its slack variable, if it has one,
  is a key of it with a nonzero coefficient. This is what `toTableauRow` needs
  of its input in order not to throw.
* `IsRow m m' e t`: `t` is the row `toTableauRow` makes of the well-shaped
  equation `e` from state `m`, and `m'` is the next state.
* `artCoeff r`: the coefficient `toTableauRow` gives an artificial variable.
* `dictRow b row`: the dictionary row `tableauInDictionaryForm` makes of the
  tableau row `row` with basic variable `b`.

`IsStd`, `WellShaped`, `IsRow`, `artCoeff` and `dictRow` are for the proofs of
the phase-one files only. No main theorem mentions them, and a later file
should not either.

## How the proofs are organised

Each of the first two steps has one lemma that lists its outcomes
(`toStandardEquation_cases`, `toTableauRow_cases`). These are the only places
where the two functions are evaluated; every other statement is read off the
outcomes.

1. **One constraint to one equation.** The state goes up by one exactly when a
   slack variable is made, and the slack variable is the new state
   (`toStandardEquation_state`). The equation has the keys of the constraint
   and its slack variable (`IsStd.shape`). The equation with a non-negative
   slack value gives the constraint back (`IsStd.holds_of_holds`), and a
   solution of the constraint extends to one of the equation with a
   non-negative slack value (`toStandardEquation_holds`).
2. **One equation to one tableau row.** On a well-shaped equation
   `toTableauRow` answers, in one of two ways (`toTableauRow_cases`): none of
   its three "impossible" errors is reached. `IsRow.facts` is everything the
   list proofs need about the row: its basic variable has a nonzero
   coefficient and a non-negative dictionary constant, its keys are those of
   the equation and its artificial variable, the artificial variable is the
   next id, and where the artificial variable is 0 the row is the equation.
3. **One tableau row to one dictionary row.** A lookup in
   `tableauInDictionaryForm t` is `dictRow` of the lookup in `t`
   (`getElem?_tableauInDictionaryForm`). The dictionary row is the tableau
   row solved for its basic variable (`value_dictRow_iff`), and it reads
   neither its own variable nor any variable that is not a key of the tableau
   row (`coeff_dictRow_eq_zero`).

## Conventions

* No lemma here is `@[simp]`; they are used by name.
* As in `Proofs/Pivot.lean`: an argument that a hypothesis determines is
  implicit, and `Rat` arithmetic is closed by `grind` or a named `Rat.*`
  lemma.
* An equation with its slack variable is a pair `e : Option Var × PolyConstraint`
  and a built row is a triple `t : Var × Option Var × TableauRow`, as in the
  solver. Their parts are written with projections: `e.1` is the slack
  variable and `e.2` the equation; `t.1` is the basic variable, `t.2.1` the
  artificial variable and `t.2.2` the row.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## One constraint to one equation: `toStandardEquation` -/

section StandardEquation

/-- `e` is the equation `toStandardEquation` makes of the constraint `c`, from
some state. The list proofs know of an equation only that it is one of these,
so the facts about a single equation are stated for `IsStd`. For the proofs of
the phase-one files only. -/
def IsStd (c : PolyConstraint) (e : Option Var × PolyConstraint) : Prop :=
  ∃ k, e = (runPhaseOne.systemInStandardForm.toStandardEquation k c).2

/-- The three outcomes of `toStandardEquation`: an `eq` is kept and the state
is unchanged; a `leq` or a `geq` becomes an equation with the next id as its
slack variable, with coefficient 1 or -1. This is the only place where
`toStandardEquation` is evaluated. -/
theorem toStandardEquation_cases (k : Var) (c : PolyConstraint) :
    (∃ v r, c = .eq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c = (k, (none, .eq v r))) ∨
    (∃ v r, c = .leq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) 1) r))) ∨
    (∃ v r, c = .geq v r ∧
      runPhaseOne.systemInStandardForm.toStandardEquation k c
        = (k + 1, (some (k + 1), .eq (v.insert (k + 1) (-1)) r))) := by
  cases c with
  | leq v r => exact Or.inr (Or.inl ⟨v, r, rfl, rfl⟩)
  | geq v r => exact Or.inr (Or.inr ⟨v, r, rfl, rfl⟩)
  | eq v r => exact Or.inl ⟨v, r, rfl, rfl⟩

/-- The state never goes down, and a slack variable is the id after the old
state and is the new state. So the slack variables of a run are distinct and
lie above the state the run started from. -/
theorem toStandardEquation_state (k : Var) (c : PolyConstraint) :
    k ≤ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 ∧
      ∀ s, (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some s →
        s = k + 1 ∧ (runPhaseOne.systemInStandardForm.toStandardEquation k c).1 = k + 1 := by
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h]
  · exact ⟨Nat.le_refl k, fun s hs => nomatch hs⟩
  · exact ⟨Nat.le_succ k, fun s hs => ⟨(Option.some.inj hs).symm, rfl⟩⟩
  · exact ⟨Nat.le_succ k, fun s hs => ⟨(Option.some.inj hs).symm, rfl⟩⟩

/-- What a standard equation looks like: it is an `eq`; each of its keys is a
key of the constraint or is its slack variable; and its slack variable is a
key with a nonzero coefficient. The second part bounds the keys of the
equations, the first and third are `WellShaped`. -/
theorem IsStd.shape {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    e.2 = .eq e.2.lhs e.2.rhs ∧ (∀ w, w ∈ e.2.lhs → w ∈ c.lhs ∨ e.1 = some w) ∧
      ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0 := by
  obtain ⟨k, rfl⟩ := h
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h]
  · exact ⟨rfl, fun w hw => Or.inl hw, fun s hs => nomatch hs⟩
  all_goals
    refine ⟨rfl, fun w hw => ?_, fun s hs => ?_⟩
    · rcases TreeMap.mem_insert.mp hw with hk | hv
      · exact Or.inr (congrArg some (compare_eq_iff_eq.mp hk))
      · exact Or.inl hv
    · cases hs
      exact ⟨_, TreeMap.getElem?_insert_self, by decide⟩

/-- **From the equation back to the constraint.** If the equation holds at an
assignment that is non-negative at the slack variable, and the constraint does
not mention the slack variable, then the constraint holds there. -/
theorem IsStd.holds_of_holds {c : PolyConstraint} {e : Option Var × PolyConstraint}
    (h : IsStd c e) {x : Assignment} (he : e.2.Holds x)
    (hs : ∀ s, e.1 = some s → s ∉ c.lhs ∧ 0 ≤ x s) : c.Holds x := by
  obtain ⟨k, rfl⟩ := h
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h] at he hs
  · exact he
  · obtain ⟨hfresh, hnn⟩ := hs (k + 1) rfl
    have heq : evalLinear (v.insert (k + 1) 1) x = r := he
    rw [evalLinear_insert_of_not_mem v (k + 1) 1 x hfresh] at heq
    show evalLinear v x ≤ r
    grind
  · obtain ⟨hfresh, hnn⟩ := hs (k + 1) rfl
    have heq : evalLinear (v.insert (k + 1) (-1)) x = r := he
    rw [evalLinear_insert_of_not_mem v (k + 1) (-1) x hfresh] at heq
    show evalLinear v x ≥ r
    grind

/-- The value of an expression with a new slack variable `s`, at an assignment
that gives `s` the value `t`: the old value plus the slack term. The
assignment is written as `toStandardEquation_holds` states it, with the test
`some s = some w` of "is `w` the slack variable". -/
theorem evalLinear_insert_slack (v : VarLitMapSum) (s : Var) (κ t : SimplexNum) (y : Assignment)
    (hs : s ∉ v) :
    evalLinear (v.insert s κ) (fun w => if some s = some w then t else y w)
      = evalLinear v y + κ * t := by
  have hfun : (fun w => if some s = some w then t else y w)
      = (fun w => if w = s then t else y w) := by
    funext w
    by_cases hw : w = s
    · subst hw
      simp only [↓reduceIte]
    · have hne : ¬ some s = some w := fun h => hw (Option.some.inj h).symm
      simp only [hne, hw, ↓reduceIte]
  rw [hfun, evalLinear_insert_of_not_mem v s κ _ hs, evalLinear_update_of_not_mem v y s t hs]
  simp only [↓reduceIte]

/-- **From the constraint to the equation.** At a solution `y` of the
constraint there is a non-negative value for the slack variable that makes the
equation hold: the distance between the two sides. The id `k + 1` must not be
a key of the constraint. For an `eq` there is no slack variable and the
assignment is `y`. -/
theorem toStandardEquation_holds (k : Var) (c : PolyConstraint) {y : Assignment}
    (hc : c.Holds y) (hfresh : k + 1 ∉ c.lhs) :
    ∃ t, 0 ≤ t ∧
      (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.2.Holds
        (fun w => if (runPhaseOne.systemInStandardForm.toStandardEquation k c).2.1 = some w
          then t else y w) := by
  rcases toStandardEquation_cases k c with ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ | ⟨v, r, rfl, h⟩ <;>
    rw [h]
  · exact ⟨0, Rat.le_refl, hc⟩
  · have hle : evalLinear v y ≤ r := hc
    refine ⟨r - evalLinear v y, by grind, ?_⟩
    show evalLinear (v.insert (k + 1) 1)
      (fun w => if some (k + 1) = some w then r - evalLinear v y else y w) = r
    rw [evalLinear_insert_slack v (k + 1) 1 _ y hfresh]
    grind
  · have hge : evalLinear v y ≥ r := hc
    refine ⟨evalLinear v y - r, by grind, ?_⟩
    show evalLinear (v.insert (k + 1) (-1))
      (fun w => if some (k + 1) = some w then evalLinear v y - r else y w) = r
    rw [evalLinear_insert_slack v (k + 1) (-1) _ y hfresh]
    grind

end StandardEquation

/-! ## One equation to one tableau row: `toTableauRow`

`toTableauRow` throws on a `leq` or a `geq`, and on an equation whose slack
variable is not one of its keys. `WellShaped` excludes both, and every
equation `toStandardEquation` makes is well shaped. -/

section TableauRow

/-- An equation `toTableauRow` accepts: it is an `eq`, and its slack variable,
if it has one, is a key of its left-hand side with a nonzero coefficient. For
the proofs of the phase-one files only. -/
def WellShaped (e : Option Var × PolyConstraint) : Prop :=
  e.2 = .eq e.2.lhs e.2.rhs ∧ ∀ s, e.1 = some s → ∃ κ, e.2.lhs[s]? = some κ ∧ κ ≠ 0

/-- Every equation `toStandardEquation` makes is well shaped. -/
theorem IsStd.wellShaped {c : PolyConstraint} {e : Option Var × PolyConstraint} (h : IsStd c e) :
    WellShaped e :=
  ⟨h.shape.1, h.shape.2.2⟩

/-- A well-shaped equation holds exactly when its two sides are equal: it is
an `eq`. This is how a statement about a tableau row, which is two sides and
no relation, becomes a statement about the equation. -/
theorem WellShaped.holds_iff {e : Option Var × PolyConstraint} (h : WellShaped e)
    (x : Assignment) : e.2.Holds x ↔ evalLinear e.2.lhs x = e.2.rhs := by
  obtain ⟨ms, q⟩ := e
  cases q with
  | leq l r => cases h.1
  | geq l r => cases h.1
  | eq l r => exact Iff.rfl

/-- The coefficient `toTableauRow` gives an artificial variable: 1 when the
right-hand side is non-negative and -1 otherwise, so that the artificial
variable can be basic with a non-negative constant. For the proofs of the
phase-one files only. -/
abbrev artCoeff (r : SimplexNum) : SimplexNum := if r ≥ 0 then 1 else -1

/-- The coefficient of an artificial variable is not 0, so its row can be
solved for it. -/
theorem artCoeff_ne_zero (r : SimplexNum) : artCoeff r ≠ 0 := by
  unfold artCoeff
  split <;> decide

/-- The dictionary constant of a row with an artificial variable is
non-negative: the right-hand side divided by its own sign. -/
theorem div_artCoeff_nonneg (r : SimplexNum) : 0 ≤ r / artCoeff r := by
  unfold artCoeff
  split
  · rename_i hr
    rw [Rat.div_def, Rat.inv_eq_of_mul_eq_one (Rat.mul_one 1), Rat.mul_one]
    exact hr
  · rename_i hr
    rw [Rat.div_def, Rat.inv_eq_of_mul_eq_one (by grind : (-1 : SimplexNum) * -1 = 1)]
    grind

/-- **The two outcomes of `toTableauRow` on a well-shaped equation.** Either
the slack variable `b` stays basic, no id is used, and the row is the
equation: this happens when the test `r ≠ 0 ∧ signum κ ≠ signum r` on the
coefficient `κ` of `b` fails. Or the row gets an artificial variable with the
next id as its basic variable. In particular `toTableauRow` does not throw on
a well-shaped equation: its three `.impossible` sites are not reached. This is
the only place where `toTableauRow` is evaluated. -/
theorem toTableauRow_cases (m : Var) {e : Option Var × PolyConstraint} (he : WellShaped e) :
    (∃ b κ, e.1 = some b ∧ e.2.lhs[b]? = some κ ∧ κ ≠ 0 ∧
        ¬(e.2.rhs ≠ 0 ∧ signum κ ≠ signum e.2.rhs) ∧
        runPhaseOne.systemWithArtificialVars.toTableauRow m e
          = .ok (m, (b, none, { lhs := e.2.lhs, rhs := e.2.rhs }))) ∨
      runPhaseOne.systemWithArtificialVars.toTableauRow m e
        = .ok (m + 1, (m + 1, some (m + 1),
            { lhs := e.2.lhs.insert (m + 1) (artCoeff e.2.rhs), rhs := e.2.rhs })) := by
  obtain ⟨ms, q⟩ := e
  obtain ⟨hq, hs⟩ := he
  cases q with
  | leq l r => cases hq
  | geq l r => cases hq
  | eq l r =>
    cases ms with
    | none => exact Or.inr rfl
    | some b =>
      obtain ⟨κ, hκ, hκ0⟩ := hs b rfl
      have hlook : l[b]? = some κ := hκ
      by_cases hcond : r ≠ 0 ∧ signum κ ≠ signum r
      · right
        unfold runPhaseOne.systemWithArtificialVars.toTableauRow
        simp only [hlook]
        rw [ite_eq_left hcond]
        rfl
      · left
        refine ⟨b, κ, rfl, hκ, hκ0, hcond, ?_⟩
        unfold runPhaseOne.systemWithArtificialVars.toTableauRow
        simp only [hlook]
        rw [ite_eq_right hcond]
        rfl

/-- `t` is the row `toTableauRow` makes of the well-shaped equation `e` from
state `m`, and `m'` is the next state. `t` is the triple of the solver: the
basic variable, the artificial variable if one was made, and the row. For the
proofs of the phase-one files only. -/
def IsRow (m m' : Var) (e : Option Var × PolyConstraint) (t : Var × Option Var × TableauRow) :
    Prop :=
  WellShaped e ∧ runPhaseOne.systemWithArtificialVars.toTableauRow m e = .ok (m', t)

/-- **What a row made by `toTableauRow` looks like.** Seven facts, which are
all the list proofs use of a row:

* the state does not go down;
* the row has the right-hand side of the equation;
* the basic variable is a key of the row with a nonzero coefficient `β`, and
  the constant `rhs / β` of the dictionary row is non-negative, which is
  `Dict.Feasible` of the start dictionary;
* each key of the row is a key of the equation or is the artificial variable;
* the artificial variable, if there is one, is the basic variable and is the
  id after the old state, which is the new state;
* without an artificial variable, the basic variable is the slack variable of
  the equation;
* at an assignment that is 0 at the artificial variable, the row says what
  the equation says. -/
theorem IsRow.facts {m m' : Var} {e : Option Var × PolyConstraint}
    {t : Var × Option Var × TableauRow} (h : IsRow m m' e t) :
    m ≤ m' ∧ t.2.2.rhs = e.2.rhs ∧
      (∃ β, t.2.2.lhs[t.1]? = some β ∧ β ≠ 0 ∧ 0 ≤ t.2.2.rhs / β) ∧
      (∀ w, w ∈ t.2.2.lhs → w ∈ e.2.lhs ∨ t.2.1 = some w) ∧
      (∀ a, t.2.1 = some a → t.1 = a ∧ a = m + 1 ∧ m' = m + 1) ∧
      (t.2.1 = none → e.1 = some t.1) ∧
      (∀ x : Assignment, (∀ a, t.2.1 = some a → x a = 0) →
        (evalLinear t.2.2.lhs x = t.2.2.rhs ↔ evalLinear e.2.lhs x = e.2.rhs)) := by
  obtain ⟨hshape, hrun⟩ := h
  rcases toTableauRow_cases m hshape with ⟨b, κ, hb, hκ, hκ0, hcond, hrow⟩ | hrow
  · rw [hrow] at hrun
    cases hrun
    exact ⟨Nat.le_refl m, rfl, ⟨κ, hκ, hκ0, div_nonneg_of_signum_eq κ e.2.rhs hcond⟩,
      fun w hw => Or.inl hw, fun a ha => (nomatch ha), fun _ => hb, fun x _ => Iff.rfl⟩
  · rw [hrow] at hrun
    cases hrun
    refine ⟨Nat.le_succ m, rfl,
      ⟨artCoeff e.2.rhs, TreeMap.getElem?_insert_self, artCoeff_ne_zero e.2.rhs,
        div_artCoeff_nonneg e.2.rhs⟩,
      fun w hw => ?_, fun a ha => ?_, fun h => (nomatch h), fun x hx => ?_⟩
    · rcases TreeMap.mem_insert.mp hw with hk | hv
      · exact Or.inr (congrArg some (compare_eq_iff_eq.mp hk))
      · exact Or.inl hv
    · cases ha
      exact ⟨rfl, rfl, rfl⟩
    · show evalLinear (e.2.lhs.insert (m + 1) (artCoeff e.2.rhs)) x = e.2.rhs ↔ _
      rw [evalLinear_insert, hx (m + 1) rfl, Rat.mul_zero, Rat.add_zero]

end TableauRow

/-! ## One tableau row to one dictionary row: `tableauInDictionaryForm`

`tableauInDictionaryForm` maps every row of the tableau with one function of
the basic variable and the row. `dictRow` is that function, so the statements
about one dictionary row need no tableau. -/

section DictionaryRow

/-- The dictionary row `tableauInDictionaryForm` makes of the tableau row
`row` with basic variable `b`: the row solved for `b`. A row that does not
hold `b` is read as having coefficient 1 there, as in the solver. For the
proofs of the phase-one files only. -/
abbrev dictRow (b : Var) (row : TableauRow) : DictValue :=
  { varMapSum := (row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))
    constant := row.rhs / ((row.lhs[b]?).getD 1) }

/-- A lookup in `tableauInDictionaryForm t`: the dictionary row of the row `t`
has there, if it has one. The dictionary has the basic variables of the
tableau. -/
theorem getElem?_tableauInDictionaryForm (t : Tableau) (b : Var) :
    (tableauInDictionaryForm t)[b]? = t[b]?.map (dictRow b) := by
  rw [tableauInDictionaryForm, TreeMap.getElem?_map]

/-- The value of a dictionary row whose basic variable has coefficient `β` in
the tableau row: the right-hand side minus the rest of the left-hand side,
divided by `β`. It does not need `β ≠ 0`. `value_dictRow_iff` is the form to
use. -/
theorem value_dictRow {b : Var} {row : TableauRow} {β : SimplexNum} (hβ : row.lhs[b]? = some β)
    (x : Assignment) :
    (dictRow b row).value x = (row.rhs - (evalLinear row.lhs x - β * x b)) / β := by
  simp only [DictValue.value, hβ, Option.getD_some, evalLinear_map_neg_div, evalLinear_erase,
    coeff_of_getElem?_eq_some hβ]
  simp only [Rat.div_def]
  grind

/-- **The dictionary row is the tableau row solved for its basic variable.**
When the coefficient of the basic variable is not 0, an assignment satisfies
the equation `b = dictRow b row` exactly when it satisfies the tableau row. -/
theorem value_dictRow_iff {b : Var} {row : TableauRow} {β : SimplexNum}
    (hβ : row.lhs[b]? = some β) (hβ0 : β ≠ 0) (x : Assignment) :
    x b = (dictRow b row).value x ↔ evalLinear row.lhs x = row.rhs := by
  rw [value_dictRow hβ x]
  constructor
  · intro h
    have hmul := Rat.div_mul_cancel (a := row.rhs - (evalLinear row.lhs x - β * x b)) hβ0
    rw [← h] at hmul
    grind
  · intro h
    have hnum : row.rhs - (evalLinear row.lhs x - β * x b) = x b * β := by grind
    rw [hnum, Rat.mul_div_cancel hβ0]

/-- A dictionary row has coefficient 0 at its own basic variable and at every
variable that is not a key of the tableau row. The first is half of
`Dict.WellFormed` for the start dictionary; the second gives the other half,
and that no row reads the objective variable. -/
theorem coeff_dictRow_eq_zero {b w : Var} {row : TableauRow} (h : w = b ∨ w ∉ row.lhs) :
    coeff (dictRow b row).varMapSum w = 0 := by
  have hzero : (-(0 : SimplexNum)) / ((row.lhs[b]?).getD 1) = 0 := by
    rw [Rat.neg_zero, Rat.div_def, Rat.zero_mul]
  have herase : coeff (row.lhs.erase b) w = 0 := by
    rw [coeff_erase]
    rcases h with rfl | h
    · rw [ite_eq_left rfl]
    · rw [coeff_of_not_mem h, ite_self]
  show coeff ((row.lhs.erase b).map (fun _ c => (-c) / ((row.lhs[b]?).getD 1))) w = 0
  rw [coeff_map _ (fun c => (-c) / ((row.lhs[b]?).getD 1)) hzero, herase, hzero]

end DictionaryRow

end Linear.Simplex

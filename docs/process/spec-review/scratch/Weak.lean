import Linear.Simplex.Spec

/-!
# Review round 1: a solver that is wrong and still `Sound`

`junkSolver` answers one family of problems (maximise the empty objective under
no constraints). Its answer names a correct optimum, but

* the result map assigns values to variables 7 and 99, which the problem never
  mentions, and
* the `FeasibleSystem` it returns is nonsense.

`junkSolver_sound` proves that `Sound` accepts it. `junkSolver_not_soundWithKeys`
proves that the one extra field proposed in the review rejects it.

Build: `nix develop -c lake env lean docs/process/spec-review/scratch/Weak.lean`
-/

open Linear.Simplex

namespace SpecReview

/-- A nonsense system: one row, and variable 5 is at once the only slack
variable (twice), the only artificial variable and the objective variable. -/
def junkSystem : FeasibleSystem :=
  { dict := (∅ : Dict).insert 5 ⟨∅, -1⟩
    slackVars := [5, 5]
    artificialVars := [5]
    objectiveVar := 5 }

/-- Values for two variables that no problem below mentions. -/
def junkMap : VarLitMap := ((∅ : VarLitMap).insert 7 42).insert 99 (-1)

def junkSolver : Solver := fun _ objs constraints =>
  match objs, constraints with
  | [.max o], [] =>
    if o.isEmpty then some ⟨some junkSystem, [⟨.max o, .optimal junkMap⟩]⟩ else none
  | _, _ => none

theorem junkSolver_eq_some {domainMap : VarDomainMap} {objs : List ObjectiveFunction}
    {constraints : List PolyConstraint} {result : SimplexResult}
    (h : junkSolver domainMap objs constraints = some result) :
    ∃ o : VarLitMapSum, o.isEmpty ∧ objs = [.max o] ∧ constraints = [] ∧
      result = ⟨some junkSystem, [⟨.max o, .optimal junkMap⟩]⟩ := by
  unfold junkSolver at h
  split at h
  · split at h
    · rename_i o ho
      exact ⟨o, ho, rfl, rfl, (Option.some.inj h).symm⟩
    · cases h
  · cases h

theorem evalLinear_empty (expr : VarLitMapSum) (h : expr.isEmpty) (x : Assignment) :
    evalLinear expr x = 0 := by
  have hl : expr.toList = [] := by
    have := Std.TreeMap.isEmpty_toList (t := expr)
    rw [h] at this
    exact List.isEmpty_iff.mp this
  unfold evalLinear
  rw [Std.TreeMap.foldl_eq_foldl_toList, hl]
  rfl

theorem feasible_emptyObjective (domainMap : VarDomainMap) (o : VarLitMapSum) (ho : o.isEmpty)
    (x : Assignment) : Feasible domainMap [.max o] [] x := by
  refine ⟨by simp, ?_⟩
  rintro var (⟨obj, hobj, hmem⟩ | ⟨c, hc, _⟩)
  · rw [List.mem_singleton] at hobj
    subst hobj
    exact absurd hmem ((Std.TreeMap.isEmpty_iff_forall_not_mem.mp ho) var)
  · simp at hc

/-- `Sound` accepts the junk solver. -/
theorem junkSolver_sound : Sound junkSolver where
  infeasible := by
    intro domainMap objs constraints result h hnone
    obtain ⟨o, _, _, _, rfl⟩ := junkSolver_eq_some h
    cases hnone
  feasible := by
    intro domainMap objs constraints result h _
    obtain ⟨o, ho, rfl, rfl, rfl⟩ := junkSolver_eq_some h
    exact ⟨fun _ => 0, feasible_emptyObjective domainMap o ho _⟩
  objectives := by
    intro domainMap objs constraints result h _
    obtain ⟨o, _, rfl, rfl, rfl⟩ := junkSolver_eq_some h
    rfl
  optimal := by
    intro domainMap objs constraints result h r hr varValMap _
    obtain ⟨o, ho, rfl, rfl, rfl⟩ := junkSolver_eq_some h
    rw [List.mem_singleton] at hr
    subst hr
    refine ⟨feasible_emptyObjective domainMap o ho _, fun y _ => ?_⟩
    show evalLinear o y ≤ evalLinear o _
    rw [evalLinear_empty o ho, evalLinear_empty o ho]
    exact Rat.le_refl
  unbounded := by
    intro domainMap objs constraints result h r hr hout
    obtain ⟨o, _, rfl, rfl, rfl⟩ := junkSolver_eq_some h
    rw [List.mem_singleton] at hr
    subst hr
    cases hout

/-- What the junk solver says for "maximise nothing, subject to nothing". -/
example :
    junkSolver ⟨∅⟩ [.max ∅] [] = some ⟨some junkSystem, [⟨.max ∅, .optimal junkMap⟩]⟩ := rfl

/-- `Sound` plus the field proposed in finding 1. -/
structure SoundWithKeys (solve : Solver) : Prop extends Sound solve where
  /-- An optimal answer assigns only variables the problem mentions. -/
  keys : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
    ∀ var ∈ varValMap, Mentions objs constraints var

/-- The proposed field rejects the junk solver. -/
theorem junkSolver_not_soundWithKeys : ¬ SoundWithKeys junkSolver := by
  intro h
  have hm : (7 : Var) ∈ junkMap := by
    simp [junkMap, Std.TreeMap.mem_insert]
  have := h.keys ⟨∅⟩ [.max ∅] [] _ rfl ⟨.max ∅, .optimal junkMap⟩ (by simp) junkMap rfl 7 hm
  rcases this with ⟨obj, hobj, hmem⟩ | ⟨c, hc, _⟩
  · rw [List.mem_singleton] at hobj
    subst hobj
    exact Std.TreeMap.not_mem_emptyc hmem
  · simp at hc

#print axioms junkSolver_sound
#print axioms junkSolver_not_soundWithKeys

end SpecReview

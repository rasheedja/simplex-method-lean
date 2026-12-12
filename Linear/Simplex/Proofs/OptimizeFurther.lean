import Linear.Simplex.Proofs.FurtherObjective
import Linear.Simplex.Proofs.Termination

/-!
# `optimizeFurther` gives true answers, and always gives one

`optimizeFurther fuel' result obj` optimises a further objective over the
feasible system of a result of `twoPhaseSimplex`. It checks first that every
variable of the objective is one of `result.originalVars`, and rejects the
objective if not. This file proves, for a `result` that `twoPhaseSimplex`
returned for the problem `dm`, `objs`, `cs`, and for **every** objective
`obj`:

```
theorem optimizeFurther_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hrun : optimizeFurther fuel' result obj = .ok (.ok (some (.optimal m)))) :
    IsOptimal dm objs cs obj (assignmentOf m)

theorem optimizeFurther_keys (h) (hrun) : ∀ var ∈ m, Mentions objs cs var

theorem optimizeFurther_unbounded (h)
    (hrun : optimizeFurther fuel' result obj = .ok (.ok (some .unbounded))) :
    IsUnbounded dm objs cs obj

theorem optimizeFurther_infeasible (h)
    (hrun : optimizeFurther fuel' result obj = .ok (.ok none)) (x : Assignment) :
    ¬ Feasible dm objs cs x

theorem optimizeFurther_notOriginalVars (h)
    (hrun : optimizeFurther fuel' result obj = .ok (.error (.notOriginalVars vars))) :
    (∃ var, var ∈ vars) ∧ ∀ var, var ∈ vars ↔ var ∈ obj.objective ∧ ¬ Mentions objs cs var

theorem optimizeFurther_rejects_iff (h) :
    (∃ e, optimizeFurther fuel' result obj = .ok (.error e)) ↔
      ∃ var, var ∈ obj.objective ∧ ¬ Mentions objs cs var

theorem optimizeFurther_no_outcome_iff (h) :
    optimizeFurther fuel' result obj = .ok (.ok none) ↔
      (∀ var, var ∈ obj.objective → Mentions objs cs var) ∧ ∀ x, ¬ Feasible dm objs cs x

theorem optimizeFurther_of_mem_objectiveResults (h) (hr : r ∈ result.objectiveResults)
    (hle : fuel ≤ fuel') :
    optimizeFurther fuel' result r.objectiveFunction = .ok (.ok (some r.outcome))

theorem optimizeFurther_error (h) (hrun : optimizeFurther fuel' result obj = .error err) :
    err = .outOfFuel

theorem optimizeFurther_terminates (h) (obj : ObjectiveFunction) :
    ∃ fuel' answer, optimizeFurther fuel' result obj = .ok answer
```

* **Every answer is true.** `IsOptimal`, `IsUnbounded`, `Feasible` and
  `Mentions` are the notions of `Spec.lean`, for the problem that was solved.
  There is no hypothesis on the objective: the check is inside the function.
* **A rejection means what it says** (`optimizeFurther_notOriginalVars`): the
  set it reports is not empty, and holds exactly the variables of the
  objective that the problem does not mention.
* **Which answer is given** does not depend on the fuel. An objective is
  rejected exactly when it mentions a variable that the problem does not
  mention (`optimizeFurther_rejects_iff`), so an objective over the variables
  of the problem never is. Such an objective gets "no outcome" exactly when
  the problem has no feasible point (`optimizeFurther_no_outcome_iff`), and
  an outcome otherwise.
* **An objective the first call had gets the outcome the result holds**
  (`optimizeFurther_of_mem_objectiveResults`), with any fuel that is at least
  the fuel of the first call.
* **An answer is always given.** The only error is running out of fuel
  (`optimizeFurther_error`), some fuel is enough
  (`optimizeFurther_terminates`), and more fuel keeps an answer
  (`optimizeFurther_eq_ok_of_le`, which holds for any `result`). So the
  theorems above are about a run that exists, and none of them holds for want
  of an answer.

## What is not proved

* **That the outcome of a new objective is the one a call with both
  objectives reports.** When several points are optimal, nothing here says
  that `optimizeFurther` reports the point `twoPhaseSimplex` reports for the
  same objective passed with the others. The Haskell tests check that it
  does. For an objective that was passed to the first call it is proved
  (`optimizeFurther_of_mem_objectiveResults`).
* **Anything for a `result` that `twoPhaseSimplex` did not return.** The
  statements that hold for any `result` are in the sections "The check",
  "`optimizeFurther`, taken apart" and "Fuel". On such a result the function
  can report the "impossible" error of `optimizeFeasibleSystem`.

## How it is proved

The answers are those of the three steps that `Proofs/FurtherObjective.lean`
is about, and the check is the hypothesis `hobj` of its theorems. So
`optimizeFurther` is taken apart once (`optimizeFurther_eq_ok_some` and the
three statements next to it), and each soundness theorem is the theorem of
that file for the same answer. For an objective the first call had, the run
of `twoPhaseSimplex` already made the phase-two run that `optimizeFurther`
makes (`twoPhaseSimplex_eq_ok_cases`, `of_mem_zip_preprocess`).

That it answers needs one fact that file does not have: every key of the
transformed further objective is a reserved id or a key of a transformed
constraint, which is what `optimizeFeasibleSystem_error` and
`exists_dict_optimizeFeasibleSystem_ok` ask of an objective. It follows from
`mentions_cons`, which gives the variables of a transformed problem from the
variables of the problem: an objective that adds no variable to the problem
adds none to the transformed problem
(`mentions_transform_append_singleton_iff`).

## Conventions

As in `Proofs/Sound.lean`: no lemma here is `@[simp]`, and an argument that a
hypothesis determines is implicit. This file adds no definition.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## The check -/

section Check

/-- The variables the check reports: the keys of the objective that are not
original variables of the result. -/
theorem mem_notOriginalVars (result : SimplexResult) (obj : ObjectiveFunction) (var : Var) :
    var ∈ optimizeFurther.notOriginalVars result obj ↔
      var ∈ obj.objective ∧ var ∉ result.originalVars := by
  rw [optimizeFurther.notOriginalVars, mem_keysSet, mem_withoutKeys]

/-- **What the check of `optimizeFurther` decides**: nothing is reported
exactly when every key of the objective is an original variable. -/
theorem isEmpty_notOriginalVars_iff (result : SimplexResult) (obj : ObjectiveFunction) :
    (optimizeFurther.notOriginalVars result obj).isEmpty = true ↔
      ∀ var, var ∈ obj.objective → var ∈ result.originalVars := by
  rw [TreeSet.isEmpty_iff_forall_not_mem]
  refine forall_congr' fun var => ?_
  rw [mem_notOriginalVars]
  exact ⟨fun h hv => Classical.byContradiction fun hn => h ⟨hv, hn⟩, fun h hvn => hvn.2 (h hvn.1)⟩

end Check

/-! ## `optimizeFurther`, taken apart

It is the check, then a case on the feasible system, then phase two and
`postprocess`. The first two statements say what it is on each side of the
check, and they are the only place outside "Fuel" below where it is unfolded.
The other four say which run gives which answer. All hold for any `result`. -/

section Inversion

variable {fuel : Nat} {result : SimplexResult} {obj : ObjectiveFunction}

/-- An objective with a key that is not an original variable is rejected,
whatever the fuel: the answer holds the keys that are not. -/
theorem optimizeFurther_of_not_original
    (hn : ¬ ∀ var, var ∈ obj.objective → var ∈ result.originalVars) :
    optimizeFurther fuel result obj
      = .ok (.error (.notOriginalVars (optimizeFurther.notOriginalVars result obj))) := by
  have hc : (optimizeFurther.notOriginalVars result obj).isEmpty = false :=
    Bool.eq_false_iff.mpr fun he => hn ((isEmpty_notOriginalVars_iff _ _).mp he)
  unfold optimizeFurther
  dsimp only
  rw [hc]
  rfl

/-- An objective over the original variables gets no outcome when the result
has no feasible system, and otherwise the outcome of phase two on the
transformed objective, mapped back. -/
theorem optimizeFurther_of_original
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars) :
    optimizeFurther fuel result obj
      = match result.feasibleSystem with
        | none => .ok (.ok none)
        | some fs =>
          optimizeFeasibleSystem fuel (result.transforms.foldr applyTransformToObjective obj) fs
            >>= fun outcome =>
              pure (.ok (some (postprocess result.originalVars result.transforms outcome))) := by
  have hc := (isEmpty_notOriginalVars_iff _ _).mpr hobj
  unfold optimizeFurther
  dsimp only
  rw [hc]
  rfl

/-- A rejection is the answer exactly when the check fails, and it reports the
keys of the objective that are not original variables. -/
theorem optimizeFurther_eq_ok_error {e : FurtherObjectiveError} :
    optimizeFurther fuel result obj = .ok (.error e) ↔
      (¬ ∀ var, var ∈ obj.objective → var ∈ result.originalVars) ∧
        e = .notOriginalVars (optimizeFurther.notOriginalVars result obj) := by
  by_cases hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars
  · rw [optimizeFurther_of_original hobj]
    refine ⟨fun h => ?_, fun h => absurd hobj h.1⟩
    cases hfs : result.feasibleSystem with
    | none => rw [hfs] at h; cases h
    | some fs =>
      rw [hfs] at h
      obtain ⟨outcome, -, hpure⟩ := bind_eq_ok.mp h
      cases pure_eq_ok.mp hpure
  · rw [optimizeFurther_of_not_original hobj]
    constructor
    · intro h
      cases h
      exact ⟨hobj, rfl⟩
    · rintro ⟨-, rfl⟩
      rfl

/-- "No outcome" is the answer exactly when the check passes and the result
has no feasible system. -/
theorem optimizeFurther_eq_ok_none :
    optimizeFurther fuel result obj = .ok (.ok none) ↔
      (∀ var, var ∈ obj.objective → var ∈ result.originalVars) ∧
        result.feasibleSystem = none := by
  by_cases hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars
  · rw [optimizeFurther_of_original hobj]
    cases hfs : result.feasibleSystem with
    | none => exact ⟨fun _ => ⟨hobj, rfl⟩, fun _ => rfl⟩
    | some fs =>
      refine ⟨fun h => ?_, fun h => nomatch h.2⟩
      obtain ⟨outcome, -, hpure⟩ := bind_eq_ok.mp h
      cases pure_eq_ok.mp hpure
  · rw [optimizeFurther_of_not_original hobj]
    exact ⟨nofun, fun h => absurd h.1 hobj⟩

/-- An outcome is the answer exactly when the check passes, the result has a
feasible system, and phase two on the transformed objective answers with an
outcome that `postprocess` maps to it. -/
theorem optimizeFurther_eq_ok_some {o : OptimisationOutcome} :
    optimizeFurther fuel result obj = .ok (.ok (some o)) ↔
      (∀ var, var ∈ obj.objective → var ∈ result.originalVars) ∧
        ∃ fs outcome, result.feasibleSystem = some fs ∧
          optimizeFeasibleSystem fuel (result.transforms.foldr applyTransformToObjective obj) fs
            = .ok outcome ∧
          postprocess result.originalVars result.transforms outcome = o := by
  by_cases hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars
  · rw [optimizeFurther_of_original hobj]
    cases hfs : result.feasibleSystem with
    | none => exact ⟨nofun, fun ⟨_, _, _, h, _⟩ => nomatch h⟩
    | some fs =>
      constructor
      · intro h
        obtain ⟨outcome, hphase, hpure⟩ := bind_eq_ok.mp h
        cases pure_eq_ok.mp hpure
        exact ⟨hobj, fs, outcome, rfl, hphase, rfl⟩
      · rintro ⟨-, fs', outcome, hfs', hphase, rfl⟩
        cases hfs'
        exact bind_eq_ok.mpr ⟨outcome, hphase, rfl⟩
  · rw [optimizeFurther_of_not_original hobj]
    exact ⟨nofun, fun h => absurd h.1 hobj⟩

/-- An error of `optimizeFurther` is an error of phase two on the transformed
objective: the check and the case on the feasible system report none. -/
theorem optimizeFurther_eq_error {err : SolverError} :
    optimizeFurther fuel result obj = .error err ↔
      (∀ var, var ∈ obj.objective → var ∈ result.originalVars) ∧
        ∃ fs, result.feasibleSystem = some fs ∧
          optimizeFeasibleSystem fuel (result.transforms.foldr applyTransformToObjective obj) fs
            = .error err := by
  by_cases hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars
  · rw [optimizeFurther_of_original hobj]
    cases hfs : result.feasibleSystem with
    | none => exact ⟨nofun, fun ⟨_, _, h, _⟩ => nomatch h⟩
    | some fs =>
      constructor
      · intro h
        rcases bind_eq_error.mp h with hphase | ⟨outcome, -, hpure⟩
        · exact ⟨hobj, fs, rfl, hphase⟩
        · cases hpure
      · rintro ⟨-, fs', hfs', hphase⟩
        cases hfs'
        exact bind_eq_error.mpr (Or.inl hphase)
  · rw [optimizeFurther_of_not_original hobj]
    exact ⟨nofun, fun h => absurd h.1 hobj⟩

end Inversion

/-! ## Fuel

For any `result`: the fuel is used by the one run of phase two only. -/

section Fuel

variable {fuel fuel' : Nat}

/-- `optimizeFurther` with more fuel refines it with less. The check and the
case on the feasible system take no fuel. -/
theorem optimizeFurther_refines (hle : fuel ≤ fuel') (result : SimplexResult)
    (obj : ObjectiveFunction) :
    Refines (optimizeFurther fuel result obj) (optimizeFurther fuel' result obj) := by
  unfold optimizeFurther
  dsimp only
  split
  · exact Refines.refl _
  · split
    · exact Refines.refl _
    · exact Refines.bind (optimizeFeasibleSystem_refines hle _ _) (fun _ => Refines.refl _)

/-- An answer of `optimizeFurther` is kept when fuel is added. -/
theorem optimizeFurther_eq_ok_of_le (hle : fuel ≤ fuel') {result : SimplexResult}
    {obj : ObjectiveFunction} {answer : Except FurtherObjectiveError (Option OptimisationOutcome)}
    (h : optimizeFurther fuel result obj = .ok answer) :
    optimizeFurther fuel' result obj = .ok answer :=
  (optimizeFurther_refines hle result obj).eq_ok h

/-- The answer does not depend on the fuel: two runs that both answer give the
same answer. -/
theorem optimizeFurther_ok_unique {result : SimplexResult} {obj : ObjectiveFunction}
    {a a' : Except FurtherObjectiveError (Option OptimisationOutcome)}
    (h : optimizeFurther fuel result obj = .ok a) (h' : optimizeFurther fuel' result obj = .ok a') :
    a = a' := by
  rcases Nat.le_total fuel fuel' with hle | hle
  · have h'' := optimizeFurther_eq_ok_of_le hle h
    rw [h'] at h''
    exact (Except.ok.inj h'').symm
  · have h'' := optimizeFurther_eq_ok_of_le hle h'
    rw [h] at h''
    exact Except.ok.inj h''

end Fuel

/-! ## Every answer is true

For a `result` that `twoPhaseSimplex` returned, and every objective. -/

section Sound

variable {fuel fuel' : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult} {obj : ObjectiveFunction}

/-- **"Optimal" is true.** The reported point is feasible for the problem that
was solved, and no feasible point is better for the objective. -/
theorem optimizeFurther_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {m : VarLitMap} (hrun : optimizeFurther fuel' result obj = .ok (.ok (some (.optimal m)))) :
    IsOptimal dm objs cs obj (assignmentOf m) := by
  obtain ⟨hobj, fs, outcome, hfs, hphase, hm⟩ := optimizeFurther_eq_ok_some.mp hrun
  exact twoPhaseSimplex_further_optimal h hfs hobj hphase hm

/-- **The keys.** The reported point assigns values only to variables the
problem mentions. -/
theorem optimizeFurther_keys (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {m : VarLitMap} (hrun : optimizeFurther fuel' result obj = .ok (.ok (some (.optimal m)))) :
    ∀ var ∈ m, Mentions objs cs var := by
  obtain ⟨hobj, fs, outcome, hfs, hphase, hm⟩ := optimizeFurther_eq_ok_some.mp hrun
  exact twoPhaseSimplex_further_keys h hfs hobj hphase hm

/-- **"Unbounded" is true.** Feasible points of the problem that was solved
reach arbitrarily good values of the objective. -/
theorem optimizeFurther_unbounded (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hrun : optimizeFurther fuel' result obj = .ok (.ok (some .unbounded))) :
    IsUnbounded dm objs cs obj := by
  obtain ⟨hobj, fs, outcome, hfs, hphase, hu⟩ := optimizeFurther_eq_ok_some.mp hrun
  exact twoPhaseSimplex_further_unbounded h hfs hobj hphase hu

/-- **"No outcome" is true.** The problem that was solved has no feasible
point. -/
theorem optimizeFurther_infeasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hrun : optimizeFurther fuel' result obj = .ok (.ok none)) (x : Assignment) :
    ¬ Feasible dm objs cs x :=
  twoPhaseSimplex_infeasible h (optimizeFurther_eq_ok_none.mp hrun).2 x

/-- **An outcome means "feasible".** When an outcome is given, the problem that
was solved has a feasible point. -/
theorem optimizeFurther_feasible (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {o : OptimisationOutcome} (hrun : optimizeFurther fuel' result obj = .ok (.ok (some o))) :
    ∃ x, Feasible dm objs cs x := by
  obtain ⟨-, fs, -, hfs, -, -⟩ := optimizeFurther_eq_ok_some.mp hrun
  exact twoPhaseSimplex_feasible h (by rw [hfs]; rfl)

/-- **A rejection is true.** The reported set is not empty, and it holds
exactly the variables of the objective that the problem does not mention. -/
theorem optimizeFurther_notOriginalVars (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {vars : TreeSet Var}
    (hrun : optimizeFurther fuel' result obj = .ok (.error (.notOriginalVars vars))) :
    (∃ var, var ∈ vars) ∧ ∀ var, var ∈ vars ↔ var ∈ obj.objective ∧ ¬ Mentions objs cs var := by
  obtain ⟨hn, he⟩ := optimizeFurther_eq_ok_error.mp hrun
  cases he
  have hvars := (twoPhaseSimplex_transforms_originalVars h).2
  have hmem : ∀ var, var ∈ optimizeFurther.notOriginalVars result obj ↔
      var ∈ obj.objective ∧ ¬ Mentions objs cs var := fun var => by
    rw [mem_notOriginalVars, hvars, mem_collectAllVars]
  refine ⟨Classical.byContradiction fun hnone => hn fun var hvar => ?_, hmem⟩
  rw [hvars, mem_collectAllVars]
  exact Classical.byContradiction fun hm => hnone ⟨var, (hmem var).mpr ⟨hvar, hm⟩⟩

/-- **When an objective is rejected**: exactly when it mentions a variable that
the problem does not mention, with any fuel. So an objective over the
variables of the problem is never rejected. -/
theorem optimizeFurther_rejects_iff (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    (∃ e, optimizeFurther fuel' result obj = .ok (.error e)) ↔
      ∃ var, var ∈ obj.objective ∧ ¬ Mentions objs cs var := by
  have hvars := (twoPhaseSimplex_transforms_originalVars h).2
  have hiff : (¬ ∀ var, var ∈ obj.objective → var ∈ result.originalVars) ↔
      ∃ var, var ∈ obj.objective ∧ ¬ Mentions objs cs var := by
    rw [hvars]
    constructor
    · intro hn
      refine Classical.byContradiction fun hnone => hn fun var hvar => ?_
      rw [mem_collectAllVars]
      exact Classical.byContradiction fun hm => hnone ⟨var, hvar, hm⟩
    · rintro ⟨var, hvar, hm⟩ hall
      exact hm ((mem_collectAllVars objs cs var).mp (hall var hvar))
  constructor
  · rintro ⟨e, he⟩
    exact hiff.mp (optimizeFurther_eq_ok_error.mp he).1
  · intro hex
    exact ⟨_, optimizeFurther_of_not_original (hiff.mpr hex)⟩

/-- **When there is no outcome**: exactly when every variable of the objective
is mentioned by the problem and the problem has no feasible point, with any
fuel. So an objective that is not rejected gets an outcome exactly when the
problem is feasible. -/
theorem optimizeFurther_no_outcome_iff (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    optimizeFurther fuel' result obj = .ok (.ok none) ↔
      (∀ var, var ∈ obj.objective → Mentions objs cs var) ∧ ∀ x, ¬ Feasible dm objs cs x := by
  rw [optimizeFurther_eq_ok_none, (twoPhaseSimplex_transforms_originalVars h).2]
  refine and_congr (forall_congr' fun var => imp_congr Iff.rfl (mem_collectAllVars objs cs var)) ?_
  constructor
  · exact fun hnone => twoPhaseSimplex_infeasible h hnone
  · intro hinf
    cases hfs : result.feasibleSystem with
    | none => rfl
    | some fs =>
      obtain ⟨x, hx⟩ := twoPhaseSimplex_feasible h (by rw [hfs]; rfl)
      exact absurd hx (hinf x)

end Sound

/-! ## An objective the first call had

The one case of "the outcome is the one the solver reports" that needs no new
fact about the solver. -/

section AskedAgain

variable {fuel fuel' : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult}

/-- **Asked again.** An objective that was passed to `twoPhaseSimplex` gets,
from `optimizeFurther` on the result, the outcome that the result holds for
it, with any fuel that is at least the fuel of the first call. -/
theorem optimizeFurther_of_mem_objectiveResults
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) {r : ObjectiveResult}
    (hr : r ∈ result.objectiveResults) (hle : fuel ≤ fuel') :
    optimizeFurther fuel' result r.objectiveFunction = .ok (.ok (some r.outcome)) := by
  refine optimizeFurther_eq_ok_of_le hle ?_
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, -, hall, rfl⟩
  · cases hr
  · obtain ⟨⟨obj, tObj⟩, hpair, outcome, hphase, rfl⟩ :=
      exists_of_mem_of_optimizeAllObjectives_eq_ok hall hr
    obtain ⟨hmem, rfl⟩ := of_mem_zip_preprocess hpre hpair
    exact optimizeFurther_eq_ok_some.mpr
      ⟨fun var hvar => (mem_collectAllVars objs cs var).mpr (Or.inl ⟨obj, hmem, hvar⟩),
        fs, outcome, rfl, hphase, rfl⟩

end AskedAgain

/-! ## An answer is always given

For a `result` that `twoPhaseSimplex` returned, and every objective: no
"impossible" error, and some fuel is enough. -/

section Answers

variable {fuel fuel' : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult} {obj : ObjectiveFunction}

/-- An objective whose variables the problem already mentions adds no variable
to the transformed problem either, whatever the transforms. -/
theorem mentions_transform_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (ts : List VarTransform)
    (w : Var) :
    Mentions (transformObjectives ts (objs ++ [obj])) (transformConstraints ts cs) w ↔
      Mentions (transformObjectives ts objs) (transformConstraints ts cs) w := by
  induction ts generalizing w with
  | nil =>
    rw [transformObjectives_nil, transformObjectives_nil, transformConstraints_nil]
    exact mentions_append_singleton_iff hobj w
  | cons t ts ih =>
    rw [mentions_cons, mentions_cons]
    cases t with
    | addUpperBound v u => exact or_congr (ih w) Iff.rfl
    | shift v f s => exact or_congr (and_congr (ih w) Iff.rfl) (and_congr Iff.rfl (ih v))
    | split v p n => exact or_congr (and_congr (ih w) Iff.rfl) (and_congr Iff.rfl (ih v))
    | fix v a => exact and_congr (ih w) Iff.rfl

/-- **The further run, for the questions of this section.** The feasible
system represents some constraints with some reserved ids, and every key of
the transformed further objective is one of those ids or a key of one of those
constraints. This is what `optimizeFeasibleSystem_error` and
`exists_dict_optimizeFeasibleSystem_ok` ask for. -/
theorem exists_represents_of_further (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {fs : FeasibleSystem} (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars) :
    ∃ (reserved : TreeSet Var) (tCs : List PolyConstraint), fs.Represents reserved tCs ∧
      ∀ v, v ∈ (result.transforms.foldr applyTransformToObjective obj).objective →
        v ∈ reserved ∨ ∃ c ∈ tCs, v ∈ c.lhs := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, hres, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs', rs, hrep, -, rfl⟩
  · cases hfs
  · obtain rfl : fs' = fs := Option.some.inj hfs
    have hobj' : ∀ var, var ∈ obj.objective → Mentions objs cs var :=
      fun var hvar => (mem_collectAllVars objs cs var).mp (hobj var hvar)
    obtain ⟨rfl, rfl, -⟩ := preprocess_eq hpre
    refine ⟨reserved, _, hrep, fun v hv => ?_⟩
    have hm : Mentions (transformObjectives ts (objs ++ [obj])) (transformConstraints ts cs) v :=
      Or.inl ⟨ts.foldr applyTransformToObjective obj,
        List.mem_map.mpr ⟨obj, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩, hv⟩
    rcases (mentions_transform_append_singleton_iff hobj' ts v).mp hm with ⟨o, ho, hvo⟩ | hc
    · exact Or.inl (hres o ho v hvo)
    · exact Or.inr hc

/-- **The only error of `optimizeFurther` is running out of fuel.** On a
result of `twoPhaseSimplex` it does not reach a state the Haskell treats as
impossible, for any objective and any fuel. -/
theorem optimizeFurther_error (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    {err : SolverError} (hrun : optimizeFurther fuel' result obj = .error err) :
    err = .outOfFuel := by
  obtain ⟨hobj, fs, hfs, hphase⟩ := optimizeFurther_eq_error.mp hrun
  obtain ⟨reserved, tCs, hrep, hkeys⟩ := exists_represents_of_further h hfs hobj
  exact optimizeFeasibleSystem_error hrep hkeys hphase

/-- **`optimizeFurther` terminates**: for a result of `twoPhaseSimplex` and
every objective there is an amount of fuel with which it answers. Not claimed:
how much fuel that is. -/
theorem optimizeFurther_terminates (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (obj : ObjectiveFunction) : ∃ fuel' answer, optimizeFurther fuel' result obj = .ok answer := by
  by_cases hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars
  · cases hfs : result.feasibleSystem with
    | none => exact ⟨0, _, optimizeFurther_eq_ok_none.mpr ⟨hobj, hfs⟩⟩
    | some fs =>
      obtain ⟨reserved, tCs, hrep, hkeys⟩ := exists_represents_of_further h hfs hobj
      obtain ⟨z, d, hf, hz, hok⟩ := exists_dict_optimizeFeasibleSystem_ok hrep hkeys
      obtain ⟨fuel', r, hr⟩ := simplexPivot_terminates z d hf hz
      obtain ⟨o, ho⟩ := hok fuel' ⟨r, hr⟩
      exact ⟨fuel', _, optimizeFurther_eq_ok_some.mpr ⟨hobj, fs, o, hfs, ho, rfl⟩⟩
  · exact ⟨0, _, optimizeFurther_of_not_original hobj⟩

/-- **From some fuel on, the answer is the same**, for a result of
`twoPhaseSimplex` and every objective. -/
theorem exists_fuel_optimizeFurther_eq_ok (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (obj : ObjectiveFunction) :
    ∃ fuel₀ answer, ∀ fuel', fuel₀ ≤ fuel' → optimizeFurther fuel' result obj = .ok answer := by
  obtain ⟨fuel₀, answer, hanswer⟩ := optimizeFurther_terminates h obj
  exact ⟨fuel₀, answer, fun _ hle => optimizeFurther_eq_ok_of_le hle hanswer⟩

end Answers

end Linear.Simplex

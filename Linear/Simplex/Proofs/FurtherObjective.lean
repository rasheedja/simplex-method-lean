import Linear.Simplex.Proofs.Sound

/-!
# A further objective over a returned feasible system

A `SimplexResult` holds the feasible system that phase one found, in the
transformed variables, and the two values that relate it to the problem as
given: the transforms and the original variables. With them a caller can
optimise an objective that was not passed to `twoPhaseSimplex`:

1. apply the transforms to the objective, in the order `preprocess` does
   (`result.transforms.foldr applyTransformToObjective obj`);
2. run `optimizeFeasibleSystem` on it over `result.feasibleSystem`;
3. map the outcome back with
   `postprocess result.originalVars result.transforms`.

This file proves that what comes out is true of the problem as given, when
every variable of the objective is one of `result.originalVars`:

```
theorem twoPhaseSimplex_further_optimal (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    IsOptimal dm objs cs obj (assignmentOf m)

theorem twoPhaseSimplex_further_unbounded (h) (hfs) (hobj) (hrun)
    (hu : postprocess result.originalVars result.transforms outcome = .unbounded) :
    IsUnbounded dm objs cs obj
```

`IsOptimal dm objs cs obj` and `IsUnbounded dm objs cs obj` are the notions of
`Spec.lean` for the problem that was solved: the feasible points are those of
`objs` and `cs`, and `obj` is compared on them. The fuel of the further run,
`fuel'`, need not be the fuel of the first.

## What is not proved

* **That the further run answers.** Not here: the theorems of this file say
  that an answer is true. `Proofs/OptimizeFurther.lean` proves that the run
  answers, for `optimizeFurther`, the function that makes these three steps
  after checking `hobj`.
* **That the outcome is the one a call with both objectives reports.** When
  several points are optimal, nothing here says that the further run reports
  the point `twoPhaseSimplex` reports for the same objective passed with the
  others. The Haskell tests check that it does.
* **Anything for an objective with a variable outside `result.originalVars`.**
  The hypothesis `hobj` is needed: such a variable has no transform, and its
  id may be one that `preprocess` or phase one gave to a variable of its own.
  `optimizeFurther` rejects such an objective.

## How it is proved

Nothing new about the solver is needed. An objective whose variables are all
mentioned by the problem can be added to the list of objectives without
changing which variables are mentioned (`mentions_append_singleton_iff`). So
`collectAllVars` gives a set with the same members
(`collectAllVars_append_singleton_equiv`), and `preprocess` reads its set of
variables through `toList` and `max?` only, which are equal for two such sets.
Hence `preprocess` of the longer list returns the same transforms and
constraints, and the transformed objectives with the transform of the new one
at the end (`preprocess_append_singleton`). The feasible system represents the
same transformed constraints, so the theorems of `Proofs/PhaseTwo.lean` and
`Proofs/Preprocess.lean` apply to the longer list as they are, and their
conclusions for the longer list are the conclusions for the list as given.

`twoPhaseSimplex_transforms_originalVars` says what the two stored values are.

## Conventions

As in `Proofs/Sound.lean`: no lemma here is `@[simp]`, and an argument that a
hypothesis determines is implicit. This file adds no definition.
-/

namespace Linear.Simplex

set_option autoImplicit false

open Std

/-! ## An objective that mentions no new variable -/

section Append

variable {dm : VarDomainMap} {objs : List ObjectiveFunction} {cs : List PolyConstraint}
  {obj : ObjectiveFunction}

/-- Adding an objective whose variables the problem already mentions adds no
mentioned variable. -/
theorem mentions_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (var : Var) :
    Mentions (objs ++ [obj]) cs var ↔ Mentions objs cs var := by
  constructor
  · rintro (⟨o, ho, hv⟩ | hc)
    · rcases List.mem_append.mp ho with ho | ho
      · exact Or.inl ⟨o, ho, hv⟩
      · rw [List.mem_singleton] at ho
        subst ho
        exact hobj var hv
    · exact Or.inr hc
  · rintro (⟨o, ho, hv⟩ | hc)
    · exact Or.inl ⟨o, List.mem_append_left _ ho, hv⟩
    · exact Or.inr hc

/-- So the feasible points are the same. -/
theorem feasible_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (x : Assignment) :
    Feasible dm (objs ++ [obj]) cs x ↔ Feasible dm objs cs x :=
  and_congr Iff.rfl
    (forall_congr' fun var => imp_congr (mentions_append_singleton_iff hobj var) Iff.rfl)

/-- So is "optimal", for any objective. -/
theorem isOptimal_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (o : ObjectiveFunction)
    (x : Assignment) : IsOptimal dm (objs ++ [obj]) cs o x ↔ IsOptimal dm objs cs o x :=
  and_congr (feasible_append_singleton_iff hobj x)
    (forall_congr' fun y => imp_congr (feasible_append_singleton_iff hobj y) Iff.rfl)

/-- So is "unbounded", for any objective. -/
theorem isUnbounded_append_singleton_iff
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (o : ObjectiveFunction) :
    IsUnbounded dm (objs ++ [obj]) cs o ↔ IsUnbounded dm objs cs o :=
  forall_congr' fun _ =>
    exists_congr fun y => and_congr (feasible_append_singleton_iff hobj y) Iff.rfl

/-- `collectAllVars` of the longer list has the same members. The two sets
need not be equal as trees. -/
theorem collectAllVars_append_singleton_equiv
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) :
    (collectAllVars (objs ++ [obj]) cs).Equiv (collectAllVars objs cs) :=
  TreeSet.Equiv.of_forall_mem_iff fun var => by
    rw [mem_collectAllVars, mem_collectAllVars]
    exact mentions_append_singleton_iff hobj var

/-- `restrictKeys` looks at its set through membership only. -/
theorem restrictKeys_collectAllVars_append_singleton
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var) (m : VarLitMap) :
    restrictKeys m (collectAllVars (objs ++ [obj]) cs)
      = restrictKeys m (collectAllVars objs cs) := by
  have hfun : (fun (k : Var) (_ : SimplexNum) => (collectAllVars (objs ++ [obj]) cs).contains k)
      = fun k _ => (collectAllVars objs cs).contains k :=
    funext fun _ => funext fun _ => (collectAllVars_append_singleton_equiv hobj).contains_eq
  unfold restrictKeys
  rw [hfun]

/-- **`preprocess` of the longer list.** The same transforms and the same
transformed constraints, and the transform of the new objective after the
transformed objectives. -/
theorem preprocess_append_singleton {tObjs : List ObjectiveFunction}
    {tCs : List PolyConstraint} {ts : List VarTransform}
    (hobj : ∀ var, var ∈ obj.objective → Mentions objs cs var)
    (hpre : preprocess (collectAllVars objs cs) objs dm cs = (tObjs, tCs, ts)) :
    preprocess (collectAllVars (objs ++ [obj]) cs) (objs ++ [obj]) dm cs
      = (tObjs ++ [ts.foldr applyTransformToObjective obj], tCs, ts) := by
  obtain ⟨⟨tObjs', tCs', ts'⟩, hpre'⟩ :
      ∃ p, preprocess (collectAllVars (objs ++ [obj]) cs) (objs ++ [obj]) dm cs = p :=
    ⟨_, rfl⟩
  obtain ⟨rfl, rfl, hts⟩ := preprocess_eq hpre
  obtain ⟨rfl, rfl, hts'⟩ := preprocess_eq hpre'
  have he := collectAllVars_append_singleton_equiv (cs := cs) hobj
  rw [he.toList_eq, he.max?_eq, ← hts] at hts'
  subst hts'
  rw [hpre']
  simp only [transformObjectives, List.map_append, List.map_cons, List.map_nil]

end Append

/-! ## The stored values, and the further objective -/

section Further

variable {fuel fuel' : Nat} {dm : VarDomainMap} {objs : List ObjectiveFunction}
  {cs : List PolyConstraint} {result : SimplexResult} {fs : FeasibleSystem}
  {obj : ObjectiveFunction} {outcome : OptimisationOutcome}

/-- **The stored values.** The transforms of a result are the ones
`preprocess` generated, and its original variables are `collectAllVars` of the
problem, whether or not the problem is feasible. -/
theorem twoPhaseSimplex_transforms_originalVars
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) :
    result.transforms = (preprocess (collectAllVars objs cs) objs dm cs).2.2 ∧
      result.originalVars = collectAllVars objs cs := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rw [hpre]
  rcases hcase with ⟨-, rfl⟩ | ⟨fs, rs, -, -, rfl⟩ <;> exact ⟨rfl, rfl⟩

/-- **The further run, traced back.** With the results of `preprocess` named:
the feasible system represents the transformed constraints, the further
objective and its transform are a pair of the longer list of objectives, and
the two stored values are the transforms and the variables of the problem. -/
theorem exists_of_further (h : twoPhaseSimplex fuel dm objs cs = .ok result)
    (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars) :
    ∃ tObjs tCs ts reserved,
      (∀ var, var ∈ obj.objective → Mentions objs cs var) ∧
      preprocess (collectAllVars (objs ++ [obj]) cs) (objs ++ [obj]) dm cs
        = (tObjs ++ [ts.foldr applyTransformToObjective obj], tCs, ts) ∧
      fs.Represents reserved tCs ∧
      (obj, ts.foldr applyTransformToObjective obj)
        ∈ (objs ++ [obj]).zip (tObjs ++ [ts.foldr applyTransformToObjective obj]) ∧
      result.transforms = ts ∧ result.originalVars = collectAllVars objs cs := by
  obtain ⟨tObjs, tCs, ts, reserved, hpre, -, hcase⟩ := twoPhaseSimplex_eq_ok_cases h
  rcases hcase with ⟨-, rfl⟩ | ⟨fs', rs, hrep, -, rfl⟩
  · cases hfs
  · obtain rfl : fs' = fs := Option.some.inj hfs
    have hobj' : ∀ var, var ∈ obj.objective → Mentions objs cs var :=
      fun var hvar => (mem_collectAllVars objs cs var).mp (hobj var hvar)
    refine ⟨tObjs, tCs, ts, reserved, hobj', preprocess_append_singleton hobj' hpre, hrep, ?_,
      rfl, rfl⟩
    rw [List.zip_append (length_of_preprocess hpre).symm]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

/-- "Optimal" and the keys together, as in `twoPhaseSimplex_optimal_and_keys`. -/
theorem twoPhaseSimplex_further_optimal_and_keys
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    IsOptimal dm objs cs obj (assignmentOf m) ∧ ∀ var ∈ m, Mentions objs cs var := by
  obtain ⟨tObjs, tCs, ts, reserved, hobj', hpre', hrep, hpair, hts, hvars⟩ :=
    exists_of_further h hfs hobj
  rw [hts] at hrun
  rw [hts, hvars] at hm
  cases outcome with
  | unbounded => cases hm
  | optimal m₀ =>
    have hpost :
        postprocess (collectAllVars (objs ++ [obj]) cs) ts (.optimal m₀) = .optimal m := by
      rw [← hm]
      show OptimisationOutcome.optimal (restrictKeys _ _) = .optimal (restrictKeys _ _)
      rw [restrictKeys_collectAllVars_append_singleton hobj']
    obtain ⟨hopt, hkeys⟩ := postprocess_eq_optimal hpre' hpair
      (isOptimalNonneg_of_optimizeFeasibleSystem_eq_ok hrep (List.of_mem_zip hpair).2 hrun) hpost
    exact ⟨(isOptimal_append_singleton_iff hobj' obj _).mp hopt,
      fun var hvar => (mentions_append_singleton_iff hobj' var).mp (hkeys var hvar)⟩

/-- **A further objective, "optimal".** For a result of `twoPhaseSimplex` with
a feasible system, and an objective over the original variables: if phase two,
run on the transformed objective over that feasible system, gives an outcome
that `postprocess` maps to "optimal" with a point, then the point is feasible
for the problem that was solved and no feasible point is better for the
objective. -/
theorem twoPhaseSimplex_further_optimal
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    IsOptimal dm objs cs obj (assignmentOf m) :=
  (twoPhaseSimplex_further_optimal_and_keys h hfs hobj hrun hm).1

/-- **A further objective, the keys.** The reported map assigns values only to
variables the problem mentions. -/
theorem twoPhaseSimplex_further_keys
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    {m : VarLitMap}
    (hm : postprocess result.originalVars result.transforms outcome = .optimal m) :
    ∀ var ∈ m, Mentions objs cs var :=
  (twoPhaseSimplex_further_optimal_and_keys h hfs hobj hrun hm).2

/-- **A further objective, "unbounded".** Under the same hypotheses, if the
outcome is mapped to "unbounded", feasible points of the problem that was
solved reach arbitrarily good values of the objective. -/
theorem twoPhaseSimplex_further_unbounded
    (h : twoPhaseSimplex fuel dm objs cs = .ok result) (hfs : result.feasibleSystem = some fs)
    (hobj : ∀ var, var ∈ obj.objective → var ∈ result.originalVars)
    (hrun : optimizeFeasibleSystem fuel'
      (result.transforms.foldr applyTransformToObjective obj) fs = .ok outcome)
    (hu : postprocess result.originalVars result.transforms outcome = .unbounded) :
    IsUnbounded dm objs cs obj := by
  obtain ⟨tObjs, tCs, ts, reserved, hobj', hpre', hrep, hpair, hts, -⟩ :=
    exists_of_further h hfs hobj
  rw [hts] at hrun
  cases outcome with
  | optimal m₀ => cases hu
  | unbounded =>
    exact (isUnbounded_append_singleton_iff hobj' obj).mp
      (isUnbounded_of_preprocess hpre' hpair
        (isUnboundedNonneg_of_optimizeFeasibleSystem_eq_ok hrep hrun _))

end Further

end Linear.Simplex

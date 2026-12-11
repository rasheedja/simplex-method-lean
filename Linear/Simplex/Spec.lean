import Linear.Simplex.Types

/-!
# Specification

What it means for a solver to be *sound*. This file contains no algorithm and
no proofs: it is the part of the development a human has to read and agree
with. Everything else is checked by Lean against it. The machine-checked facts
about these definitions (what each one means, what `Sound` implies and which
wrong solvers it rejects) are in `SpecSanity.lean`.
-/

namespace Linear.Simplex

/-- A value for every variable. -/
abbrev Assignment := Var → SimplexNum

/-- The value of a linear expression: the sum of `coefficient * x var`. -/
def evalLinear (expr : VarLitMapSum) (x : Assignment) : SimplexNum :=
  expr.foldl (fun acc var coeff => acc + coeff * x var) 0

/-- The assignment a result map stands for. A variable absent from the map is 0. -/
def assignmentOf (varValMap : VarLitMap) : Assignment :=
  fun var => varValMap.getD var 0

/-- The constraint holds under the assignment. -/
def PolyConstraint.Holds (x : Assignment) : PolyConstraint → Prop
  | .leq lhs rhs => evalLinear lhs x ≤ rhs
  | .geq lhs rhs => evalLinear lhs x ≥ rhs
  | .eq lhs rhs => evalLinear lhs x = rhs

/-- The value lies within the domain's bounds. -/
def VarDomain.Contains (domain : VarDomain) (value : SimplexNum) : Prop :=
  (∀ l, domain.lowerBound = some l → l ≤ value) ∧
  (∀ u, domain.upperBound = some u → value ≤ u)

/-- The domain of a variable. A variable not in the map is unbounded. -/
def VarDomainMap.domainOf (domainMap : VarDomainMap) (var : Var) : VarDomain :=
  domainMap.unVarDomainMap.getD var unbounded

/-- The variable is a key of some objective or of some constraint's left-hand
side (a key with coefficient 0 counts). -/
def Mentions (objs : List ObjectiveFunction) (constraints : List PolyConstraint) (var : Var) : Prop :=
  (∃ obj ∈ objs, var ∈ obj.objective) ∨ (∃ c ∈ constraints, var ∈ c.lhs)

/-- `x` is a feasible point of the problem: every constraint holds and every
mentioned variable is within its domain.

"Mentioned" means a key of some constraint or of any objective passed in the
same call (see `Mentions`). So all objectives of a call share one feasible set,
and a bound on a variable that only an objective mentions is enforced.

The domain of a variable that the problem never mentions is ignored, even an
empty one (lower bound above upper bound). That case aside, this is textbook
feasibility: `feasiblePlain_of_feasible` in `SpecSanity.lean`. -/
def Feasible (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (x : Assignment) : Prop :=
  (∀ c ∈ constraints, c.Holds x) ∧
  (∀ var, Mentions objs constraints var → (domainMap.domainOf var).Contains (x var))

/-- The value of the objective at `x`. -/
def ObjectiveFunction.value (obj : ObjectiveFunction) (x : Assignment) : SimplexNum :=
  evalLinear obj.objective x

/-- `x` is at least as good as `y` for this objective. -/
def ObjectiveFunction.NoWorse (obj : ObjectiveFunction) (x y : Assignment) : Prop :=
  match obj with
  | .max _ => obj.value y ≤ obj.value x
  | .min _ => obj.value x ≤ obj.value y

/-- `y` is strictly better than the given objective value. -/
def ObjectiveFunction.Beats (obj : ObjectiveFunction) (y : Assignment) (bound : SimplexNum) : Prop :=
  match obj with
  | .max _ => bound < obj.value y
  | .min _ => obj.value y < bound

/-- `x` is feasible and no feasible point is better. -/
def IsOptimal (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (obj : ObjectiveFunction) (x : Assignment) : Prop :=
  Feasible domainMap objs constraints x ∧
  ∀ y, Feasible domainMap objs constraints y → obj.NoWorse x y

/-- Every objective value is beaten by some feasible point. -/
def IsUnbounded (domainMap : VarDomainMap) (objs : List ObjectiveFunction)
    (constraints : List PolyConstraint) (obj : ObjectiveFunction) : Prop :=
  ∀ bound, ∃ y, Feasible domainMap objs constraints y ∧ obj.Beats y bound

/-- The shape of `twoPhaseSimplex`, without logging. `none` means no answer: the
solver ran out of fuel, or reached a state the Haskell treats as impossible (an
`error` call). -/
abbrev Solver :=
  VarDomainMap → List ObjectiveFunction → List PolyConstraint → Option SimplexResult

/-- Every answer the solver gives is true.

Not claimed: that the solver answers at all (`none` is always allowed); which
optimal point is reported when several exist; anything about the contents of
`feasibleSystem` beyond `none`/`some` (it describes the solver's internal,
transformed problem, not the caller's); anything about `transforms` and
`originalVars`. -/
structure Sound (solve : Solver) : Prop where
  /-- "Infeasible" means there is no feasible point. -/
  infeasible : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    result.feasibleSystem = none →
    ∀ x, ¬ Feasible domainMap objs constraints x
  /-- "Feasible" means there is a feasible point. -/
  feasible : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    result.feasibleSystem.isSome →
    ∃ x, Feasible domainMap objs constraints x
  /-- A feasible answer has one result per requested objective, in order. -/
  objectives : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    result.feasibleSystem.isSome →
    result.objectiveResults.map (·.objectiveFunction) = objs
  /-- "Optimal" means the reported point is feasible and no feasible point is better. -/
  optimal : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
    IsOptimal domainMap objs constraints r.objectiveFunction (assignmentOf varValMap)
  /-- An optimal answer assigns values only to variables the problem mentions. -/
  keys : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, ∀ varValMap, r.outcome = .optimal varValMap →
    ∀ var ∈ varValMap, Mentions objs constraints var
  /-- "Unbounded" means feasible points reach arbitrarily good objective values. -/
  unbounded : ∀ domainMap objs constraints result,
    solve domainMap objs constraints = some result →
    ∀ r ∈ result.objectiveResults, r.outcome = .unbounded →
    IsUnbounded domainMap objs constraints r.objectiveFunction

end Linear.Simplex

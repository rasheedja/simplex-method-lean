import Linear.Simplex.Spec
import Linear.Simplex.Util

/-!
# Two-phase simplex

Mirrors `Linear.Simplex.Solver.TwoPhase` of the Haskell `simplex-method`
library, function for function, without the logging.

* `findFeasibleSolution` performs phase one.
* `optimizeFeasibleSystem` performs phase two.
* `twoPhaseSimplex` performs both, and supports variable domains through its
  `VarDomainMap` argument.
* `optimizeFurther` optimises a further objective over the feasible system of
  a result of `twoPhaseSimplex`.
* `solve` is `twoPhaseSimplex` in the shape `Spec.lean` asks for.

How the translation reads:

* A Haskell `where` helper `h` of a function `f` is the definition `f.h`, and
  the variables it captures are its leading parameters: first those of the
  enclosing function, then the enclosing `where` bindings, then the variables
  bound by a pattern, each group in the order the Haskell binds them.
* A call to `error` is `throw (.impossible _)`, so a function that can reach
  one returns `Except SolverError _`.
* The Haskell recursion on pivots has no bound. Here `simplexPivot` recurses
  on a `fuel : Nat` and gives `.outOfFuel` at zero. Every function that reaches
  `simplexPivot` takes the fuel as its first argument and hands each call of
  `simplexPivot` the full amount.
* Definitions come in dependency order, so `pivot` is first and
  `twoPhaseSimplex` last, the reverse of the Haskell file.
-/

set_option autoImplicit false

namespace Linear.Simplex

/-! ## `pivot` -/

/-- Drops the entering variable's term from a row. -/
def pivot.filterOutEnteringVarTerm (enteringVariable : Var) (varMapSum : VarLitMapSum) :
    VarLitMapSum :=
  varMapSum.erase enteringVariable

def pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff
    (enteringVariableCoeff : SimplexNum) (value : SimplexNum) : SimplexNum :=
  value / (-enteringVariableCoeff)

/-- The leaving variable's row, solved for the entering variable: the entering
variable moves to the basis and the leaving variable takes its place in the row. -/
def pivot.pivotEnteringRow (leavingVariable enteringVariable : Var) (dictEntertingRow : DictValue)
    (enteringVariableCoeff : SimplexNum) : DictValue :=
  { varMapSum :=
      ((pivot.filterOutEnteringVarTerm enteringVariable dictEntertingRow.varMapSum).insert
          leavingVariable (-1)).map
        (fun _ coeff =>
          pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff enteringVariableCoeff coeff)
    constant :=
      pivot.pivotEnteringRow.divideByNegatedEnteringVariableCoeff enteringVariableCoeff
        dictEntertingRow.constant }

/-- Substitutes the pivot equation into one row. A row that does not mention
the entering variable is already in the new dictionary. -/
def pivot.substitute (enteringVariable : Var) (pivotEnteringRow : DictValue) (row : DictValue) :
    DictValue :=
  match row.varMapSum[enteringVariable]? with
  | some subsCoeff =>
    { varMapSum :=
        combineVarLitMapSums
          (pivotEnteringRow.varMapSum.map (fun _ coeff => subsCoeff * coeff))
          (pivot.filterOutEnteringVarTerm enteringVariable row.varMapSum)
      constant := subsCoeff * pivotEnteringRow.constant + row.constant }
  | none => row

/-- Substitutes the pivot equation into every other row, then swaps the leaving
row for the pivot row. -/
def pivot.updatedRows (leavingVariable enteringVariable : Var) (dict : Dict)
    (pivotEnteringRow : DictValue) : Dict :=
  ((dict.erase leavingVariable).map
      (fun _ row => pivot.substitute enteringVariable pivotEnteringRow row)).insert
    enteringVariable pivotEnteringRow

/-- Pivots a dictionary on the two given variables. The first is the leaving
basic variable, the second the entering non-basic variable.

Expects the entering variable to be present in the row of the leaving
variable, each row to have a unique basic variable, and no basic variable to
appear on the right-hand side of any equation. -/
def pivot (leavingVariable enteringVariable : Var) (dict : Dict) : Except SolverError Dict :=
  match dict[leavingVariable]? with
  | none => throw (.impossible "pivot: Basic variable not found in Dict")
  | some dictEntertingRow =>
    match dictEntertingRow.varMapSum[enteringVariable]? with
    | some enteringVariableCoeff =>
      pure
        (pivot.updatedRows leavingVariable enteringVariable dict
          (pivot.pivotEnteringRow leavingVariable enteringVariable dictEntertingRow
            enteringVariableCoeff))
    | none => throw (.impossible "pivot: non basic variable not found in basic row")

/-! ## `simplexPivot` -/

/-- The candidates for leaving the basis: for every row other than the
objective's that limits the entering variable, the step it allows and its
basic variable. -/
def simplexPivot.ratioTest.ratios (objectiveVar : Var) (dict : Dict) (enteringVar : Var) :
    List (SimplexNum × Var) :=
  dict.toList.filterMap (fun (basicVar, row) =>
    if basicVar ≠ objectiveVar then
      match row.varMapSum[enteringVar]? with
      | some coeff =>
        if coeff < 0 ∧ row.constant ≥ 0 then some (row.constant / (-coeff), basicVar) else none
      | none => none
    else none)

/-- The leaving variable for the given entering variable, or `none` when no row
limits it. The pair order first minimises the step, then the leaving variable. -/
def simplexPivot.ratioTest (objectiveVar : Var) (dict : Dict) (enteringVar : Var) : Option Var :=
  match
    minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))
      (simplexPivot.ratioTest.ratios objectiveVar dict enteringVar)
  with
  | none => none
  | some smallest => some smallest.2

/-- Pivots a feasible dictionary using Bland's anti-cycling rule in both
phases: the least-index improving non-basic variable enters, and the
least-index basic variable among the minimum-ratio ties leaves. The objective
row is not a non-negative basic variable and does not constrain the ratio test.

The `Var` is the objective variable. Its row must already be in the dictionary:
the objective is an ordinary row that is read, pivoted and returned like any
other. `none` means the objective is unbounded.

The first argument is the fuel: `n` pivots need fuel `n + 1`. The Haskell has a
log-only pivot number in this position. -/
def simplexPivot : Nat → Var → Dict → Except SolverError (Option Dict)
  | 0, _, _ => throw .outOfFuel
  | fuel + 1, objectiveVar, dictionary =>
    match dictionary[objectiveVar]? with
    | none => throw (.impossible "simplexPivot: objective row missing from the dictionary")
    | some objectiveRow =>
      match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
      | none => pure (some dictionary)
      | some pivotNonBasicVar =>
        match simplexPivot.ratioTest objectiveVar dictionary pivotNonBasicVar with
        | none => pure none
        | some pivotBasicVar => do
          let pivotedDict ← pivot pivotBasicVar pivotNonBasicVar dictionary
          simplexPivot fuel objectiveVar pivotedDict

/-! ## Phase one -/

/-- Collects all variables appearing in the objective functions and constraints. -/
def collectAllVars (objFunctions : List ObjectiveFunction) (constraints : List PolyConstraint) :
    Std.TreeSet Var :=
  unions
    (objFunctions.map (fun objFunction => keysSet objFunction.objective)
      ++ constraints.map (fun constraint => keysSet constraint.lhs))

/-- Is the given `PolyConstraint` constant, i.e. does it involve no variable at
all? A constant constraint has only zero coefficients on its left-hand side (an
empty left-hand side included), so it is either a tautology like `0 ≤ 1` or a
contradiction like `0 ≤ -1`. -/
def isConstantConstraint (constraint : PolyConstraint) : Bool :=
  constraint.lhs.toList.all (fun entry => entry.2 == 0)

/-- Can the given constant constraint never hold? -/
def isContradiction : PolyConstraint → Bool
  | .leq _ r => 0 > r
  | .geq _ r => 0 < r
  | .eq _ r => 0 != r

/-- The constant constraints of the given system that cannot hold for any
variable assignment. -/
def contradictingConstantConstraints (constraints : List PolyConstraint) : List PolyConstraint :=
  ((simplifySystem constraints).filter isConstantConstraint).filter isContradiction

/-- Removes one artificial variable from the basis. Its row must have a zero
constant, so pivoting it out on any nonzero non-artificial coefficient, of
either sign, is degenerate and preserves feasibility. A row with no such
coefficient is redundant once the artificials are zero, and is deleted. -/
def runPhaseOne.removeArtificialBasics.removeBasic (artificialVarSet : Std.TreeSet Var)
    (dict : Dict) (artificialVar : Var) : Except SolverError Dict :=
  match dict[artificialVar]? with
  | none => pure dict
  | some row =>
    if row.constant ≠ 0 then
      throw (.impossible "removeArtificialBasics: artificial basic variable is nonzero")
    else
      match
        ((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?
      with
      | none => pure (dict.erase artificialVar)
      | some enteringVar => pivot artificialVar enteringVar dict

/-- Removes every artificial variable from the dictionary, from the basis and
from the rows. Called only after the phase-one optimum has been verified to be
zero. -/
def runPhaseOne.removeArtificialBasics (artificialVars : List Var)
    (artificialVarSet : Std.TreeSet Var) (dictionary : Dict) : Except SolverError Dict := do
  let withoutArtificialBasics ←
    artificialVars.foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)
      dictionary
  pure
    (withoutArtificialBasics.map
      (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet }))

/-- A slack variable with coefficient 1 (`leq`) or -1 (`geq`) turns the
constraint into an equation. -/
def runPhaseOne.systemInStandardForm.withSlackVar (nextFreshId : Var) (coeff : SimplexNum)
    (v : VarLitMapSum) (r : SimplexNum) : Var × (Option Var × PolyConstraint) :=
  let slackVar := nextFreshId + 1
  (slackVar, (some slackVar, .eq (v.insert slackVar coeff) r))

/-- An equation needs no slack variable and starts with no basic variable. -/
def runPhaseOne.systemInStandardForm.toStandardEquation (nextFreshId : Var) :
    PolyConstraint → Var × (Option Var × PolyConstraint)
  | .eq v r => (nextFreshId, (none, .eq v r))
  | .leq v r => runPhaseOne.systemInStandardForm.withSlackVar nextFreshId 1 v r
  | .geq v r => runPhaseOne.systemInStandardForm.withSlackVar nextFreshId (-1) v r

/-- Converts a system of `PolyConstraint`s to standard form, a system of only
equations, adding slack variables where necessary. Each equation comes with its
basic variable: the slack variable, or `none` for a constraint that was an
equation already.

Slack variables are allocated in constraint order from the id above
`maxSystemVar`. They are returned in reverse creation order, which is the order
the `FeasibleSystem` field exposes. -/
def runPhaseOne.systemInStandardForm (constraints : List PolyConstraint) (maxSystemVar : Var) :
    List (Option Var × PolyConstraint) × List Var :=
  let equations :=
    (mapAccumL runPhaseOne.systemInStandardForm.toStandardEquation maxSystemVar constraints).2
  let slackVarsInCreationOrder := equations.filterMap (fun equation => equation.1)
  (equations, slackVarsInCreationOrder.reverse)

/-- A row keyed by a fresh artificial variable. The artificial gets coefficient
1 when `r ≥ 0` and -1 when `r < 0`, so it can be basic and non-negative. -/
def runPhaseOne.systemWithArtificialVars.artificialRow (nextFreshId : Var) (v : VarLitMapSum)
    (r : SimplexNum) : Var × (Var × Option Var × TableauRow) :=
  let artificialVar := nextFreshId + 1
  let coeff : SimplexNum := if r ≥ 0 then 1 else -1
  ( artificialVar
  , (artificialVar, some artificialVar, { lhs := v.insert artificialVar coeff, rhs := r }) )

/-- One row of the tableau: the variable it is keyed by, the artificial variable
it needed (if any), and the row itself.

An artificial variable is needed when the row has no basic variable, or when
its basic variable cannot be non-negative there: when `r ≠ 0` and the basic
coefficient has the opposite sign to `r`. -/
def runPhaseOne.systemWithArtificialVars.toTableauRow (nextFreshId : Var) :
    Option Var × PolyConstraint → Except SolverError (Var × (Var × Option Var × TableauRow))
  | (mBasicVar, .eq v r) =>
    match mBasicVar with
    | none => pure (runPhaseOne.systemWithArtificialVars.artificialRow nextFreshId v r)
    | some basicVar =>
      match v[basicVar]? with
      | none =>
        throw
          (.impossible "systemWithArtificialVars: basic variable does not appear in its own row")
      | some basicVarCoeff =>
        if r ≠ 0 ∧ signum basicVarCoeff ≠ signum r then
          pure (runPhaseOne.systemWithArtificialVars.artificialRow nextFreshId v r)
        else
          pure (nextFreshId, (basicVar, none, { lhs := v, rhs := r }))
  | (_, .leq _ _) => throw (.impossible "systemWithArtificialVars: expected only equations, got")
  | (_, .geq _ _) => throw (.impossible "systemWithArtificialVars: expected only equations, got")

/-- Adds artificial variables to a system of equations in standard form, giving
a tableau that is feasible at the origin. Artificials are allocated in
constraint order from the id above `maxSystemVar`, one per row that needs one,
and are returned in creation order so that they can be eliminated once phase
one is complete. -/
def runPhaseOne.systemWithArtificialVars (equations : List (Option Var × PolyConstraint))
    (maxSystemVar : Var) : Except SolverError (Tableau × List Var) := do
  let (_, builtRows) ←
    mapAccumLM runPhaseOne.systemWithArtificialVars.toTableauRow maxSystemVar equations
  pure
    ( Std.TreeMap.ofList (builtRows.map (fun (rowVar, _, row) => (rowVar, row)))
    , builtRows.filterMap (fun (_, mArtificialVar, _) => mArtificialVar) )

/-- The phase-one objective row, to be inserted into the given `Dict` under the
objective variable: the sum of the negated rows of the artificial variables,
without the artificial variables themselves. -/
def runPhaseOne.createArtificialObjectiveRow (rows : Dict) (artificialVarsToRemove : List Var) :
    DictValue :=
  let artificialVarsToRemoveSet := Std.TreeSet.ofList artificialVarsToRemove
  let rowsToAdd := restrictKeys rows artificialVarsToRemoveSet
  let negatedRowsWithoutArtificialVars : List DictValue :=
    rowsToAdd.toList.map (fun (_, row) =>
      { varMapSum :=
          (withoutKeys row.varMapSum artificialVarsToRemoveSet).map (fun _ coeff => -coeff)
        constant := -row.constant })
  { varMapSum := foldVarLitMap (negatedRowsWithoutArtificialVars.map (fun row => row.varMapSum))
    constant := (negatedRowsWithoutArtificialVars.map (fun row => row.constant)).sum }

/-- Performs phase one for a system whose constant constraints have been
decided by `findFeasibleSolutionReserving`. Slack and artificial ids are
allocated above every reserved id and every constraint variable. -/
def runPhaseOne (fuel : Nat) (reservedVars : Std.TreeSet Var)
    (unsimplifiedSystem : List PolyConstraint) : Except SolverError (Option FeasibleSystem) := do
  let system := simplifySystem unsimplifiedSystem
  -- Constant tautologies are dropped: they constrain nothing, and keeping
  -- them would leave slack variables for rows without any variable.
  let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)
  -- The ids are collected from the system as given, not from
  -- `variableConstraints`: a variable that only occurs in a dropped constant
  -- constraint is still a variable of the caller's.
  let maxVar := (reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0
  let (systemWithSlackVars, slackVars) :=
    runPhaseOne.systemInStandardForm variableConstraints maxVar
  let maxVarWithSlackVars := slackVars.max?.getD maxVar
  let (systemWithBasicVars, artificialVars) ←
    runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVarWithSlackVars
  let artificialVarSet := Std.TreeSet.ofList artificialVars
  let finalMaxVar := artificialVars.max?.getD maxVarWithSlackVars
  let systemWithBasicVarsAsDictionary := tableauInDictionaryForm systemWithBasicVars
  let artificialObjectiveRow :=
    runPhaseOne.createArtificialObjectiveRow systemWithBasicVarsAsDictionary artificialVars
  let objectiveVar := finalMaxVar + 1
  if artificialVars.isEmpty then
    -- No artificial vars, we have a feasible system
    pure
      (some
        { dict := systemWithBasicVarsAsDictionary
          slackVars := slackVars
          artificialVars := artificialVars
          objectiveVar := objectiveVar })
  else
    -- The phase-one objective is an ordinary row of the dictionary, which
    -- `simplexPivot` expects to be present already.
    let phase1System := systemWithBasicVarsAsDictionary.insert objectiveVar artificialObjectiveRow
    let mPhase1Dict ← simplexPivot fuel objectiveVar phase1System
    match mPhase1Dict with
    | some phase1Dict =>
      let eliminateArtificialVarsFromPhase1Tableau :=
        phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet })
      match eliminateArtificialVarsFromPhase1Tableau[objectiveVar]? with
      | none => throw (.impossible "findFeasibleSolution: objective row missing after phase one")
      | some row =>
        if row.constant = 0 then
          -- Bound here and not above: in the other branch some artificial
          -- basic is nonzero, and `removeArtificialBasics` would throw where
          -- the answer is "infeasible".
          let dict ← runPhaseOne.removeArtificialBasics artificialVars artificialVarSet phase1Dict
          pure
            (some
              { dict := dict
                slackVars := slackVars
                artificialVars := artificialVars
                objectiveVar := objectiveVar })
        else if row.constant < 0 then
          pure none
        else
          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")
    | none =>
      -- The phase-one objective is minus a sum of non-negative artificial
      -- variables, so it is at most zero and cannot be unbounded.
      throw
        (.impossible
          "findFeasibleSolution: Objective is unbounded in phase one. This should be impossible. System that could not be pivoted (in Dict form)")

/-- Finds a feasible solution for the given system of `PolyConstraint`s by
performing the first phase of the two-phase simplex method. All variables in
the constraints must be non-negative.

Slack and artificial variables are allocated above every variable in the
reserved set as well as every variable in the constraints, so a variable that
only appears in an objective function never shares an id with them.

`none` means the system is infeasible. -/
def findFeasibleSolutionReserving (fuel : Nat) (reservedVars : Std.TreeSet Var)
    (unsimplifiedSystem : List PolyConstraint) : Except SolverError (Option FeasibleSystem) :=
  match contradictingConstantConstraints unsimplifiedSystem with
  | _ :: _ => pure none
  | [] => runPhaseOne fuel reservedVars unsimplifiedSystem

/-- Finds a feasible solution for the given system of `PolyConstraint`s. No
variable ids are reserved beyond those appearing in the constraints. To
optimise an objective that may mention a variable outside the constraints, use
`findFeasibleSolutionReserving` instead. -/
def findFeasibleSolution (fuel : Nat) :
    List PolyConstraint → Except SolverError (Option FeasibleSystem) :=
  findFeasibleSolutionReserving fuel ∅

/-! ## Phase two -/

/-- Reads the basic-variable values off the final dictionary, without the slack
and artificial variables and without the objective row: the map holds variable
values only, and `computeObjective` gives the objective value. -/
def optimizeFeasibleSystem.displayResults (slackVars artificialVars : List Var)
    (objectiveVar : Var) (resultDict : Dict) : OptimisationOutcome :=
  let excludedVars := Std.TreeSet.ofList (objectiveVar :: slackVars ++ artificialVars)
  let originalRows := withoutKeys resultDict excludedVars
  .optimal (originalRows.map (fun _ row => row.constant))

/-- The objective, sign-normalised for the direction of optimisation. -/
def optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective (objFunction : ObjectiveFunction) :
    VarLitMapSum :=
  if isMax objFunction then objFunction.objective
  else objFunction.objective.map (fun _ coeff => -coeff)

/-- Replaces one objective term `coeff * var` by its contribution to the
objective row. A basic variable is replaced by the row that defines it; a
variable that is not basic contributes itself. -/
def optimizeFeasibleSystem.phase2ObjectiveRow.substitute (phase1Dict : Dict) (var : Var)
    (coeff : SimplexNum) (acc : DictValue) : DictValue :=
  match phase1Dict[var]? with
  | none =>
    { varMapSum := insertWith (fun new old => new + old) var coeff acc.varMapSum
      constant := acc.constant }
  | some row =>
    { varMapSum := combineVarLitMapSums acc.varMapSum (row.varMapSum.map (fun _ c => c * coeff))
      constant := acc.constant + coeff * row.constant }

/-- The phase-two objective, as a row of the phase-one `Dict`: every variable
that is basic in the phase-one dictionary is back-substituted out of the
sign-normalised objective. -/
def optimizeFeasibleSystem.phase2ObjectiveRow (objFunction : ObjectiveFunction)
    (phase1Dict : Dict) : DictValue :=
  (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective objFunction).foldr
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute phase1Dict)
    { varMapSum := ∅, constant := 0 }

/-- The terms of the objective, with a nonzero coefficient, on ids that phase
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

/-- Optimises a feasible system by performing the second phase of the two-phase
simplex method. Gives `optimal` with the variable values, or `unbounded`. The
variable values do not include the objective value: use `computeObjective` for
that.

Gives an `impossible` error if the objective has a nonzero coefficient on a
slack, artificial or objective variable id of the feasible system. That happens
when a variable of the objective is in no constraint and phase one did not
reserve its id: build the feasible system with `findFeasibleSolutionReserving`,
passing the objective's variables. A key with coefficient 0 does not count. -/
def optimizeFeasibleSystem (fuel : Nat) (objFunction : ObjectiveFunction)
    (feasibleSystem : FeasibleSystem) : Except SolverError OptimisationOutcome :=
  if
    !(optimizeFeasibleSystem.clashingTerms objFunction feasibleSystem.slackVars
        feasibleSystem.artificialVars feasibleSystem.objectiveVar).isEmpty
  then
    throw
      (.impossible
        "optimizeFeasibleSystem: The objective mentions a variable id that the feasible system uses for a slack, artificial or objective variable. Build the feasible system with findFeasibleSolutionReserving, reserving the objective's variables.")
  else do
    let mResult ←
      simplexPivot fuel feasibleSystem.objectiveVar
        (feasibleSystem.dict.insert feasibleSystem.objectiveVar
          (optimizeFeasibleSystem.phase2ObjectiveRow objFunction feasibleSystem.dict))
    match mResult with
    | none => pure .unbounded
    | some resultDict =>
      pure
        (optimizeFeasibleSystem.displayResults feasibleSystem.slackVars
          feasibleSystem.artificialVars feasibleSystem.objectiveVar resultDict)

/-! ## Variable transforms -/

/-- Computes the value of an objective function given variable values. -/
def computeObjective (objFunction : ObjectiveFunction) (varVals : Std.TreeMap Var SimplexNum) :
    SimplexNum :=
  (objFunction.objective.toList.map (fun (var, coeff) => coeff * varVals.getD var 0)).sum

/-- The transforms for a variable whose bounds do not coincide.

An upper bound is a `leq` row on the variable, added before the lower bound is
handled so that a `shift` rewrites that row onto the fresh variable. -/
def getTransform.boundTransforms (nextFreshVar var : Var) (mLower mUpper : Option SimplexNum) :
    List VarTransform × Var :=
  let upperTransforms : List VarTransform :=
    match mUpper with
    | none => []
    | some u => [.addUpperBound var u]
  match mLower with
  -- Unbounded below: split into posVar - negVar.
  | none => (.split var nextFreshVar (nextFreshVar + 1) :: upperTransforms, 2)
  | some l =>
    -- Non-negative: the bound is already implicit, no transform needed.
    if l = 0 then (upperTransforms, 0)
    -- Any nonzero lower bound is handled by a shift.
    else (.shift var nextFreshVar l :: upperTransforms, 1)

/-- Determines what transforms are needed for a variable given its domain.
Returns the transforms and the number of fresh variables consumed.

Coincident bounds make the variable a constant, which is substituted out
before phase one and consumes no fresh variable. -/
def getTransform (nextFreshVar var : Var) (domain : VarDomain) : List VarTransform × Var :=
  match domain.lowerBound, domain.upperBound with
  | some l, some u =>
    if l = u then ([.fix var l], 0)
    else getTransform.boundTransforms nextFreshVar var (some l) (some u)
  | mLower, mUpper => getTransform.boundTransforms nextFreshVar var mLower mUpper

/-- Generates a transform for a variable based on its domain. Takes the domain
map, the variable, and the current `(transforms, nextFreshVar)`. -/
def generateTransform (domainMap : Std.TreeMap Var VarDomain) (var : Var) :
    List VarTransform × Var → List VarTransform × Var
  | (transforms, nextFreshVar) =>
    let domain := domainMap.getD var unbounded
    let (newTransforms, varOffset) := getTransform nextFreshVar var domain
    (newTransforms ++ transforms, nextFreshVar + varOffset)

/-- Substitutes a shifted variable and returns the constant offset introduced.
The replacement variable must be fresh. -/
def shiftVarInMap (oldVar newVar : Var) (shift : SimplexNum) (coeffs : VarLitMapSum) :
    VarLitMapSum × SimplexNum :=
  match coeffs[oldVar]? with
  | none => (coeffs, 0)
  | some coeff => ((coeffs.erase oldVar).insert newVar coeff, coeff * shift)

/-- Substitutes `oldVar = posVar - negVar` in a coefficient map. The
replacement variables must be distinct and fresh. -/
def splitVarInMap (oldVar posVar negVar : Var) (coeffs : VarLitMapSum) : VarLitMapSum :=
  match coeffs[oldVar]? with
  | none => coeffs
  | some coeff => (((coeffs.erase oldVar).insert negVar (-coeff)).insert posVar coeff)

/-- Replaces the expression of an objective, keeping its direction. The Haskell
writes this as a record update, which Lean does not have for a type with two
constructors. -/
def withObjective (newObjective : VarLitMapSum) : ObjectiveFunction → ObjectiveFunction
  | .max _ => .max newObjective
  | .min _ => .min newObjective

/-- Replaces the left-hand side of a constraint, keeping its relation and
right-hand side. -/
def withLhs (newLhs : VarLitMapSum) : PolyConstraint → PolyConstraint
  | .leq _ r => .leq newLhs r
  | .geq _ r => .geq newLhs r
  | .eq _ r => .eq newLhs r

/-- Replaces the right-hand side of a constraint, keeping its relation and
left-hand side. -/
def withRhs (newRhs : SimplexNum) : PolyConstraint → PolyConstraint
  | .leq v _ => .leq v newRhs
  | .geq v _ => .geq v newRhs
  | .eq v _ => .eq v newRhs

/-- Applies a shift to an objective function: `originalVar = shiftedVar +
shiftBy`, so the coefficient of `originalVar` becomes the coefficient of
`shiftedVar`. The constant term changes, but an objective has no constant that
affects optimisation. -/
def applyShiftToObjective (origVar shiftedVar : Var) (_shiftBy : SimplexNum)
    (objFunction : ObjectiveFunction) : ObjectiveFunction :=
  withObjective (shiftVarInMap origVar shiftedVar 0 objFunction.objective).1 objFunction

/-- Applies a shift to a constraint: `originalVar = shiftedVar + shiftBy`, so a
term `c * originalVar` becomes `c * shiftedVar` and `c * shiftBy` moves to the
right-hand side. -/
def applyShiftToConstraint (origVar shiftedVar : Var) (shiftBy : SimplexNum)
    (constraint : PolyConstraint) : PolyConstraint :=
  let (newMap, rhsAdjust) := shiftVarInMap origVar shiftedVar shiftBy constraint.lhs
  withRhs (constraint.rhs - rhsAdjust) (withLhs newMap constraint)

/-- Applies a split to an objective function: `originalVar = posVar - negVar`,
so a coefficient `c` of `originalVar` becomes `c` for `posVar` and `-c` for
`negVar`. -/
def applySplitToObjective (origVar posVar negVar : Var) (objFunction : ObjectiveFunction) :
    ObjectiveFunction :=
  withObjective (splitVarInMap origVar posVar negVar objFunction.objective) objFunction

/-- Applies a split to a constraint: `originalVar = posVar - negVar`, so a
coefficient `c` of `originalVar` becomes `c` for `posVar` and `-c` for `negVar`. -/
def applySplitToConstraint (origVar posVar negVar : Var) (constraint : PolyConstraint) :
    PolyConstraint :=
  withLhs (splitVarInMap origVar posVar negVar constraint.lhs) constraint

/-- Applies a fixed-variable substitution to a constraint: `originalVar =
value`, so the term `coeff * originalVar` is the constant `coeff * value`,
which moves to the right-hand side. -/
def applyFixToConstraint (fixedVar : Var) (value : SimplexNum) (constraint : PolyConstraint) :
    PolyConstraint :=
  match constraint.lhs[fixedVar]? with
  | none => constraint
  | some coeff =>
    withLhs (constraint.lhs.erase fixedVar) (withRhs (constraint.rhs - coeff * value) constraint)

/-- Applies a single transform to an objective function. -/
def applyTransformToObjective (transform : VarTransform) (objFunction : ObjectiveFunction) :
    ObjectiveFunction :=
  match transform with
  -- Only adds a constraint, the objective is untouched.
  | .addUpperBound _ _ => objFunction
  | .shift origVar shiftedVar shiftBy =>
    applyShiftToObjective origVar shiftedVar shiftBy objFunction
  | .split origVar posVar negVar => applySplitToObjective origVar posVar negVar objFunction
  -- The variable is a constant, so its objective term is a constant too.
  | .fix fixedVar _ => withObjective (objFunction.objective.erase fixedVar) objFunction

/-- Applies a single transform to the constraint list. -/
def applyTransformToConstraints (transform : VarTransform) (constraints : List PolyConstraint) :
    List PolyConstraint :=
  match transform with
  | .addUpperBound v bound => .leq ((∅ : VarLitMapSum).insert v 1) bound :: constraints
  | .shift origVar shiftedVar shiftBy =>
    constraints.map (applyShiftToConstraint origVar shiftedVar shiftBy)
  | .split origVar posVar negVar => constraints.map (applySplitToConstraint origVar posVar negVar)
  | .fix fixedVar value => constraints.map (applyFixToConstraint fixedVar value)

/-- Applies all transforms to the objective function and constraints. Kept for
tests; the solver applies the two halves separately. -/
def applyTransforms (transforms : List VarTransform) (objFunction : ObjectiveFunction)
    (constraints : List PolyConstraint) : ObjectiveFunction × List PolyConstraint :=
  ( transforms.foldr applyTransformToObjective objFunction
  , transforms.foldr applyTransformToConstraints constraints )

/-- Applies a single transform to an objective function and a constraint list.
Kept for tests; the solver applies the two halves separately. -/
def applyTransform (transform : VarTransform) :
    ObjectiveFunction × List PolyConstraint → ObjectiveFunction × List PolyConstraint
  | (objFunction, constraints) =>
    ( applyTransformToObjective transform objFunction
    , applyTransformToConstraints transform constraints )

/-- Unapplies a single transform to convert a variable value map back to the
original variables. -/
def unapplyTransformToVarMap (transform : VarTransform) (valMap : VarLitMap) : VarLitMap :=
  match transform with
  -- No variable substitution was done, nothing to unapply.
  | .addUpperBound _ _ => valMap
  | .shift origVar shiftedVar shiftBy =>
    let shiftedVal := valMap.getD shiftedVar 0
    let origVal := shiftedVal + shiftBy
    (valMap.erase shiftedVar).insert origVar origVal
  | .split origVar posVar negVar =>
    let posVal := valMap.getD posVar 0
    let negVal := valMap.getD negVar 0
    let origVal := posVal - negVal
    ((valMap.erase negVar).erase posVar).insert origVar origVal
  -- The variable was substituted by a constant, so its value is known.
  | .fix fixedVar value => valMap.insert fixedVar value

/-- Unapplies transforms to convert a variable value map back to the original
variables, in the reverse of the order they were applied in. -/
def unapplyTransformsToVarMap (transforms : List VarTransform) (valMap : VarLitMap) : VarLitMap :=
  transforms.foldl (fun acc transform => unapplyTransformToVarMap transform acc) valMap

/-- Preprocesses the system by applying variable transformations based on
domain information. The variables of the system are passed in already
collected, because the caller needs the same set for postprocessing.

Returns the transformed objectives, the transformed constraints and the
transforms applied. A variable that is not in the domain map is unbounded. -/
def preprocess (allVars : Std.TreeSet Var) (objFunctions : List ObjectiveFunction)
    (domainMap : VarDomainMap) (constraints : List PolyConstraint) :
    List ObjectiveFunction × List PolyConstraint × List VarTransform :=
  -- The maximum variable, above which fresh variables are generated.
  let maxVar := allVars.max?.getD 0
  let (transforms, _) :=
    allVars.toList.foldr (generateTransform domainMap.unVarDomainMap) ([], maxVar + 1)
  -- Each transform is applied to every objective and to the constraints
  -- once, in the same order.
  let transformedObjs :=
    objFunctions.map (fun obj => transforms.foldr applyTransformToObjective obj)
  let transformedConstraints := transforms.foldr applyTransformToConstraints constraints
  (transformedObjs, transformedConstraints, transforms)

/-- Postprocesses the optimisation outcome by unapplying the variable
transformations and keeping only the original decision variables. -/
def postprocess (originalVars : Std.TreeSet Var) (transforms : List VarTransform) :
    OptimisationOutcome → OptimisationOutcome
  | .unbounded => .unbounded
  | .optimal varVals =>
    let unappliedVarVals := unapplyTransformsToVarMap transforms varVals
    let filteredVarVals := restrictKeys unappliedVarVals originalVars
    .optimal filteredVarVals

/-! ## Both phases -/

def optimizeAllObjectives.optimizeOne (fuel : Nat) (originalVars : Std.TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem) :
    ObjectiveFunction × ObjectiveFunction → Except SolverError ObjectiveResult
  | (origObj, transformedObj) => do
    let outcome ← optimizeFeasibleSystem fuel transformedObj feasibleSystem
    let postprocessedOutcome := postprocess originalVars transforms outcome
    pure { objectiveFunction := origObj, outcome := postprocessedOutcome }

/-- Optimises all objective functions over the given feasible system, giving
one `ObjectiveResult` per `(original, transformed)` objective pair. The
original variables are used to keep only the original decision variables in
each result. -/
def optimizeAllObjectives (fuel : Nat) (originalVars : Std.TreeSet Var)
    (transforms : List VarTransform) (feasibleSystem : FeasibleSystem)
    (objPairs : List (ObjectiveFunction × ObjectiveFunction)) :
    Except SolverError (List ObjectiveResult) :=
  objPairs.mapM (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem)

/-- The variables of the objective that the problem never had. -/
def optimizeFurther.notOriginalVars (result : SimplexResult) (objFunction : ObjectiveFunction) :
    Std.TreeSet Var :=
  keysSet (withoutKeys objFunction.objective result.originalVars)

/-- Optimises a further objective over the feasible system of a `SimplexResult`
that `twoPhaseSimplex` returned, without solving the problem again. The
feasible system is in the transformed variables, so the objective is
transformed first and the outcome is mapped back to the variables of the
problem as given.

The answer, inside the `Except SolverError` of the pivoting:

* `.error (.notOriginalVars vars)` if the objective mentions a variable that
  is not in the `originalVars` of the result. `vars` holds every such
  variable. A key with coefficient 0 is a mention. Nothing is optimised,
  whether or not the problem is feasible: such a variable has no transform,
  and its id may be one the solver gave to a variable of its own.
* `.ok none` if the problem is infeasible.
* `.ok (some outcome)` otherwise.

On a result that `twoPhaseSimplex` did not return it can give
`.error (.impossible _)`, as `optimizeFeasibleSystem` does. On a result of
`twoPhaseSimplex` it does not (`optimizeFurther_error`).

The Haskell returns `Either FurtherObjectiveError (Maybe OptimisationOutcome)`,
which is the inner `Except` here. -/
def optimizeFurther (fuel : Nat) (result : SimplexResult) (objFunction : ObjectiveFunction) :
    Except SolverError (Except FurtherObjectiveError (Option OptimisationOutcome)) :=
  let notOriginalVars := optimizeFurther.notOriginalVars result objFunction
  if !notOriginalVars.isEmpty then
    pure (.error (.notOriginalVars notOriginalVars))
  else
    match result.feasibleSystem with
    | none => pure (.ok none)
    | some feasibleSystem => do
      -- The order in which `preprocess` applies the transforms.
      let transformedObj := result.transforms.foldr applyTransformToObjective objFunction
      let outcome ← optimizeFeasibleSystem fuel transformedObj feasibleSystem
      pure (.ok (some (postprocess result.originalVars result.transforms outcome)))

/-- Performs the two-phase simplex method with variable domain information.
Variables not in the `VarDomainMap` are unbounded. The necessary
transformations are applied before solving and unapplied after.

The result holds the feasible system (`none` if infeasible), the result for
each objective function (empty if infeasible), and the transforms that were
applied with the variables of the system as given. With these two,
`optimizeFurther` optimises a further objective over the feasible system,
without solving again. -/
def twoPhaseSimplex (fuel : Nat) (domainMap : VarDomainMap) (objFunctions : List ObjectiveFunction)
    (constraints : List PolyConstraint) : Except SolverError SimplexResult := do
  -- The original variables are needed both to generate the transforms and to
  -- filter the results afterwards. They are returned in the result with the
  -- transforms, for a caller who optimises a further objective.
  let originalVars := collectAllVars objFunctions constraints
  let (transformedObjs, transformedConstraints, transforms) :=
    preprocess originalVars objFunctions domainMap constraints
  -- Reserve every variable that appears in an objective, including variables
  -- that appear in no constraint and variables introduced by the transforms,
  -- so the slack and artificial ids allocated in phase one cannot collide
  -- with them. A fixed variable is substituted out of both the objectives and
  -- the constraints, but its id still belongs to an original decision
  -- variable, so it is reserved too.
  let objectiveVars := unions (transformedObjs.map (fun obj => keysSet obj.objective))
  let fixedVars :=
    Std.TreeSet.ofList
      (transforms.filterMap (fun
        | .fix fixedVar _ => some fixedVar
        | _ => none))
  let mFeasibleSystem ←
    findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints
  match mFeasibleSystem with
  | none =>
    pure
      { feasibleSystem := none
        objectiveResults := []
        transforms := transforms
        originalVars := originalVars }
  | some feasibleSystem =>
    let objResults ←
      optimizeAllObjectives fuel originalVars transforms feasibleSystem
        (objFunctions.zip transformedObjs)
    pure
      { feasibleSystem := some feasibleSystem
        objectiveResults := objResults
        transforms := transforms
        originalVars := originalVars }

/-- `twoPhaseSimplex` as a `Solver`: an error, whether out of fuel or an
"impossible" state, is "no answer". -/
def solve (fuel : Nat) : Solver := fun domainMap objs constraints =>
  (twoPhaseSimplex fuel domainMap objs constraints).toOption

end Linear.Simplex

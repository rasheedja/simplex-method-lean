#!/usr/bin/env python3
"""Reviewer's mutation check of Test/TwoPhase.lean: does a wrong port fail a guard?

Each mutant is one file: the imports of the port and of the test file, then the
body of Linear/Simplex/Solver/TwoPhase.lean with exactly one change, then the
unchanged body of Test/TwoPhase.lean. Nothing tracked is edited.

    python3 -B mutants.py gen                                   write mutants/*.lean
    nix develop -c lake env python3 -B mutants.py run           compile them (from the worktree root)
    python3 -B mutants.py report                                print the table (mutants.out)

A mutant is KILLED when at least one `#guard` fails, SURVIVED when the file
compiles clean, and INVALID when the error is in the port part (the mutation
did not type-check).
"""

import concurrent.futures
import pathlib
import re
import subprocess
import sys

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parents[4]
PORT = ROOT / "Linear/Simplex/Solver/TwoPhase.lean"
import os

# MUT_TEST / MUT_OUT: run the same mutants against another guard file (Gaps.lean).
TEST = pathlib.Path(os.environ["MUT_TEST"]).resolve() if "MUT_TEST" in os.environ else ROOT / "Test/TwoPhase.lean"
OUT = pathlib.Path(os.environ["MUT_OUT"]).resolve() if "MUT_OUT" in os.environ else HERE / "mutants"

IMPORTS = "import Linear.Simplex.Spec\nimport Linear.Simplex.Util\nimport Test.Support\n"

# (id, where, what the mutant does, [(old, new), ...])
M = []


def m(ident, where, what, *edits):
    M.append((ident, where, what, list(edits)))


# --- pivot -----------------------------------------------------------------
m("pivot-01", "pivot.pivotEnteringRow", "leaving variable not inserted into the pivot row",
  ("""      ((pivot.filterOutEnteringVarTerm enteringVariable dictEntertingRow.varMapSum).insert
          leavingVariable (-1)).map""",
   """      (pivot.filterOutEnteringVarTerm enteringVariable dictEntertingRow.varMapSum).map"""))
m("pivot-02", "pivot.pivotEnteringRow", "leaving variable inserted with 1, not -1",
  ("leavingVariable (-1)).map", "leavingVariable 1).map"))
m("pivot-03", "pivot.pivotEnteringRow", "entering variable's term not removed from the pivot row",
  ("      ((pivot.filterOutEnteringVarTerm enteringVariable dictEntertingRow.varMapSum).insert",
   "      (dictEntertingRow.varMapSum.insert"))
m("pivot-04", "divideByNegatedEnteringVariableCoeff", "divides by the coefficient, not its negation",
  ("value / (-enteringVariableCoeff)", "value / enteringVariableCoeff"))
m("pivot-05", "pivot.substitute", "constant: `+ row.constant` dropped",
  ("constant := subsCoeff * pivotEnteringRow.constant + row.constant }",
   "constant := subsCoeff * pivotEnteringRow.constant }"))
m("pivot-06", "pivot.substitute", "entering variable's term not removed from the substituted row",
  ("          (pivot.filterOutEnteringVarTerm enteringVariable row.varMapSum)\n",
   "          row.varMapSum\n"))
m("pivot-07", "pivot.substitute", "operands of combineVarLitMapSums swapped (expected equivalent: + commutes)",
  ("""        combineVarLitMapSums
          (pivotEnteringRow.varMapSum.map (fun _ coeff => subsCoeff * coeff))
          (pivot.filterOutEnteringVarTerm enteringVariable row.varMapSum)""",
   """        combineVarLitMapSums
          (pivot.filterOutEnteringVarTerm enteringVariable row.varMapSum)
          (pivotEnteringRow.varMapSum.map (fun _ coeff => subsCoeff * coeff))"""))
m("pivot-08", "pivot.substitute", "pivot row not scaled by the substituted coefficient",
  ("(pivotEnteringRow.varMapSum.map (fun _ coeff => subsCoeff * coeff))",
   "(pivotEnteringRow.varMapSum.map (fun _ coeff => coeff))"))
m("pivot-09", "pivot.updatedRows", "leaving row not erased",
  ("  ((dict.erase leavingVariable).map\n", "  (dict.map\n"))
m("pivot-10", "pivot.updatedRows", "pivot row stored under the leaving variable",
  ("      (fun _ row => pivot.substitute enteringVariable pivotEnteringRow row)).insert\n    enteringVariable pivotEnteringRow",
   "      (fun _ row => pivot.substitute enteringVariable pivotEnteringRow row)).insert\n    leavingVariable pivotEnteringRow"))

# --- simplexPivot ------------------------------------------------------------
m("simplex-01", "simplexPivot", "entering candidates `coeff ≥ 0` instead of `> 0`",
  ("objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)", "objectiveRow.varMapSum.filter (fun _ coeff => coeff ≥ 0)"))
m("simplex-02", "simplexPivot", "largest improving variable enters (maxKey?)",
  ("(objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey?",
   "(objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).maxKey?"))
m("simplex-03", "simplexPivot", "fuel 0 returns the dictionary as optimal instead of outOfFuel",
  ("  | 0, _, _ => throw .outOfFuel", "  | 0, _, dictionary => pure (some dictionary)"))
m("simplex-04", "simplexPivot", "fuel 0 is enough for an already-optimal dictionary (n pivots need fuel n)",
  ("  | 0, _, _ => throw .outOfFuel",
   """  | 0, objectiveVar, dictionary =>
    match dictionary[objectiveVar]? with
    | none => throw (.impossible "simplexPivot: objective row missing from the dictionary")
    | some objectiveRow =>
      match (objectiveRow.varMapSum.filter (fun _ coeff => coeff > 0)).minKey? with
      | none => pure (some dictionary)
      | some _ => throw .outOfFuel"""))
m("ratio-01", "ratioTest.ratios", "`coeff ≤ 0` instead of `< 0`",
  ("if coeff < 0 ∧ row.constant ≥ 0 then", "if coeff ≤ 0 ∧ row.constant ≥ 0 then"))
m("ratio-02", "ratioTest.ratios", "`row.constant ≥ 0` dropped",
  ("if coeff < 0 ∧ row.constant ≥ 0 then", "if coeff < 0 then"))
m("ratio-03", "ratioTest.ratios", "objective row not excluded",
  ("    if basicVar ≠ objectiveVar then\n", "    if True then\n"))
m("ratio-04", "ratioTest", "ties broken towards the largest variable",
  ("minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))",
   "minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 > b.2))"))
m("ratio-05", "ratioTest", "tie-break clause dropped from `lt` (expected equivalent: rows come in ascending order and the first minimum wins)",
  ("minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))", "minimumBy (fun a b => a.1 < b.1)"))
m("ratio-06", "ratioTest.ratios", "ratio `constant / coeff` (not negated)",
  ("some (row.constant / (-coeff), basicVar)", "some (row.constant / coeff, basicVar)"))
m("ratio-07", "ratioTest", "largest ratio leaves",
  ("minimumBy (fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 < b.2))",
   "minimumBy (fun a b => a.1 > b.1 || (a.1 == b.1 && a.2 < b.2))"))

# --- phase one ---------------------------------------------------------------
m("std-01", "systemInStandardForm", "slack variables returned in creation order (not reversed)",
  ("(equations, slackVarsInCreationOrder.reverse)", "(equations, slackVarsInCreationOrder)"))
m("std-02", "toStandardEquation", "leq gets slack coefficient -1",
  ("| .leq v r => runPhaseOne.systemInStandardForm.withSlackVar nextFreshId 1 v r",
   "| .leq v r => runPhaseOne.systemInStandardForm.withSlackVar nextFreshId (-1) v r"))
m("std-03", "toStandardEquation", "geq gets slack coefficient 1",
  ("| .geq v r => runPhaseOne.systemInStandardForm.withSlackVar nextFreshId (-1) v r",
   "| .geq v r => runPhaseOne.systemInStandardForm.withSlackVar nextFreshId 1 v r"))
m("std-04", "toStandardEquation", "an equation consumes a fresh id",
  ("| .eq v r => (nextFreshId, (none, .eq v r))", "| .eq v r => (nextFreshId + 1, (none, .eq v r))"))
m("art-01", "artificialRow", "artificial coefficient 1 only when `r > 0`",
  ("let coeff : SimplexNum := if r ≥ 0 then 1 else -1", "let coeff : SimplexNum := if r > 0 then 1 else -1"))
m("art-02", "toTableauRow", "`r ≠ 0 ∧` dropped",
  ("if r ≠ 0 ∧ signum basicVarCoeff ≠ signum r then", "if signum basicVarCoeff ≠ signum r then"))
m("art-03", "toTableauRow", "signum comparison flipped",
  ("if r ≠ 0 ∧ signum basicVarCoeff ≠ signum r then", "if r ≠ 0 ∧ signum basicVarCoeff = signum r then"))
m("art-04", "systemWithArtificialVars", "artificial variables returned in reverse creation order",
  ("    , builtRows.filterMap (fun (_, mArtificialVar, _) => mArtificialVar) )",
   "    , (builtRows.filterMap (fun (_, mArtificialVar, _) => mArtificialVar)).reverse )"))
m("art-05", "toTableauRow", "a row with a usable slack still gets an artificial variable",
  ("          pure (nextFreshId, (basicVar, none, { lhs := v, rhs := r }))",
   "          pure (runPhaseOne.systemWithArtificialVars.artificialRow nextFreshId v r)"))
m("obj1-01", "createArtificialObjectiveRow", "coefficients not negated",
  ("          (withoutKeys row.varMapSum artificialVarsToRemoveSet).map (fun _ coeff => -coeff)\n",
   "          (withoutKeys row.varMapSum artificialVarsToRemoveSet)\n"))
m("obj1-02", "createArtificialObjectiveRow", "constant not negated",
  ("        constant := -row.constant })", "        constant := row.constant })"))
m("obj1-03", "createArtificialObjectiveRow", "artificial variables not removed from the summed rows",
  ("          (withoutKeys row.varMapSum artificialVarsToRemoveSet).map (fun _ coeff => -coeff)\n",
   "          row.varMapSum.map (fun _ coeff => -coeff)\n"))
m("obj1-04", "createArtificialObjectiveRow", "sums every row, not only the artificial ones",
  ("let rowsToAdd := restrictKeys rows artificialVarsToRemoveSet", "let rowsToAdd := rows"))
m("rb-01", "removeBasic", "largest candidate enters (maxKey?)",
  ("((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
   "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).maxKey?"))
m("rb-02", "removeBasic", "zero coefficients not filtered out",
  ("((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
   "(withoutKeys row.varMapSum artificialVarSet).minKey?"))
m("rb-03", "removeBasic", "artificial variables not excluded from the entering candidates",
  ("((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
   "(row.varMapSum.filter (fun _ coeff => coeff != 0)).minKey?"))
m("rb-04", "removeBasic", "row erased instead of pivoted out",
  ("      | some enteringVar => pivot artificialVar enteringVar dict",
   "      | some _ => pure (dict.erase artificialVar)"))
m("rb-05", "removeBasic", "redundant row kept instead of erased",
  ("      | none => pure (dict.erase artificialVar)", "      | none => pure dict"))
m("rb-06", "removeBasic", "only positive coefficients may enter",
  ("((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff != 0)).minKey?",
   "((withoutKeys row.varMapSum artificialVarSet).filter (fun _ coeff => coeff > 0)).minKey?"))
m("rab-01", "removeArtificialBasics", "artificial columns not stripped from the rows",
  ("""    (withoutArtificialBasics.map
      (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet }))""",
   """    (withoutArtificialBasics.map
      (fun _ row => row))"""))
m("rab-02", "removeArtificialBasics", "artificial variables removed in reverse order",
  ("    artificialVars.foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)",
   "    artificialVars.reverse.foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)"))
m("rab-03", "removeArtificialBasics", "no artificial basic removed at all (only the columns stripped)",
  ("""    artificialVars.foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)
      dictionary""",
   """    ([] : List Var).foldlM (runPhaseOne.removeArtificialBasics.removeBasic artificialVarSet)
      dictionary"""))
m("p1-01", "runPhaseOne", "maxVar from variableConstraints, not the system as given",
  ("(reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0",
   "(reservedVars ∪ collectAllVars [] variableConstraints).max?.getD 0"))
m("p1-02", "runPhaseOne", "maxVar from the simplified system (expected equivalent: simplifySystem keeps every lhs)",
  ("(reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0",
   "(reservedVars ∪ collectAllVars [] system).max?.getD 0"))
m("p1-03", "runPhaseOne", "reservedVars ignored",
  ("(reservedVars ∪ collectAllVars [] unsimplifiedSystem).max?.getD 0",
   "(collectAllVars [] unsimplifiedSystem).max?.getD 0"))
m("p1-04", "runPhaseOne", "maxVarWithSlackVars defaults to 0, not maxVar",
  ("let maxVarWithSlackVars := slackVars.max?.getD maxVar", "let maxVarWithSlackVars := slackVars.max?.getD 0"))
m("p1-05", "runPhaseOne", "finalMaxVar defaults to maxVar, not maxVarWithSlackVars",
  ("let finalMaxVar := artificialVars.max?.getD maxVarWithSlackVars", "let finalMaxVar := artificialVars.max?.getD maxVar"))
m("p1-06", "runPhaseOne", "objectiveVar := finalMaxVar + 2",
  ("let objectiveVar := finalMaxVar + 1", "let objectiveVar := finalMaxVar + 2"))
m("p1-07", "runPhaseOne", "artificial ids allocated from maxVar, not above the slack variables",
  ("runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVarWithSlackVars",
   "runPhaseOne.systemWithArtificialVars systemWithSlackVars maxVar"))
m("p1-08", "runPhaseOne", "the eliminate step keeps the artificial columns (expected equivalent: only the row's constant is read)",
  ("""        phase1Dict.map
          (fun _ row => { row with varMapSum := withoutKeys row.varMapSum artificialVarSet })""",
   """        phase1Dict.map
          (fun _ row => row)"""))
m("p1-09", "runPhaseOne", "`row.constant = 0` replaced by `≤ 0`",
  ("        if row.constant = 0 then", "        if row.constant ≤ 0 then"))
m("p1-10", "runPhaseOne", "infeasible branch tests `> 0`, so a negative optimum throws",
  ("        else if row.constant < 0 then", "        else if row.constant > 0 then"))
m("p1-11", "runPhaseOne", "the no-artificial shortcut is never taken",
  ("  if artificialVars.isEmpty then", "  if False then"))
m("p1-12", "runPhaseOne", "constant constraints are not dropped",
  ("let variableConstraints := system.filter (fun constraint => !isConstantConstraint constraint)",
   "let variableConstraints := system"))
m("p1-13", "runPhaseOne", "simplifySystem not applied",
  ("let system := simplifySystem unsimplifiedSystem", "let system := unsimplifiedSystem"))
m("p1-14", "runPhaseOne", "simplexPivot gets fuel - 1",
  ("let mPhase1Dict ← simplexPivot fuel objectiveVar phase1System",
   "let mPhase1Dict ← simplexPivot (fuel - 1) objectiveVar phase1System"))
m("p1-15", "runPhaseOne", "the unbounded-phase-one branch (`none` from simplexPivot) returns a feasible system instead of `none`",
  ("    | none => pure none\n\n/-- Finds a feasible solution for the given system of `PolyConstraint`s by",
   "    | none => pure (some { dict := phase1System, slackVars := slackVars, artificialVars := artificialVars, objectiveVar := objectiveVar })\n\n/-- Finds a feasible solution for the given system of `PolyConstraint`s by"))
m("ffs-01", "findFeasibleSolutionReserving", "contradicting constant constraints not checked",
  ("  | _ :: _ => pure none", "  | _ :: _ => runPhaseOne fuel reservedVars unsimplifiedSystem"))
m("ffs-02", "findFeasibleSolution", "reserves id 100 instead of nothing",
  ("  findFeasibleSolutionReserving fuel ∅", "  findFeasibleSolutionReserving fuel (Std.TreeSet.ofList [100])"))
m("const-01", "isConstantConstraint", "only an empty lhs counts as constant",
  ("constraint.lhs.toList.all (fun entry => entry.2 == 0)", "constraint.lhs.isEmpty"))
m("const-02", "isContradiction", "leq: `0 ≥ r`",
  ("  | .leq _ r => 0 > r", "  | .leq _ r => 0 ≥ r"))
m("const-03", "isContradiction", "geq: `0 ≤ r`",
  ("  | .geq _ r => 0 < r", "  | .geq _ r => 0 ≤ r"))
m("const-04", "isContradiction", "eq: `0 < r`",
  ("  | .eq _ r => 0 != r", "  | .eq _ r => 0 < r"))
m("const-05", "isContradiction", "eq: `0 > r`",
  ("  | .eq _ r => 0 != r", "  | .eq _ r => 0 > r"))
m("const-06", "contradictingConstantConstraints", "simplifySystem not applied",
  ("((simplifySystem constraints).filter isConstantConstraint).filter isContradiction",
   "(constraints.filter isConstantConstraint).filter isContradiction"))
m("collect-01", "collectAllVars", "objectives ignored",
  ("""    (objFunctions.map (fun objFunction => keysSet objFunction.objective)
      ++ constraints.map (fun constraint => keysSet constraint.lhs))""",
   """    (constraints.map (fun constraint => keysSet constraint.lhs))"""))

# --- phase two ---------------------------------------------------------------
m("disp-01", "displayResults", "slack and artificial rows not excluded",
  ("let originalRows := withoutKeys resultDict excludedVars", "let originalRows := resultDict"))
m("disp-02", "displayResults", "only slack rows excluded (artificial rows kept)",
  ("let excludedVars := Std.TreeSet.ofList (slackVars ++ artificialVars)", "let excludedVars := Std.TreeSet.ofList slackVars"))
m("disp-03", "displayResults", "only artificial rows excluded (slack rows kept)",
  ("let excludedVars := Std.TreeSet.ofList (slackVars ++ artificialVars)", "let excludedVars := Std.TreeSet.ofList artificialVars"))
m("disp-04", "restoreSign", "sign never restored",
  ("  if isMax objFunction then value else -value", "  value"))
m("disp-05", "valueOf", "sign restored on every row",
  ("""  if var = objectiveVar then
    optimizeFeasibleSystem.displayResults.restoreSign objFunction row.constant
  else row.constant""",
   """  if var = objectiveVar ∨ True then
    optimizeFeasibleSystem.displayResults.restoreSign objFunction row.constant
  else row.constant"""))
m("p2-01", "signedObjective", "a minimisation is not negated",
  ("  else objFunction.objective.map (fun _ coeff => -coeff)", "  else objFunction.objective"))
m("p2-02", "phase2ObjectiveRow", "foldr replaced by foldl (expected equivalent: every contribution is added)",
  ("""  (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective objFunction).foldr
    (optimizeFeasibleSystem.phase2ObjectiveRow.substitute phase1Dict)
    { varMapSum := ∅, constant := 0 }""",
   """  (optimizeFeasibleSystem.phase2ObjectiveRow.signedObjective objFunction).foldl
    (fun acc var coeff => optimizeFeasibleSystem.phase2ObjectiveRow.substitute phase1Dict var coeff acc)
    { varMapSum := ∅, constant := 0 }"""))
m("p2-03", "phase2ObjectiveRow.substitute", "insertWith (+) replaced by insert (the accumulated coefficient is lost)",
  ("{ varMapSum := insertWith (fun new old => new + old) var coeff acc.varMapSum",
   "{ varMapSum := acc.varMapSum.insert var coeff"))
m("p2-04", "phase2ObjectiveRow.substitute", "insertWith keeps the old coefficient (the new one is lost)",
  ("{ varMapSum := insertWith (fun new old => new + old) var coeff acc.varMapSum",
   "{ varMapSum := insertWith (fun _ old => old) var coeff acc.varMapSum"))
m("p2-05", "phase2ObjectiveRow.substitute", "operands of combineVarLitMapSums swapped (expected equivalent: + commutes)",
  ("combineVarLitMapSums acc.varMapSum (row.varMapSum.map (fun _ c => c * coeff))",
   "combineVarLitMapSums (row.varMapSum.map (fun _ c => c * coeff)) acc.varMapSum"))
m("p2-06", "phase2ObjectiveRow.substitute", "basic row not scaled by the objective coefficient",
  ("(row.varMapSum.map (fun _ c => c * coeff))", "(row.varMapSum.map (fun _ c => c))"))
m("p2-07", "phase2ObjectiveRow.substitute", "constant contribution of a basic variable dropped",
  ("      constant := acc.constant + coeff * row.constant }", "      constant := acc.constant }"))
m("p2-08", "phase2ObjectiveRow.substitute", "no back-substitution: basic variables treated as non-basic",
  ("  match phase1Dict[var]? with\n  | none =>\n    { varMapSum := insertWith",
   "  match (none : Option DictValue) with\n  | none =>\n    { varMapSum := insertWith"))
m("p2-09", "optimizeFeasibleSystem", "simplexPivot gets fuel - 1",
  ("    simplexPivot fuel feasibleSystem.objectiveVar", "    simplexPivot (fuel - 1) feasibleSystem.objectiveVar"))
m("p2-10", "phase2ObjectiveRow.substitute", "the accumulated row is replaced, not combined, by a basic variable's row",
  ("combineVarLitMapSums acc.varMapSum (row.varMapSum.map (fun _ c => c * coeff))",
   "(row.varMapSum.map (fun _ c => c * coeff))"))

# --- transforms ----------------------------------------------------------------
m("gt-01", "getTransform", "coincident bounds are not fixed",
  ("""    if l = u then ([.fix var l], 0)
    else getTransform.boundTransforms nextFreshVar var (some l) (some u)""",
   """    getTransform.boundTransforms nextFreshVar var (some l) (some u)"""))
m("gt-02", "getTransform.boundTransforms", "a zero lower bound is shifted too",
  ("    if l = 0 then (upperTransforms, 0)", "    if False then (upperTransforms, 0)"))
m("gt-03", "getTransform.boundTransforms", "`l ≤ 0` needs no shift",
  ("    if l = 0 then (upperTransforms, 0)", "    if l ≤ 0 then (upperTransforms, 0)"))
m("gt-04", "getTransform.boundTransforms", "split ids swapped",
  ("(.split var nextFreshVar (nextFreshVar + 1) :: upperTransforms, 2)",
   "(.split var (nextFreshVar + 1) nextFreshVar :: upperTransforms, 2)"))
m("gt-05", "getTransform.boundTransforms", "a split consumes 3 ids",
  ("(.split var nextFreshVar (nextFreshVar + 1) :: upperTransforms, 2)",
   "(.split var nextFreshVar (nextFreshVar + 1) :: upperTransforms, 3)"))
m("gt-06", "getTransform.boundTransforms", "a shift consumes 2 ids",
  ("    else (.shift var nextFreshVar l :: upperTransforms, 1)", "    else (.shift var nextFreshVar l :: upperTransforms, 2)"))
m("gt-07", "getTransform", "a fix consumes 1 id",
  ("    if l = u then ([.fix var l], 0)", "    if l = u then ([.fix var l], 1)"))
m("gt-08", "getTransform.boundTransforms", "a non-negative variable consumes 1 id",
  ("    if l = 0 then (upperTransforms, 0)", "    if l = 0 then (upperTransforms, 1)"))
m("gt-09", "getTransform.boundTransforms", "split placed after the upper bound",
  ("(.split var nextFreshVar (nextFreshVar + 1) :: upperTransforms, 2)",
   "(upperTransforms ++ [.split var nextFreshVar (nextFreshVar + 1)], 2)"))
m("gt-10", "getTransform.boundTransforms", "shift placed after the upper bound",
  ("    else (.shift var nextFreshVar l :: upperTransforms, 1)", "    else (upperTransforms ++ [.shift var nextFreshVar l], 1)"))
m("gt-11", "getTransform", "fix uses the upper bound's value... i.e. `.fix var u` (expected equivalent: l = u)",
  ("    if l = u then ([.fix var l], 0)", "    if l = u then ([.fix var u], 0)"))
m("gen-01", "generateTransform", "`transforms ++ newTransforms`",
  ("(newTransforms ++ transforms, nextFreshVar + varOffset)", "(transforms ++ newTransforms, nextFreshVar + varOffset)"))
m("gen-02", "generateTransform", "a variable without a domain is non-negative",
  ("let domain := domainMap.getD var unbounded", "let domain := domainMap.getD var nonNegative"))
m("pre-01", "preprocess", "transforms generated with foldl",
  ("allVars.toList.foldr (generateTransform domainMap.unVarDomainMap) ([], maxVar + 1)",
   "allVars.toList.foldl (fun acc var => generateTransform domainMap.unVarDomainMap var acc) ([], maxVar + 1)"))
m("pre-02", "preprocess", "transforms applied to the objectives with foldl",
  ("objFunctions.map (fun obj => transforms.foldr applyTransformToObjective obj)",
   "objFunctions.map (fun obj => transforms.foldl (fun acc t => applyTransformToObjective t acc) obj)"))
m("pre-03", "preprocess", "transforms applied to the constraints with foldl",
  ("let transformedConstraints := transforms.foldr applyTransformToConstraints constraints",
   "let transformedConstraints := transforms.foldl (fun acc t => applyTransformToConstraints t acc) constraints"))
m("pre-04", "preprocess", "fresh ids start at maxVar, not maxVar + 1",
  ("([], maxVar + 1)", "([], maxVar)"))
m("ats-01", "applyTransforms", "objective half with foldl",
  ("  ( transforms.foldr applyTransformToObjective objFunction",
   "  ( transforms.foldl (fun acc t => applyTransformToObjective t acc) objFunction"))
m("ats-02", "applyTransforms", "constraint half with foldl",
  ("  , transforms.foldr applyTransformToConstraints constraints )",
   "  , transforms.foldl (fun acc t => applyTransformToConstraints t acc) constraints )"))
m("shift-01", "shiftVarInMap", "insert before erase (differs when newVar = oldVar)",
  ("((coeffs.erase oldVar).insert newVar coeff, coeff * shift)", "((coeffs.insert newVar coeff).erase oldVar, coeff * shift)"))
m("shift-02", "shiftVarInMap", "offset is `shift`, not `coeff * shift`",
  ("((coeffs.erase oldVar).insert newVar coeff, coeff * shift)", "((coeffs.erase oldVar).insert newVar coeff, shift)"))
m("shift-03", "shiftVarInMap", "old variable not erased",
  ("((coeffs.erase oldVar).insert newVar coeff, coeff * shift)", "(coeffs.insert newVar coeff, coeff * shift)"))
m("shift-04", "shiftVarInMap", "the coefficient is added to an existing entry of newVar instead of replacing it",
  ("((coeffs.erase oldVar).insert newVar coeff, coeff * shift)",
   "(insertWith (fun new old => new + old) newVar coeff (coeffs.erase oldVar), coeff * shift)"))
m("split-01", "splitVarInMap", "signs swapped",
  ("(((coeffs.erase oldVar).insert negVar (-coeff)).insert posVar coeff)",
   "(((coeffs.erase oldVar).insert negVar coeff).insert posVar (-coeff))"))
m("split-02", "splitVarInMap", "posVar inserted before negVar (differs when posVar = negVar)",
  ("(((coeffs.erase oldVar).insert negVar (-coeff)).insert posVar coeff)",
   "(((coeffs.erase oldVar).insert posVar coeff).insert negVar (-coeff))"))
m("split-03", "splitVarInMap", "old variable not erased",
  ("(((coeffs.erase oldVar).insert negVar (-coeff)).insert posVar coeff)",
   "((coeffs.insert negVar (-coeff)).insert posVar coeff)"))
m("split-04", "splitVarInMap", "erase after the inserts (differs when oldVar is posVar or negVar)",
  ("(((coeffs.erase oldVar).insert negVar (-coeff)).insert posVar coeff)",
   "(((coeffs.insert negVar (-coeff)).insert posVar coeff).erase oldVar)"))
m("asc-01", "applyShiftToConstraint", "rhs adjusted with +",
  ("withRhs (constraint.rhs - rhsAdjust) (withLhs newMap constraint)", "withRhs (constraint.rhs + rhsAdjust) (withLhs newMap constraint)"))
m("aso-01", "applyShiftToObjective", "passes the real shift (expected equivalent: the offset is discarded)",
  ("withObjective (shiftVarInMap origVar shiftedVar 0 objFunction.objective).1 objFunction",
   "withObjective (shiftVarInMap origVar shiftedVar _shiftBy objFunction.objective).1 objFunction"))
m("afc-01", "applyFixToConstraint", "rhs adjusted with +",
  ("(withRhs (constraint.rhs - coeff * value) constraint)", "(withRhs (constraint.rhs + coeff * value) constraint)"))
m("afc-02", "applyFixToConstraint", "fixed variable's term not erased",
  ("withLhs (constraint.lhs.erase fixedVar) (withRhs (constraint.rhs - coeff * value) constraint)",
   "(withRhs (constraint.rhs - coeff * value) constraint)"))
m("ato-01", "applyTransformToObjective", "fix leaves the objective term",
  ("  | .fix fixedVar _ => withObjective (objFunction.objective.erase fixedVar) objFunction",
   "  | .fix _ _ => objFunction"))
m("atc-01", "applyTransformToConstraints", "upper bound row appended, not prepended",
  ("  | .addUpperBound v bound => .leq ((∅ : VarLitMapSum).insert v 1) bound :: constraints",
   "  | .addUpperBound v bound => constraints ++ [.leq ((∅ : VarLitMapSum).insert v 1) bound]"))
m("atc-02", "applyTransformToConstraints", "upper bound row is a geq",
  ("  | .addUpperBound v bound => .leq ((∅ : VarLitMapSum).insert v 1) bound :: constraints",
   "  | .addUpperBound v bound => .geq ((∅ : VarLitMapSum).insert v 1) bound :: constraints"))
m("wo-01", "withObjective", "direction flipped",
  ("  | .max _ => .max newObjective\n  | .min _ => .min newObjective", "  | .max _ => .min newObjective\n  | .min _ => .max newObjective"))
m("un-01", "unapplyTransformToVarMap", "shift: `shiftedVal - shiftBy`",
  ("    let origVal := shiftedVal + shiftBy", "    let origVal := shiftedVal - shiftBy"))
m("un-02", "unapplyTransformToVarMap", "shift: shifted variable not erased",
  ("    (valMap.erase shiftedVar).insert origVar origVal", "    valMap.insert origVar origVal"))
m("un-03", "unapplyTransformToVarMap", "shift: missing value defaults to 1",
  ("    let shiftedVal := valMap.getD shiftedVar 0", "    let shiftedVal := valMap.getD shiftedVar 1"))
m("un-04", "unapplyTransformToVarMap", "split: `negVal - posVal`",
  ("    let origVal := posVal - negVal", "    let origVal := negVal - posVal"))
m("un-05", "unapplyTransformToVarMap", "split: negVar not erased",
  ("    ((valMap.erase negVar).erase posVar).insert origVar origVal", "    (valMap.erase posVar).insert origVar origVal"))
m("un-06", "unapplyTransformToVarMap", "split: posVar not erased",
  ("    ((valMap.erase negVar).erase posVar).insert origVar origVal", "    (valMap.erase negVar).insert origVar origVal"))
m("un-07", "unapplyTransformToVarMap", "fix: value not restored",
  ("  | .fix fixedVar value => valMap.insert fixedVar value", "  | .fix _ _ => valMap"))
m("un-08", "unapplyTransformToVarMap", "shift: insert before erase (differs when origVar = shiftedVar)",
  ("    (valMap.erase shiftedVar).insert origVar origVal", "    (valMap.insert origVar origVal).erase shiftedVar"))
m("un-09", "unapplyTransformToVarMap", "split: insert before the erases (differs when origVar is posVar or negVar)",
  ("    ((valMap.erase negVar).erase posVar).insert origVar origVal", "    ((valMap.insert origVar origVal).erase negVar).erase posVar"))
m("un-10", "unapplyTransformToVarMap", "split: missing negVar value defaults to 1",
  ("    let negVal := valMap.getD negVar 0", "    let negVal := valMap.getD negVar 1"))
m("uns-01", "unapplyTransformsToVarMap", "foldr instead of foldl",
  ("transforms.foldl (fun acc transform => unapplyTransformToVarMap transform acc) valMap",
   "transforms.foldr (fun transform acc => unapplyTransformToVarMap transform acc) valMap"))
m("post-01", "postprocess", "result not restricted to the original variables",
  ("let filteredVarVals := restrictKeys unappliedVarVals originalVars", "let filteredVarVals := unappliedVarVals"))
m("post-02", "postprocess", "transforms not unapplied",
  ("let unappliedVarVals := unapplyTransformsToVarMap transforms varVals", "let unappliedVarVals := varVals"))
m("co-01", "computeObjective", "missing value defaults to 1",
  ("coeff * varVals.getD var 0", "coeff * varVals.getD var 1"))

# --- both phases ---------------------------------------------------------------
m("tps-01", "twoPhaseSimplex", "fixed variables not reserved",
  ("findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints",
   "findFeasibleSolutionReserving fuel objectiveVars transformedConstraints"))
m("tps-02", "twoPhaseSimplex", "objective variables not reserved",
  ("findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints",
   "findFeasibleSolutionReserving fuel fixedVars transformedConstraints"))
m("tps-03", "twoPhaseSimplex", "zip order swapped",
  ("        (objFunctions.zip transformedObjs)", "        (transformedObjs.zip objFunctions)"))
m("tps-04", "twoPhaseSimplex", "originalVars from the constraints only",
  ("let originalVars := collectAllVars objFunctions constraints", "let originalVars := collectAllVars [] constraints"))
m("tps-05", "twoPhaseSimplex", "phase one gets fuel - 1",
  ("    findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints",
   "    findFeasibleSolutionReserving (fuel - 1) (objectiveVars ∪ fixedVars) transformedConstraints"))
m("tps-06", "twoPhaseSimplex", "phase two gets fuel + 1",
  ("      optimizeAllObjectives fuel originalVars transforms feasibleSystem",
   "      optimizeAllObjectives (fuel + 1) originalVars transforms feasibleSystem"))
m("tps-07", "twoPhaseSimplex", "objective variables reserved from the untransformed objectives",
  ("let objectiveVars := unions (transformedObjs.map (fun obj => keysSet obj.objective))",
   "let objectiveVars := unions (objFunctions.map (fun obj => keysSet obj.objective))"))
m("tps-08", "twoPhaseSimplex", "phase one runs on the untransformed constraints",
  ("    findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) transformedConstraints",
   "    findFeasibleSolutionReserving fuel (objectiveVars ∪ fixedVars) constraints"))
m("one-01", "optimizeOne", "the original objective is optimised, not the transformed one",
  ("let outcome ← optimizeFeasibleSystem fuel transformedObj feasibleSystem",
   "let outcome ← optimizeFeasibleSystem fuel origObj feasibleSystem"))
m("one-02", "optimizeOne", "the transformed objective is reported",
  ("pure { objectiveFunction := origObj, outcome := postprocessedOutcome }",
   "pure { objectiveFunction := transformedObj, outcome := postprocessedOutcome }"))
m("one-03", "optimizeOne", "outcome not postprocessed",
  ("pure { objectiveFunction := origObj, outcome := postprocessedOutcome }",
   "pure { objectiveFunction := origObj, outcome := outcome }"))
m("one-04", "optimizeOne", "phase two gets fuel - 1",
  ("let outcome ← optimizeFeasibleSystem fuel transformedObj feasibleSystem",
   "let outcome ← optimizeFeasibleSystem (fuel - 1) transformedObj feasibleSystem"))
m("all-01", "optimizeAllObjectives", "objectives optimised in reverse order",
  ("  objPairs.mapM (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem)",
   "  objPairs.reverse.mapM (optimizeAllObjectives.optimizeOne fuel originalVars transforms feasibleSystem)"))
m("solve-01", "solve", "always none",
  ("  (twoPhaseSimplex fuel domainMap objs constraints).toOption",
   "  ((twoPhaseSimplex fuel domainMap objs constraints).toOption).bind (fun _ => none)"))

# --- error sites: no committed guard can reach these (the plan forbids inputs on which the Haskell throws)
m("err-01", "pivot", "a missing leaving row returns the dictionary unchanged instead of throwing",
  ('  | none => throw (.impossible "pivot: Basic variable not found in Dict")', "  | none => pure dict"))
m("err-02", "pivot", "an entering variable missing from the row returns the dictionary unchanged",
  ('    | none => throw (.impossible "pivot: non basic variable not found in basic row")', "    | none => pure dict"))
m("err-03", "simplexPivot", "a missing objective row returns the dictionary as optimal",
  ('    | none => throw (.impossible "simplexPivot: objective row missing from the dictionary")', "    | none => pure (some dictionary)"))
m("err-04", "pivot", "the two checks report each other's message",
  ('  | none => throw (.impossible "pivot: Basic variable not found in Dict")',
   '  | none => throw (.impossible "pivot: non basic variable not found in basic row")'),
  ('    | none => throw (.impossible "pivot: non basic variable not found in basic row")',
   '    | none => throw (.impossible "pivot: Basic variable not found in Dict")'))
m("err-05", "removeBasic", "a nonzero artificial basic is not rejected",
  ("    if row.constant ≠ 0 then\n      throw", "    if False then\n      throw"))
m("err-06", "runPhaseOne", "a positive phase-one optimum is reported as infeasible instead of throwing",
  ("""          throw
            (.impossible
              "findFeasibleSolution: Objective RHS is positive after pivoting. This should be impossible. System without artificial vars (in Dict form)")""",
   "          pure none"))


def bodies():
    port = PORT.read_text()
    head = "import Linear.Simplex.Spec\nimport Linear.Simplex.Util\n"
    assert port.startswith(head)
    port_body = port[len(head):]
    test = TEST.read_text()
    test_head = "import Linear.Simplex.Solver.TwoPhase\nimport Test.Support\n"
    assert test.startswith(test_head)
    return port_body, test[len(test_head):]


def gen():
    OUT.mkdir(exist_ok=True)
    port_body, test_body = bodies()
    (OUT / "control.lean").write_text(IMPORTS + port_body + test_body)
    seen = set()
    bad = 0
    for ident, where, what, edits in M:
        assert ident not in seen, ident
        seen.add(ident)
        mutated = port_body
        for old, new in edits:
            if mutated.count(old) != 1:
                print(f"{ident}: old text occurs {mutated.count(old)} times")
                bad += 1
                continue
            mutated = mutated.replace(old, new)
        # same number of lines before the test body matters only for reporting; record it
        (OUT / f"{ident}.lean").write_text(IMPORTS + mutated + test_body)
    print(f"{len(M)} mutants written, {bad} bad edits")
    return 1 if bad else 0


def compile_one(path):
    out = path.with_suffix(".out")
    try:
        result = subprocess.run(["lean", "-DmaxErrors=100000", str(path)], capture_output=True, text=True, timeout=900)
        out.write_text(f"exit {result.returncode}\n" + result.stdout + result.stderr)
    except subprocess.TimeoutExpired:
        out.write_text("exit timeout\n")
    return path.stem


def run(only):
    files = sorted(OUT.glob("*.lean"))
    if only:
        files = [f for f in files if f.stem in only]
    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        for done in pool.map(compile_one, files):
            print("compiled", done, flush=True)
    return 0


def guard_labels(text):
    """line number of each `#guard` -> label of the comment above it."""
    labels = {}
    label = None
    for number, line in enumerate(text.splitlines(), 1):
        match = re.match(r"^-- (\S+) \(`\w+\.ghci`\): ", line) or re.match(r"^-- ((?:fuel|[a-z0-9-]+)-\d+[a-z]?): ", line)
        if match:
            label = match.group(1)
        if line.startswith("#guard"):
            labels[number] = label
    return labels


def report():
    rows = []
    test_total = TEST.read_text().count("\n#guard")
    for ident, where, what in [("control", "", "no mutation")] + [(i, w, d) for i, w, d, _ in M]:
        path = OUT / f"{ident}.lean"
        out = path.with_suffix(".out")
        if not out.exists():
            rows.append((ident, where, what, "NOT RUN", 0, []))
            continue
        text = path.read_text()
        lines = text.splitlines()
        start = next(i for i, line in enumerate(lines, 1) if line.startswith("namespace Linear.Simplex.Test"))
        labels = guard_labels(text)
        output = out.read_text()
        first = output.splitlines()[0] if output else ""
        errors = [int(n) for n in re.findall(r"\.lean:(\d+):\d+: error", output)]
        port_errors = [n for n in errors if n < start]
        guard_lines = sorted(labels)
        failed = []
        for n in errors:
            if n >= start:
                # the guard this error line belongs to
                owner = max((g for g in guard_lines if g <= n), default=None)
                failed.append(labels.get(owner, "?"))
        if first == "exit timeout":
            status = "TIMEOUT"
        elif port_errors:
            status = "INVALID"
        elif errors:
            status = "KILLED"
        elif first == "exit 0":
            status = "SURVIVED"
        else:
            status = "UNKNOWN"
        rows.append((ident, where, what, status, len(failed), failed))
    width = max(len(r[0]) for r in rows)
    counts = {}
    for ident, where, what, status, failed_count, failed in rows:
        counts[status] = counts.get(status, 0) + 1
        distinct = []
        for label in failed:
            if label not in distinct:
                distinct.append(label)
        sample = ", ".join(distinct[:4]) + (" ..." if len(distinct) > 4 else "")
        print(f"{ident:<{width}}  {status:<8}  {failed_count:>3} guards  {where}: {what}" + (f"  [{sample}]" if sample else ""))
    print()
    print(f"guards in the test file: {test_total}")
    print("totals:", ", ".join(f"{k} {v}" for k, v in sorted(counts.items())))
    return 0


def dual(ident, search_file, target):
    """One file holding the real port (imported) and mutant `ident` under
    `Linear.Simplex.Mutant`, followed by the Lean text of `search_file`."""
    port_body, _ = bodies()
    edits = next(e for i, _, _, e in M if i == ident)
    mutated = port_body
    for old, new in edits:
        assert mutated.count(old) == 1
        mutated = mutated.replace(old, new)
    assert mutated.count("\nnamespace Linear.Simplex\n") == 1 and mutated.count("\nend Linear.Simplex\n") == 1
    mutated = mutated.replace("\nnamespace Linear.Simplex\n", "\nnamespace Linear.Simplex.Mutant\n")
    mutated = mutated.replace("\nend Linear.Simplex\n", "\nend Linear.Simplex.Mutant\n")
    text = "import Linear.Simplex.Solver.TwoPhase\nimport Test.Support\n" + mutated + "\n" + pathlib.Path(search_file).read_text()
    pathlib.Path(target).write_text(text)
    return 0


if __name__ == "__main__":
    command = sys.argv[1] if len(sys.argv) > 1 else "report"
    if command == "dual":
        sys.exit(dual(sys.argv[2], sys.argv[3], sys.argv[4]))
    if command == "gen":
        sys.exit(gen())
    if command == "run":
        sys.exit(run(set(sys.argv[2:])))
    sys.exit(report())

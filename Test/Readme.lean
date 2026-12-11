import Linear
open Linear.Simplex

def x1 : VarLitMapSum := .ofList [(1, (1 : SimplexNum))]
def domains : VarDomainMap := ⟨.ofList [(1, nonNegative)]⟩

#eval twoPhaseSimplexTotal domains [.max x1] [.leq x1 15]

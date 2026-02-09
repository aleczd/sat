#Q3
""" Write some Python code that loads a textual file in DIMACS format into an internal representation of a clause set, 
for which we will use a list of lists. For example, (v1 ∨ ¬v2) ∧ (¬v1 ∨ v3)
would become [[1, −2], [−1, 3]]. """

def load_dimacs(path):
    file = open(path,"r")
    lines = file.read().splitlines()[1:]
    clauseSet = [0]*len(lines)
    for i in range(0,len(lines)):
        clauseSet[i] = [int(j) for j in (lines[i].split()[:-1])]
    return clauseSet

#Q4
""" Write a Python function simple sat solve in a single argument clause set that solves
the satisfiability of the clause set by running through all truth assignments. In case the clause
set is satisfiable it should output a satisfying assignment. A full (truth) assignment should be
represented by a list of literals. For example v1 ∧ ¬v2 ∧ v3 would be [1, -2, 3]. """

def simple_sat_solve(clause_set):
    n = 0
    for i in range(0,len(clause_set)):
        a = clause_set[i]
        a.sort()
        larger = max(int((a[0]**2)**0.5),a[-1])
        if larger > n:
            n = larger
    assignment = [0]*n
    for k in range(0,(2**n)):
        binK = [int(x) for x in list(bin(k)[2:])]
        if len(binK) != n:
            binK = [0]*(n-len(binK)) + binK
        for i in range(0,len(binK)):
            if binK[i] == 0:
                assignment[i] = -(i+1)
            else:
                assignment[i] = i+1
        for i in range(0,len(clause_set)):
            match = False
            for j in range(0,len(clause_set[i])):
                if clause_set[i][j] in assignment:
                    match = True
                    break
            if not match:
                break
            if (i == (len(clause_set)-1) and match):
                return assignment
    return "unsat"
       

#Q5
""" Write a recursive Python function branching sat solve in the two arguments clause set
and partial assignment that solves the satisfiability of the clause set by branching on the
two truth assignments for a given variable. In case the clause set is satisfiable under the partial
assignment it should output a satisfying assignment. When this is run with an empty partial
assignment it should act as a SAT-solver. A partial assignment should be represented by a list
of literals, as was a full assignment in the previous question """


def branching_sat_solve(clause_set, partial_assignment):
    if clause_set == []:
        return ("sat", partial_assignment)
    elif [] in clause_set:
        return ("unsat",None)
    else:
        branchVar = clause_set[0][0]
    newSet1 = []
    newSet2 = []
    for i in range(0,len(clause_set)):
        if branchVar not in clause_set[i]:
            if -branchVar in clause_set[i]:
                add = []
                for j in range(0,len(clause_set[i])):
                    if clause_set[i][j] == -branchVar:
                        continue
                    else:
                        add += [clause_set[i][j]]
                newSet1 += [add]
            else:
                newSet1 += [clause_set[i]]
        if -branchVar not in clause_set[i]:
            if branchVar in clause_set[i]:
                add = []
                for j in range(0,len(clause_set[i])):
                    if clause_set[i][j] == branchVar:
                        continue
                    else:
                        add += [clause_set[i][j]]
                newSet2 += [add]
            else:
                newSet2 += [clause_set[i]]
    branch1 = dpll_sat_solve(newSet1, partial_assignment+[branchVar])
    if branch1 != "unsat":
        return branch1    
    branch2 = dpll_sat_solve(newSet2, partial_assignment+[-branchVar])
    if branch2 != "unsat":
        return branch2
    return "unsat"

#Q6
""" #Write a Python function unit propagate in a single argument clause set which outputs
a new clause set after iteratively applying unit propagation until it cannot be applied further. """

def unit_propagate(clause_set):
    key = 0
    for i in range(0,len(clause_set)):
        if len(clause_set[i]) == 1:
            key = clause_set[i][0]
            break
    if key == 0:
        return clause_set
    else:
        newSet = []
        for i in range(0,len(clause_set)):
            if key not in clause_set[i]:
                if -key in clause_set[i]:
                    add = []
                    for j in range(0,len(clause_set[i])):
                        if clause_set[i][j] == -key:
                            continue
                        else:
                            add += [clause_set[i][j]]
                    newSet += [add]                
                else:
                    newSet += [clause_set[i]]
        return unit_propagate(newSet)

#Q7
""" Write a Python function pure literal eliminate in a single argument clause set which
outputs a new clause set after iteratively applying the pure literal assignment scheme until it
cannot be applied further.  """

def pure_literal_eliminate(clause_set):
    impures = []
    pures = []
    locations = []
    for i in range(0,len(clause_set)):
        for j in range(0,len(clause_set[i])):
            if int((clause_set[i][j]**2)**0.5) in impures:
                continue
            elif clause_set[i][j] not in pures:
                if -clause_set[i][j] in pures:
                    index = pures.index(-clause_set[i][j])
                    pures.pop(index)
                    locations.pop(index)
                    impures += [int((clause_set[i][j]**2)**0.5)]
                else:
                    pures += [clause_set[i][j]]
                    locations += [[i]]
            else:
                index = pures.index(clause_set[i][j])
                if i not in locations[index]:
                    locations[index] += [i]
    if pures == []:
        return clause_set
    else:
        filter = []
        for i in range(0,len(locations)):
            for j in range(0,len(locations[i])):
                if locations[i][j] not in filter:
                    filter += [locations[i][j]]
        newSet = []
        for j in range(0,len(clause_set)):
            if j in filter:
                continue
            else:
                newSet += [clause_set[j]]
        return pure_literal_eliminate(newSet)
            
#Q8
""" Write a recursive Python function dpll sat solve in the two arguments clause set and
partial assignment that solves the satisfiability of the clause set by applying unit propagation and pure literal elimination before branching on the two truth assignments for a given
variable (this is the famous DPLL algorithm). In case the clause set is satisfiable under the
partial assignment it should output a satisfying assignment. When this is run with an empty
partial assignment it should act as a SAT-solver.  """

def dpll_sat_solve(clause_set, partial_assignment):

    def unit_propagate2(clause_set,partial_assignment):
        key = 0
        for i in range(0,len(clause_set)):
            if len(clause_set[i]) == 1:
                key = clause_set[i][0]
                break
        if key == 0:
            return (clause_set,partial_assignment)
        else:
            newSet = []
            for i in range(0,len(clause_set)):
                if key not in clause_set[i]:
                    if -key in clause_set[i]:
                        add = []
                        for j in range(0,len(clause_set[i])):
                            if clause_set[i][j] == -key:
                                continue
                            else:
                                add += [clause_set[i][j]]
                        newSet += [add]                
                    else:
                        newSet += [clause_set[i]]
            return unit_propagate2(newSet,partial_assignment+[key])

    def pure_literal_eliminate2(clause_set,partial_assignment):
        impures = []
        pures = []
        locations = []
        for i in range(0,len(clause_set)):
            for j in range(0,len(clause_set[i])):
                if int((clause_set[i][j]**2)**0.5) in impures:
                    continue
                elif clause_set[i][j] not in pures:
                    if -clause_set[i][j] in pures:
                        index = pures.index(-clause_set[i][j])
                        pures.pop(index)
                        locations.pop(index)
                        impures += [int((clause_set[i][j]**2)**0.5)]
                    else:
                        pures += [clause_set[i][j]]
                        locations += [[i]]
                else:
                    index = pures.index(clause_set[i][j])
                    if i not in locations[index]:
                        locations[index] += [i]
        if pures == []:
            return (clause_set,partial_assignment)
        else:
            filter = []
            for i in range(0,len(locations)):
                for j in range(0,len(locations[i])):
                    if locations[i][j] not in filter:
                        filter += [locations[i][j]]
            newSet = []
            for j in range(0,len(clause_set)):
                if j in filter:
                    continue
                else:
                    newSet += [clause_set[j]]
            return pure_literal_eliminate2(newSet,partial_assignment+pures)

    def solve(clause_set,partial_assignment):
        up = unit_propagate2(clause_set,partial_assignment)
        pl = pure_literal_eliminate2(up[0],up[1])
        clause_set = pl[0]
        partial_assignment = pl[1]
        if clause_set == []:
            return partial_assignment
        elif [] in clause_set:
            return "unsat"
        else:
            branchVar = clause_set[0][0]
        newSet1 = []
        newSet2 = []
        for i in range(0,len(clause_set)):
            if branchVar not in clause_set[i]:
                if -branchVar in clause_set[i]:
                    add = []
                    for j in range(0,len(clause_set[i])):
                        if clause_set[i][j] == -branchVar:
                            continue
                        else:
                            add += [clause_set[i][j]]
                    newSet1 += [add]
                else:
                    newSet1 += [clause_set[i]]
            if -branchVar not in clause_set[i]:
                if branchVar in clause_set[i]:
                    add = []
                    for j in range(0,len(clause_set[i])):
                        if clause_set[i][j] == branchVar:
                            continue
                        else:
                            add += [clause_set[i][j]]
                    newSet2 += [add]
                else:
                    newSet2 += [clause_set[i]]
        branch1 = solve(newSet1, partial_assignment+[branchVar])
        if branch1 != "unsat":
            return branch1    
        branch2 = solve(newSet2, partial_assignment+[-branchVar])
        if branch2 != "unsat":
            return branch2
        return "unsat"

    return solve(clause_set,partial_assignment)
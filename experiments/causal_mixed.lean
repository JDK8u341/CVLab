import CVLab.BooleanCircuitSolver

open CVLab

def delayedContradiction (count : Nat) : BooleanCircuit (count+1) :=
  let constant := Fin.last count
  ⟨(List.finRange count).map (fun name => ⟨.and,name.castSucc,constant,name.castSucc⟩) ++
    [⟨.xor,constant,constant,constant⟩],[(constant,true)]⟩

def delayedUnsorted (count : Nat) : BooleanCircuit.SearchResult :=
  let constant := Fin.last count
  let equation := (AffinePort.coordinate constant).add (AffinePort.constant (count+1) true)
  (AffineSeamTable.solve (count+1) [equation]).elim ⟨false,0⟩
    (fun table => BooleanCircuit.searchStats table (delayedContradiction count).gates)

theorem delayedContradiction_unsatisfiable (count : Nat) :
    ¬ ∃ values, (delayedContradiction count).models values := by
  rintro ⟨values,gates,pins⟩
  let constant := Fin.last count
  let impossible : CircuitGate (count+1) := ⟨.xor,constant,constant,constant⟩
  have used : impossible ∈ (delayedContradiction count).gates :=
    List.mem_append_right _ List.mem_cons_self
  obtain ⟨index,valid,names⟩ := List.mem_iff_getElem.mp used
  have equation := gates ⟨index,valid⟩
  change _ = _ at equation
  have fixed := pins constant true List.mem_cons_self
  have gateEq : (delayedContradiction count).gate ⟨index,valid⟩ = impossible := names
  rw [gateEq] at equation
  change values constant = Bool.xor (values constant) (values constant) at equation
  simp [fixed] at equation

-- Each row is [AND gates, original order attempts, XOR-first attempts].
#eval [0,2,4,6,8].map fun count =>
  [count,(delayedUnsorted count).attempts,(delayedContradiction count).solveStats.attempts]

def tiedSelectors (count : Nat) : BooleanCircuit (count+2) :=
  let shared : Fin (count+2) := (Fin.last count).castSucc
  let zero : Fin (count+2) := Fin.last (count+1)
  let pins := [(zero,false)]
  let copy : List (CircuitGate (count+2)) := (List.finRange count).map fun name =>
    ⟨.xor,shared,zero,name.castSucc.castSucc⟩
  let nonlinear : List (CircuitGate (count+2)) := (List.finRange count).map fun name =>
    let copyName := name.castSucc.castSucc
    ⟨.and,copyName,copyName,copyName⟩
  ⟨copy ++ nonlinear,pins⟩

-- Each row is [AND gates, independent selectors, projected attempts].
#eval [1,2,4,8,16].map fun count =>
  let result := (tiedSelectors count).projectedSolveStats
  [count,result.2,result.1.attempts]

def selectorStar (count : Nat) : BooleanCircuit (count+1) :=
  let center := Fin.last count
  let gates : List (CircuitGate (count+1)) := (List.finRange count).map fun name =>
    ⟨.and,name.castSucc,center,name.castSucc⟩
  ⟨gates,[]⟩

-- Each row is [AND gates, leaves-first selectors, center-first selectors].
#eval [2,4,8,16].map fun count =>
  let star := selectorStar count
  [count,star.projectedSolveStats.2,(star.orient (fun _ => true)).projectedSolveStats.2]

/-- The operand graph consists of disjoint edges. The second ends are
    different names, each equal to the XOR of two independent inputs. -/
def affineMatching (count : Nat) : BooleanCircuit (2*count+2) :=
  let sharedA : Fin (2*count+2) := ⟨2*count,by omega⟩
  let sharedB : Fin (2*count+2) := ⟨2*count+1,by omega⟩
  let free (index : Fin count) : Fin (2*count+2) := ⟨index.val,by have := index.isLt; omega⟩
  let alias (index : Fin count) : Fin (2*count+2) := ⟨count+index.val,by have := index.isLt; omega⟩
  let copies := (List.finRange count).map fun index =>
    CircuitGate.mk .xor sharedA sharedB (alias index)
  let products := (List.finRange count).map fun index =>
    CircuitGate.mk .and (free index) (alias index) (free index)
  ⟨copies ++ products,[]⟩

-- Each row is [AND gates, original rank, optimized rank, cover visits, attempts].
#eval [2,4,8,16].map fun count =>
  let circuit := affineMatching count
  let result := circuit.optimalSolveStats
  [count,circuit.projectedSolveStats.2,result.rank,result.coverVisits,result.search.attempts]

/-- Three right operands are a, b and a XOR b. They are pairwise distinct
    linear directions. Two readouts suffice, and one does not. -/
def threeDirections : BooleanCircuit 6 :=
  ⟨[⟨.xor,0,1,2⟩,⟨.and,3,0,3⟩,⟨.and,4,1,4⟩,⟨.and,5,2,5⟩],[]⟩

example : (threeDirections.budgetedSolve 1).isSome = false := by decide +kernel
example : threeDirections.optimalSolveStats.rank = 2 := by decide +kernel
example : threeDirections.optimalSolveStats.search.found = true := by decide +kernel
example : (affineMatching 3).optimalSolveStats.rank = 1 := by decide +kernel
example : ((delayedContradiction 3).budgetedSolve 0).map (fun answer => answer.1.found) = some false := by
  decide +kernel

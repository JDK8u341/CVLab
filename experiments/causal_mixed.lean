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

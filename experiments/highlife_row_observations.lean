import CVLab.HighLifeSeparatorProjection
import CVLab.HighLifeRowWiring

open CVLab CVLab.HighLifeRowBlocks

private def names (n : Nat) (pos : 0 < n) (i : Int) : Fin n :=
  ⟨(i%(n : Int)).toNat,by
    have lo := Int.emod_nonneg i (show (n : Int) ≠ 0 by omega)
    have hi := Int.emod_lt_of_pos i (show 0 < (n : Int) by omega)
    omega⟩

private def smallName := names 3 (by decide)

private def palette : List Observation :=
  ([(-1,-4),(1,0),(1,4),(0,1),(2,1),(3,4),(0,5),(2,9),(3,-1),(1,-2)] :
    List (Int × Int)).flatMap fun (clock,row) =>
    [false,true].map fun live => ⟨clock,(2,row),live⟩

private def brute : List (Fin 3 → Bool) :=
  (List.range 8).map fun bits key => bits.testBit key.val

private def accepts (history : List Observation) (assignment : Fin 3 → Bool) : Bool :=
  history.all fun obs => read (assignment ∘ smallName) obs.clock obs.point == obs.bit

private def compare (history : List Observation) : IO Bool := do
  let expected := brute.filter (accepts history)
  match solveCertified smallName history with
  | none =>
    unless expected.isEmpty do throw (IO.userError "missed a joint witness")
    return false
  | some witness =>
    unless accepts history witness.value do throw (IO.userError "accepted an invalid joint witness")
    unless expected.all (fun candidate => (List.finRange 3).all fun key =>
        !witness.value key || candidate key) do
      throw (IO.userError "the computed witness was not the least")
    return true

private def large : IO Unit := do
  let limit := 2^128
  let name := names limit (by decide)
  let history : List Observation := [⟨0,(0,1),true⟩,⟨1,(0,4),true⟩,⟨1,(0,8),true⟩]
  match solveCertified name history with
  | none => throw (IO.userError "three forced bits on the large period should be satisfiable")
  | some witness =>
    unless witness.value (name 0) && witness.value (name 1) && witness.value (name 2) &&
      !witness.value (name (-(10^100))) && witness.decode (10^100+2) (0,9) == false do
      throw (IO.userError "large least witness or decoded phase disagreement")
  unless (solveCertified name (history ++ [⟨2,(0,9),true⟩])).isNone do
    throw (IO.userError "a later observation should contradict the implication chain")
  let one : Int → Fin 1 := fun _ => 0
  unless (solveCertified one [⟨1,(0,0),false⟩]).isNone &&
    (solveCertified smallName [⟨1,(0,0),false⟩]).isSome do
    throw (IO.userError "a shared source was accidentally split or an independent source merged")
  IO.println s!"Solved with three forced names in a universe of {limit} source names."

private def graphs : IO Unit := do
  let ordered := (List.finRange 3).flatMap fun src => (List.finRange 3).map fun dst => (src,dst)
  let mut count := 0
  let mut impossible := 0
  for mask in [:512] do
    let arrows := ordered.zipIdx.filterMap fun ((src,dst),j) =>
      if mask.testBit j then some (Clause.arrow src dst) else none
    for (src,dst) in ordered do
      let clauses := [.pin src true,.pin dst false] ++ arrows
      let fabric : Fabric (Fin 3) := ⟨src,clauses.toArray⟩
      unless compileHistory fabric.name fabric.history == clauses do
        throw (IO.userError "the row fabric changed a constraint or its vertex identity")
      let possible := brute.any fun value => clauses.all fun c => c.eval value
      let found := solveCertified fabric.name fabric.history
      unless found.isSome == possible do
        throw (IO.userError "wired graph reachability disagrees with the reference")
      if !possible then impossible := impossible+1
      count := count+1
  IO.println s!"{count} wired graph/source/sink cases; {impossible} forced contradictions."

private def boundary : IO Unit := do
  let chain : List (Clause (Fin 3)) := [.arrow 0 1,.arrow 1 2]
  let expose : Fin 2 → Fin 3 := fun slot => if slot.val = 0 then 0 else 2
  for a in [false,true] do
    for b in [false,true] do
      let onBoundary : Fin 2 → Bool := fun slot => if slot.val = 0 then a else b
      let aliases : Fin 2 → Fin 3 := fun _ => 1
      unless (Clause.extend chain expose onBoundary).isSome == (!a || b) &&
          (Clause.extend chain aliases onBoundary).isSome == (a == b) do
        throw (IO.userError "eliminating a hidden name or joining two aliases changed the interface")
  IO.println "Boundary extension preserves hidden paths and detects conflicting aliases."

def main : IO Unit := do
  let mut solved := 0
  let mut checked := 0
  for a in palette do
    for b in palette do
      for c in palette do
        if ← compare [a,b,c] then
          solved := solved+1
        checked := checked+1
  IO.println s!"{checked} joint histories checked against all eight assignments; {solved} satisfiable."
  large
  graphs
  boundary

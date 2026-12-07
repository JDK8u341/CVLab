import CVLab.PeriodicInterfacePreimage

open CVLab CVLab.PeriodicColumns CVLab.PeriodicColumns.FrontierPreimage

private def replayFits (rule : Rule) (queries : List (Reading p)) (program : Program p) : Bool :=
  queries.all fun q => evolve rule q.age program.decode q.site == q.value

private def coupledPins : List (Reading 11) :=
  [11,0,1,2,3].flatMap fun (lane : Fin 12) =>
    (([-1,0,1] : List Int).filter fun row => !(lane.val == 1 && row == 0)).map fun row =>
      ⟨row,lane,0,(lane.val == 11 || lane.val == 3) && row != 0⟩

private def checkCommon (rule : LocalPolynomialRule r) : IO Unit := do
  let left : List (Reading 11) := [⟨0,0,1,true⟩]
  let right (bit : Bool) : List (Reading 11) := [⟨0,2,1,bit⟩]
  let side (bit : Bool) := right bit ++ coupledPins
  unless (compilePacked rule (left++coupledPins)).1.isSome && (compilePacked rule (side false)).1.isSome do
    throw (IO.userError "the two sides should have their own witnesses before synchronization")
  let rejected := compileInterface rule left (side false)
  unless interfaceSites left (side false) == [(1,0)] && rejected.program.isNone && rejected.branches == 2 &&
      (compilePacked rule (left++side false)).1.isNone do
    throw (IO.userError "different witnesses on the shared bit were incorrectly combined")
  let accepted := compileInterface rule left (side true)
  let some witness := accepted.program | throw (IO.userError "lost a common true interface value")
  unless accepted.branches == 2 && witness.decode (1,0) && replayFits r (left++side true) witness do
    throw (IO.userError "a common witness failed its planar replay or skipped the false branch")
  IO.println "One shared bit forced both branches to be checked. Incompatible sides were rejected, and the common true bit was recovered."

private def checkWidth : IO Unit := do
  let left : List (Reading 11) := [⟨0,0,1,true⟩,⟨1,0,1,true⟩,⟨2,0,1,true⟩]
  let right : List (Reading 11) := [⟨0,2,1,true⟩,⟨1,2,1,true⟩,⟨2,2,1,true⟩]
  let problem := left++right
  let interface := interfaceSites left right
  let before := componentProfiles lifeLocalPolynomial problem
  let known := interfacePins left right (fun _ => false)
  let after := componentProfiles lifeLocalPolynomial (problem++known)
  let allSame := (List.range 32).all fun mask =>
    let pins := interfacePins left right (fun point => mask.testBit (point.2+1).toNat)
    componentProfiles lifeLocalPolynomial (problem++pins) == after
  let widths := (after.flatten.map fun (held,fresh) => held+fresh)
  unless interface == [(1,-1),(1,0),(1,1),(1,2),(1,3)] && before.length == 1 &&
      (before.flatten.map fun (held,fresh) => held+fresh).foldl max 0 == 13 &&
      widths.foldl max 0 == 6 && (after.map List.length).mergeSort == [1,1,1,1,1,3,3] &&
      (before.map FrontierWitness.candidateBound).sum == 33792 &&
      (after.map FrontierWitness.candidateBound).sum == 389 && allSame do
    throw (IO.userError "the claimed interface did not separate the connected request supports")
  let result := compileInterface lifeLocalPolynomial left right
  let some program := result.program | throw (IO.userError "the split width example should be satisfiable")
  unless result.branches == 1 && result.work.checked == 373 && replayFits life problem program &&
      (interface.all fun point => !program.decode point) do
    throw (IO.userError "the first common assignment failed or a witness crossed the interface")
  IO.println s!"Five interface addresses split six observations, width 13 to 6. The first assignment completed after {result.work.checked} local checks (bound 389)."

def main : IO Unit := do
  checkCommon lifeLocalPolynomial
  checkCommon highLifeLocalPolynomial
  checkWidth

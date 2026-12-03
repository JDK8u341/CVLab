import CVLab.HighLifeRowBlocks

open CVLab CVLab.HighLifeRowBlocks

private def glyph (bits : Array Bool) (i : Int) : Bool :=
  bits[(i%(bits.size : Int)).toNat]?.getD false

/-- Crop a periodic seed with twelve cells of margin on every side. -/
private def seed (bits : Array Bool) : List Point :=
  (List.range 29).flatMap fun (x : Nat) =>
    (List.range 53).filterMap fun (y : Nat) =>
      let row : Int := (y : Int)-26
      let occupied := if glyph bits (row/4) then 1 else 3
      if row%4 = occupied then some ((x : Int)-14,row) else none

private def sparseTick (rule : Rule) (live : Std.HashSet Point) : Std.HashSet Point := Id.run do
  let mut candidates : Std.HashSet Point := ∅
  for p in live do
    candidates := candidates.insert p
    for delta in moore do
      candidates := candidates.insert (add p delta)
  let mut result : Std.HashSet Point := ∅
  for p in candidates do
    if rule (live.contains p) (neighborCount live.contains p) then
      result := result.insert p
  return result

private def compareWindow (program : Program) : IO Nat := do
  let mut physical := Std.HashSet.ofList (seed program.period)
  let mut phases : Array (Std.HashSet Point) := #[]
  let mut checks := 0
  for t in [:13] do
    if t < 4 then phases := phases.push physical
    let state := program.advance t
    for x in [:5] do
      for y in [:29] do
        let point : Point := ((x : Int)-2,(y : Int)-14)
        unless state.decode point == physical.contains point do
          throw (IO.userError s!"HighLife sparse reference disagrees at time {t}, point {point}")
        checks := checks+1
    if t < 12 then
      physical := sparseTick highLife physical
  let large : Int := -(10^100)+19
  let signed := (program.advance (10^120)).advance (large-10^120)
  let physicalPeriod : Int := 4*(program.period.size : Int)
  for i in [:12] do
    let y : Int := -(10^110)+i
    let representative := y%physicalPeriod
    unless signed.decode (0,y) == phases[(large%4).toNat]!.contains (0,representative) do
      throw (IO.userError "signed clock or Euclidean slot reduction disagrees")
    let marker := signed.decode (0,4*y+1)
    unless (Bool.xor marker (2 ≤ large%4)) == glyph program.period y do
      throw (IO.userError "the phase-adjusted marker failed to recover the original input bit")
  return checks

def main : IO Unit := do
  let programs := (List.range 8).map fun n =>
    let bits := #[n.testBit 0,n.testBit 1,n.testBit 2]
    (⟨bits,by change 0 < 3; decide,0⟩ : Program)
  let mut checks := 0
  for program in programs do
    checks := checks + (← compareWindow program)
  let lifeSeed := Std.HashSet.ofList (seed #[false])
  let lifeRun := (List.range 4).foldl (fun live _ => sparseTick life live) lifeSeed
  unless !(lifeRun.contains (0,3)) && lifeSeed.contains (0,3) do
    throw (IO.userError "expected Life to lose the uniform-letter array")
  let a : Program := ⟨#[false,true,false],by decide,-(10^100)⟩
  let complement : Program := ⟨#[true,false,true,true,false,true],by decide,10^120+2⟩
  unless a.compare complement && !(a.compare (complement.advance 1)) &&
    (a.advance 1).compare (complement.advance 1) do
    throw (IO.userError "periodic program equality should normalize parity and the phase-two complement")
  IO.println s!"{checks} sparse HighLife reads, all eight local letter triples, and 96 signed reads with markers."
  IO.println "The same uniform-letter input fails to return after four steps in Life."

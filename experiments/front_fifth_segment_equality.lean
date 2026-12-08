import CVLab.FrontFifthSegmentEquality

open CVLab CVLab.FrontFifth.History

private def inputs (age : Nat) : List (List FrontStream.Block) :=
  [[],[⟨true,0⟩,⟨false,0⟩],
   [⟨true,1⟩],[⟨true,5⟩],[⟨true,2*age⟩],[⟨true,2*age+9⟩],
   [⟨false,1⟩],[⟨false,7⟩],[⟨false,8⟩],[⟨false,19⟩],
   [⟨true,8⟩,⟨false,1⟩],
   [⟨true,9⟩,⟨false,1⟩],
   [⟨true,2*age-15⟩,⟨false,1⟩],
   [⟨true,8⟩,⟨false,2⟩,⟨true,4⟩],
   [⟨false,1⟩,⟨true,8⟩,⟨false,1⟩,⟨true,4⟩],
   [⟨true,6⟩,⟨false,2⟩,⟨true,7⟩],
   [⟨false,9⟩,⟨true,7⟩]]

private def checkPairs (high : Bool) (age : Nat) (late : 28 ≤ age) : IO (Nat × Nat) := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let full := (List.finRange (minimumCount high age)).map (fromNumber high late)
  let rows := (inputs age).map fun blocks =>
    (blocks,Segment.compile blocks,full.map fun code => program.advance late code blocks)
  let mut pairs := 0
  let mut equal := 0
  for ((a,sa,asig),i) in rows.zipIdx do
    for (b,sb,bsig) in rows.drop i do
      let answer := SegmentForm.difference program late sa sb
      let same := asig == bsig
      unless answer.isNone == same do
        throw (IO.userError s!"Local probes disagreed with the full comparison at age {age}, rule flag {high}")
      if let some probe := answer then
        unless program.advance late probe a != program.advance late probe b do
          throw (IO.userError "The returned code did not distinguish its pair")
      else
        equal := equal+1
      pairs := pairs+1
  return (pairs,equal)

private def checkHuge : IO Unit := do
  let age : Nat := 4*10^100+27
  have late : 28 ≤ age := by dsimp [age]; omega
  let program := BlockProgram.prepare (Compiled.prepare false (phaseOf age))
  let a := Segment.compile [⟨true,10^100⟩,⟨false,1⟩]
  let b := Segment.compile [⟨true,10^100+1⟩,⟨false,1⟩]
  let first : CompactCode false age := .inl ⟨0,by omega⟩
  let last : CompactCode false age := .inl ⟨2*age-7,by omega⟩
  for boundary in [first,last] do
    unless a.applyTo program late boundary == b.applyTo program late boundary do
      throw (IO.userError "The example unexpectedly differed at an endpoint")
  let slot ← IO.mkRef (none : Option (CompactCode false age))
  let start ← IO.monoNanosNow
  slot.set (SegmentForm.difference program late a b)
  let done ← IO.monoNanosNow
  let some code ← slot.get | throw (IO.userError "The interior pulse was missed")
  unless a.applyTo program late code != b.applyTo program late code do
    throw (IO.userError "The interior witness did not distinguish")
  let .inl interior := code | throw (IO.userError "The witness did not come from the interior long range")
  unless interior.val > 0 && interior.val < 2*age-7 do
    throw (IO.userError "The witness was not interior")
  IO.println s!"Distinguished the two mixed segments with an interior ordinal using at most 98 probes in {(done-start)/1000} μs after preparation."
  let all := Segment.compile [⟨true,2*age⟩]
  let bigger := Segment.compile [⟨true,2*age+10^100⟩]
  unless (SegmentForm.difference program late all bigger).isNone do
    throw (IO.userError "Two saturated live transformations differed")
  let before := Segment.compile [⟨true,10^100⟩,⟨false,3⟩]
  let suffix := Segment.compile [⟨false,7⟩,⟨true,2⟩]
  unless (SegmentForm.difference program late
      (Segment.append 8 (Segment.append 8 before all) suffix)
      (Segment.append 8 (Segment.append 8 before bigger) suffix)).isNone do
    throw (IO.userError "Composition did not preserve equality")

def main : IO Unit := do
  let mut pairs := 0
  let mut equal := 0
  for age in [28,29,30,31] do
    if late : 28 ≤ age then
      for high in [false,true] do
        let (a,b) ← checkPairs high age late
        pairs := pairs+a
        equal := equal+b
  IO.println s!"Compared {pairs} candidate pairs against the full set of history ordinals, including {equal} equivalent pairs."
  checkHuge

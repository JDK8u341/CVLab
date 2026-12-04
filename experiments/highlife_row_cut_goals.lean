import CVLab.HighLifeRowCutGoals

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.CutGoals
open CVLab.FiniteCapacityFlow CVLab.FiniteCapacityFlow.BinaryCut

private def checkTables : IO Unit := do
  let mut checked := 0
  for a in List.range 5 do
    for b in List.range 5 do
      for c in List.range 5 do
        for d in List.range 5 do
          let table : Table := ⟨a,b,c,d⟩
          if a+d ≤ b+c then
            let arcs := table.arcs 0 1 2 3
            for x in [false,true] do
              for y in [false,true] do
                let side (i : Nat) := if i == 0 then true else if i == 2 then x else if i == 3 then y else false
                unless price arcs side == table.eval x y && arcs.length ≤ 6 && arcs.all (fun a => 0 < a.capacity) do
                  throw (IO.userError "a nonnegative binary decomposition changed a visible price")
            checked := checked+1
  IO.println s!"{checked} submodular tables out of 625 bounded tables matched all four cut prices."

private def smallFrame : Frame := ⟨-1,4⟩

private def smallGoals : List BlockGoals :=
  [⟨-2,[⟨1,0,false,7⟩]⟩,⟨-1,[⟨0,1,true,5⟩,⟨1,0,false,4⟩]⟩,firstRowMixed 8 3,
   ⟨1,[⟨3,0,true,6⟩,⟨2,1,false,2⟩,⟨1,2,true,8⟩]⟩,⟨3,[⟨1,0,false,11⟩]⟩]

private def flatWord (frame : Frame) (bits : Nat) : Int → Bool :=
  fun i => if frame.origin ≤ i && i < frame.origin+(frame.length : Int) then
    bits.testBit (i-frame.origin).toNat else false

private def checkPhysical : IO Unit := do
  let some program := compile smallFrame smallGoals | throw (IO.userError "a legal mixed-phase problem was rejected")
  let result := program.solve
  let mut direct : Option Nat := none
  for bits in List.range (2^smallFrame.length) do
    let word := flatWord smallFrame bits
    let reconstructed := smallFrame.word (smallFrame.paint word)
    let expected := totalLoss smallGoals word
    unless price program.arcs (smallFrame.paint word) == expected &&
        (List.range 12).all (fun k => reconstructed ((k : Int)-5) == word ((k : Int)-5)) do
      throw (IO.userError "the cut changed the shared assignment or a physical loss")
    direct := some ((direct.map (min expected)).getD expected)
  unless direct == some result.loss && totalLoss smallGoals result.word == result.loss do
    throw (IO.userError "the compiled minimum differed from the physical minimum")
  for t in List.range 4 do
    let reference := evolve highLife t result.seed
    for y in List.range 28 do
      let site : Point := (-1,(y : Int)-10)
      unless result.cellAt t site == reference site do
        throw (IO.userError "the chosen cut did not decode to its physical orbit")
  let fixedExterior : Frame := ⟨0,1⟩
  let some boundary := compile fixedExterior [firstRowGoal false 5]
    | throw (IO.userError "fixed outside input should permit a unary goal")
  unless (compile smallFrame [firstRowGoal false 5]).isNone &&
      (compile smallFrame [firstRowMixed 2 7]).isNone &&
      (compile smallFrame [firstRowMixed 7 7]).isSome && boundary.solve.loss == 5 do
    throw (IO.userError "the compiler misclassified a dark, balanced, or exterior goal")
  IO.println s!"All 16 seeds matched every compiled price. The mixed-phase optimum was {result.loss}, with 112 direct cell checks."

private def hugeClock : IO Unit := do
  let span : Nat := 2^128
  let lo : Int := -(span : Int)
  let frame : Frame := ⟨lo,2⟩
  let bundles : List BlockGoals :=
    [⟨lo,[⟨4*span,1,true,9⟩]⟩,⟨lo+1,[⟨4*span+1,0,true,8⟩,⟨1,0,false,3⟩,⟨2,1,false,7⟩]⟩]
  let some program := compile frame bundles | throw (IO.userError "large signed coordinates or clocks were rejected")
  let result := program.solve
  let site : Point := (0,4*(lo+1))
  unless result.loss == 3 && result.word lo && result.word (lo+1) &&
      result.cellAt (4*span+1) site && result.cellAt (4*span+1) site == result.cellAt 1 site &&
      program.arcs.length ≤ 12 do
    throw (IO.userError "the large parameters changed the bounded cut or the phase read")
  IO.println s!"At a negative coordinate of magnitude 2^128 and time 4*2^128+1, {program.arcs.length} arcs sufficed for two editable letters."

def main : IO Unit := do
  checkTables
  checkPhysical
  hugeClock

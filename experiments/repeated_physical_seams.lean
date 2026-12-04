import CVLab.ThresholdCutNetwork

open CVLab CVLab.ThresholdCuts CVLab.ThresholdSeamClosure
open CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private abbrev widths : Fin 2 → Nat := fun _ => 7

private def prizes : List (Prize widths) :=
  [⟨0,0,4,by decide,by decide,1⟩,⟨1,4,8,by decide,by decide,1⟩]

private def forward : Seam widths := ⟨0,3,1,3⟩
private def backward : Seam widths := ⟨1,3,0,3⟩
private def missing : Seam widths := ⟨0,4,1,3⟩

private def small : IO Unit := do
  let base := prepareHistory [] prizes
  let mut checked := 0
  for a in List.range 4 do
    for b in List.range 3 do
      let runs := [⟨forward,a⟩,⟨missing,0⟩,⟨backward,b⟩,⟨forward,b⟩]
      let explicit := SeamRun.expand runs
      let some state := prepareRepeated [] prizes runs | throw (IO.userError "retained physical names were rejected")
      let some reference := base.append explicit | throw (IO.userError "the explicit schedule was rejected")
      let t := state.threshold.val
      unless state.value == (solve explicit prizes).value && state.value == reference.value &&
          (List.finRange 2).all (fun i => t i == reference.threshold.val i) do
        throw (IO.userError "the compressed constraints changed the fixed-name witness")
      for ordinal in List.range (explicit.length+1) do
        let expected := explicit[ordinal]?.map fun e =>
          (base.vertices.idxOf (e.src,e.trigger.val+1)+2,base.vertices.idxOf (e.dst,e.target.val+1)+2,3)
        unless (state.seamArcAt ordinal).map (fun arc => (arc.tail,arc.head,arc.capacity)) == expected do
          throw (IO.userError "the compressed schedule changed an original occurrence address")
      for rule in [life,highLife] do
        let config := (IndependentGliderQueries.grid widths t).decode 0
        let reference := evolve rule 3 config
        for lane in List.finRange 2 do
          for row in List.range 7 do
            let p := Glider.marker 3 lane.val row
            unless state.cellAt 3 p == reference p do
              throw (IO.userError "a compressed physical marker disagreed with direct evolution")
      checked := checked+1
  unless (prepareRepeated [] prizes [⟨missing,1⟩]).isNone &&
      (prepareRepeated [] prizes [⟨missing,0⟩]).isSome do
    throw (IO.userError "the endpoint admission rule mishandled empty or unsupported runs")
  IO.println s!"{checked} schedules matched explicit optima, original occurrence addresses, and 14 evolved markers under each rule."

private def huge : IO Unit := do
  let span : Nat := 2^128
  let runs := [⟨forward,span⟩,⟨missing,0⟩,⟨backward,2⟩,⟨forward,1⟩]
  let some state := prepareRepeated [] prizes runs | throw (IO.userError "large retained run was rejected")
  let pair := fun i => (state.seamArcAt i).map (fun a => (a.tail,a.head,a.capacity))
  unless state.value == 1 && state.count == state.baseCount+span+3 &&
      pair 0 == some (7,8,3) && pair (span-1) == some (7,8,3) && pair span == some (8,7,3) &&
      pair (span+1) == some (8,7,3) && pair (span+2) == some (7,8,3) && (pair (span+3)).isNone do
    throw (IO.userError "a 128-bit run lost an occurrence identity or changed the optimum")
  for lane in List.finRange 2 do
    for row in List.range 7 do
      let marker := Glider.marker (span+3) lane.val row
      unless state.cellAt (span+3) marker == decide (state.thresholdAt lane ≤ row) do
        throw (IO.userError "the long-time marker did not agree with the threshold")
  IO.println s!"{state.program.nodes} node uses represented {state.baseCount} base arcs and 2^128+3 added occurrences. Checked six ordinal boundaries and 14 markers at time 2^128+3."

def main : IO Unit := do
  small
  huge

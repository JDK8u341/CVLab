import CVLab.ThresholdBlinkerStrips

open CVLab CVLab.ThresholdSeamClosure CVLab.ThresholdCuts
open CVLab.ThresholdBlinkerStrips
open CVLab.IndependentGliderQueries (Thresholds)

private abbrev widths : Fin 2 → Nat := fun _ => 7
private def a : Name widths := ⟨0,3⟩
private def b : Name widths := ⟨1,3⟩
private def forward : Link widths := ⟨a,b,0,1⟩
private def backward : Link widths := ⟨b,a,1,2⟩

private def goals : List Goal :=
  [⟨0,marker 0 a,true,4⟩,⟨1,marker 1 b,false,4⟩,
   ⟨1,marker 0 a,false,7⟩,⟨0,(-5,0),true,500⟩]

private def literalCells (t : Thresholds widths) : List Point :=
  (List.finRange 2).flatMap fun lane =>
    (List.finRange (widths lane)).flatMap fun row =>
      if (t lane).val ≤ row.val then
        [((5*(lane.val : Int))-1,5*(row.val : Int)),(5*(lane.val : Int),5*(row.val : Int)),
          (5*(lane.val : Int)+1,5*(row.val : Int))]
      else []

private def finiteRegression : IO Unit := do
  let runs : List (SeamRun widths) := [⟨forward.seam,2⟩,⟨backward.seam,1⟩,⟨forward.seam,3⟩]
  let root := prepare goals runs
  let some edit := root.retireRange 0 5 | throw (IO.userError "a physical cross-leaf interval was rejected")
  let some last := edit.retireRange 5 6 | throw (IO.userError "the last forward slot did not retain its ordinal")
  let fixedGoals := compileGoals widths goals
  unless fixedGoals.1 == 7 && fixedGoals.2.length == 2 && root.value == 11 && edit.value == 11 &&
      last.value == 15 && root.core.seamLive 0 && !edit.core.seamLive 0 && edit.core.seamLive 5 &&
      last.core.activeSeams.isEmpty && (edit.retireRange 4 6).isNone do
    throw (IO.userError "the compiled objective, the remaining seam, or the persistent branch changed")
  let mut reads := 0
  for high in [false,true] do
    let rule := PlanarRaster.rasterRule high
    for state in [root,edit,last] do
      let reference := fun time => evolve rule time (finitePattern (literalCells state.core.threshold.val))
      for time in List.range 4 do
        let direct := reference time
        let points : List Point := [(-5,0),(-2,0),(-1,0),(0,-2),(0,-1),(1,0),(2,0),(3,0),
          marker time a,marker time b,(4,15),(5,15),(6,15),(5,16),(0,30),(5,33)]
        for p in points do
          unless state.cellAt time p == direct p do
            throw (IO.userError "a strip cell disagreed with the independently rendered seed")
          reads := reads+1
      let mut optimum := 0
      for x in List.finRange 8 do
        for y in List.finRange 8 do
          let t : Thresholds widths := fun lane => if lane.val == 0 then x else y
          let orbit := fun time => evolve rule time (finitePattern (literalCells t))
          let allowed := state.core.activeSeams.all (fun e =>
            !orbit 0 (marker 0 ⟨e.src,e.trigger⟩) || orbit 1 (marker 1 ⟨e.dst,e.target⟩))
          if allowed then
            optimum := max optimum (score goals orbit)
      unless optimum == state.value && score goals reference == state.value do
        throw (IO.userError "the cut optimum disagreed with exhaustive physical scores")
  IO.println s!"{reads} strip reads matched direct Life and HighLife evolution. Three checkpoints matched exhaustive optimization over 64 seeds per rule."

private def hugeRegression : IO Unit := do
  let span := 2^128
  let runs : List (SeamRun widths) := [⟨forward.seam,span⟩,⟨forward.seam,span⟩,⟨backward.seam,2⟩]
  let root := prepare goals runs
  let some free := root.retireRange 0 (span+span) | throw (IO.userError "the huge physical batch was rejected")
  let readPoints := (root.core.seamRangeDelta 0 (span+span)).length
  unless readPoints == 1 && root.value == 11 && free.value == 15 &&
      free.core.program.retired.size == span+span && root.core.seamLive (span+span-1) &&
      !free.core.seamLive (span+span-1) && free.core.seamLive (span+span) &&
      free.cellAt span (marker span a) && free.cellAt (span+1) (marker (span+1) a) &&
      !free.cellAt (span+1) (marker span a) && !free.cellAt (span+1) (marker (span+1) b) do
    throw (IO.userError "the compressed batch or phase read changed the long physical answer")
  let tall : Fin 1 → Nat := fun _ => span
  let tip : Name tall := ⟨0,⟨span-1,by change span-1 < span; omega⟩⟩
  let before : Name tall := ⟨0,⟨span-2,by change span-2 < span; omega⟩⟩
  let query := [⟨span,marker span before,false,3⟩,⟨span+1,marker (span+1) tip,true,5⟩]
  let state := prepare query ([] : List (SeamRun tall))
  unless state.value == 8 && state.core.thresholdAt 0 == span-1 &&
      state.cellAt (span+1) (marker (span+1) tip) && !state.cellAt span (marker span before) do
    throw (IO.userError "the large coordinate threshold was not recovered")
  IO.println "One directed decrease retired 2^129 seam occurrences. A separate strip recovered a 128-bit threshold from two raw phase goals."

def main : IO Unit := do
  finiteRegression
  hugeRegression

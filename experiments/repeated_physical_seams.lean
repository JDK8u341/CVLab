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
        let expectedRange := if ordinal < explicit.length then some (ordinal,explicit.length) else none
        unless state.liveSeamInterval ordinal == expectedRange do
          throw (IO.userError "the fresh schedule changed its live interval")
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

private def retirements : IO Unit := do
  let runs : List (SeamRun widths) := [⟨forward,1⟩,⟨backward,1⟩,⟨forward,1⟩]
  let some initial := prepareRepeated [] prizes runs | throw (IO.userError "retirement fixture was rejected")
  let some kept := initial.retire 0 | throw (IO.userError "the first forward seam should be active")
  let some freed := kept.retire 2 | throw (IO.userError "the last forward seam should be active")
  let some fork := initial.retire 2 | throw (IO.userError "the parent branch lost an ordinal")
  unless initial.value == 1 && kept.value == 1 && freed.value == 2 && fork.value == 1 &&
      kept.value == (solve [backward,forward] prizes).value && freed.value == (solve [backward] prizes).value &&
      kept.activeSeams.length == 2 && freed.activeSeams.length == 1 && freed.count == initial.count &&
      (freed.seamArcAt 0).map (·.capacity) == some 0 && (freed.seamArcAt 1).map (·.capacity) == some 3 &&
      (freed.seamArcAt 2).map (·.capacity) == some 0 && (initial.seamArcAt 0).map (·.capacity) == some 3 &&
      (kept.retire 0).isNone && (kept.retire 3).isNone do
    throw (IO.userError "retirement lost an appearance identity or changed a still-required implication")
  for rule in [life,highLife] do
    let expected := evolve rule 3 ((IndependentGliderQueries.grid widths freed.threshold.val).decode 0)
    for lane in List.finRange 2 do
      for row in List.range 7 do
        let p := Glider.marker 3 lane.val row
        unless freed.cellAt 3 p == expected p do
          throw (IO.userError "the retired constraint changed the interpretation of a marker")
    unless freed.cellAt 3 (Glider.marker 3 0 3) && !freed.cellAt 3 (Glider.marker 3 1 3) do
      throw (IO.userError "the new maximizing witness should violate the retired forward implication")
  let span := 2^128
  let some big := prepareRepeated [] prizes [⟨backward,span⟩,⟨forward,2⟩]
    | throw (IO.userError "large retirement fixture was rejected")
  let some first := big.retire span | throw (IO.userError "lost the first large ordinal")
  let some last := first.retire (span+1) | throw (IO.userError "lost the second large ordinal")
  unless big.value == 1 && first.value == 1 && last.value == 2 && (last.retire span).isNone &&
      (last.seamArcAt (span-1)).map (·.capacity) == some 3 && (last.seamArcAt span).map (·.capacity) == some 0 do
    throw (IO.userError "a 128-bit retirement changed a neighboring occurrence or the optimum")
  IO.println "Retiring one of two forward seams kept value 1. Retiring the last raised it to 2, with all 14 evolved marker checks passing under both rules."
  IO.println "The same two retirements succeeded beyond 2^128 original ordinals without expanding the schedule."

private def retirementIndex : IO Unit := do
  let span : Nat := 2^128
  let some root := prepareRepeated [] prizes [⟨forward,span⟩,⟨backward,2⟩]
    | throw (IO.userError "the indexed history fixture was rejected")
  let ordinals := (List.range 128).flatMap fun i => [i,span-1-i]
  let probes := [0,127,128,span/2,span-129,span-128,span-1,span,span+1,span+2]
  let visits := fun (state : RepeatedSeamCheckpoint ([] : List (Seam widths)) prizes [⟨forward,span⟩,⟨backward,2⟩]) =>
    probes.map (fun i => state.program.source.readVisits (state.baseCount+i))
  let oldVisits := visits root
  let mut branch := root
  for i in ordinals do
    let some next := branch.retire i | throw (IO.userError "a distinct original ordinal was rejected")
    unless visits next == oldVisits && next.program.source.height == root.program.source.height &&
        next.program.retired.size == branch.program.retired.size+1 && next.value == root.value do
      throw (IO.userError "an edit changed the original query paths or stored the wrong retired keys")
    branch := next
  for i in probes do
    let expected := if ordinals.contains i then some 0 else (root.seamArcAt i).map (·.capacity)
    unless (branch.seamArcAt i).map (·.capacity) == expected do
      throw (IO.userError "the overlay changed a live or absent ordinal")
  let some fork := root.retire (span/2) | throw (IO.userError "an independent branch lost a live ordinal")
  unless root.program.retired.size == 0 && branch.program.retired.size == 256 && fork.program.retired.size == 1 &&
      (branch.seamArcAt (span/2)).map (·.capacity) == some 3 && (fork.seamArcAt 0).map (·.capacity) == some 3 &&
      (branch.retire 0).isNone do
    throw (IO.userError "retirement membership leaked across branches")
  IO.println s!"256 retirements over 2^128+2 positions preserved source height {root.program.source.height} and all ten measured path lengths {oldVisits}."

private def manyRuns : IO Unit := do
  let span : Nat := 2^128
  let blocks := 2048
  let runs : List (SeamRun widths) :=
    (List.replicate blocks ()).flatMap fun _ => [⟨forward,span⟩,⟨missing,0⟩,⟨backward,1⟩]
  let some state := prepareRepeated [] prizes runs | throw (IO.userError "the many-run fixture was rejected")
  let pair := fun i => (state.seamArcAt i).map (fun a => (a.tail,a.head,a.capacity))
  let height := state.program.source.height
  let count := blocks*(span+1)
  unless height == 14 && state.count == state.baseCount+count && state.value == 1 && (pair count).isNone do
    throw (IO.userError "the balanced compiler changed the optimum, length or height")
  for b in List.range blocks do
    let start := b*(span+1)
    unless pair start == some (7,8,3) && pair (start+span-1) == some (7,8,3) && pair (start+span) == some (8,7,3) do
      throw (IO.userError "balancing moved an occurrence across a run boundary")
  let some last := state.retire (count-1) | throw (IO.userError "the final occurrence lost its ordinal")
  unless last.program.source.height == height && last.value == 1 &&
      (last.seamArcAt (count-1)).map (·.capacity) == some 0 && (last.seamArcAt (count-2)).map (·.capacity) == some 3 do
    throw (IO.userError "a balanced retirement changed a neighboring run or the tree height")
  IO.println s!"{blocks*2} nonempty runs compiled to height {height}. Checked {blocks*3} ordinal boundaries and the final retirement."

private def liveIntervalsSmall : IO Unit := do
  let count := 7
  let runs : List (SeamRun widths) := [⟨forward,3⟩,⟨missing,0⟩,⟨backward,2⟩,⟨forward,2⟩]
  let some root := prepareRepeated [] prizes runs | throw (IO.userError "the live interval fixture was rejected")
  for bits in List.range (2^count) do
    let retired := (List.range count).filter fun i => bits.testBit i
    let mut state := root
    for i in retired.reverse do
      let some next := state.retire i | throw (IO.userError "the mask dropped an original live ordinal")
      state := next
    for start in List.range (count+2) do
      let expected := ((List.range count).find? (fun i => start ≤ i && !retired.contains i)).map fun first =>
        (first,(retired.find? (fun i => first < i)).getD count)
      unless state.liveSeamInterval start == expected &&
          state.seamLive start == (start < count && !retired.contains start) &&
          state.program.retired.size == retired.length do
        throw (IO.userError "a live interval disagreed with the flat retirement mask")
  IO.println "All 128 retirement subsets of a seven-occurrence schedule matched the flat live-interval reference."

private def liveIntervalsDense : IO Unit := do
  let span : Nat := 2^128
  let count := span+8192
  let some root := prepareRepeated [] prizes [⟨forward,count⟩]
    | throw (IO.userError "the long live interval fixture was rejected")
  let start := span-root.baseCount
  let mut dense := root
  for i in List.range 4096 do
    let some next := dense.retire (start+i) | throw (IO.userError "the dense branch lost an ordinal")
    dense := next
  let mut sparse := root
  for i in List.range 128 do
    let some next := sparse.retire (start+32*i) | throw (IO.userError "the sparse branch lost an ordinal")
    sparse := next
  let denseNodes := dense.program.retired.tree.nodes
  let sparseNodes := sparse.program.retired.tree.nodes
  let visits := dense.program.retired.liveIntervalVisits (dense.baseCount+start+17)
  unless denseNodes == 235 && sparseNodes > denseNodes && visits < 4096 && dense.program.retired.size == 4096 &&
      sparse.program.retired.size == 128 && root.program.retired.tree.nodes == 1 &&
      dense.liveSeamInterval (start-1) == some (start-1,start) &&
      dense.liveSeamInterval (start+17) == some (start+4096,count) &&
      dense.liveSeamInterval (count-1) == some (count-1,count) && (dense.liveSeamInterval count).isNone &&
      sparse.liveSeamInterval start == some (start+1,start+32) &&
      root.liveSeamInterval start == some (start,count) do
    throw (IO.userError "a compressed live interval changed its boundaries or leaked across branches")
  IO.println s!"Near 2^128, 4,096 consecutive retirements used {denseNodes} mask nodes and the interval query visited {visits}. The 128 spaced retirements used {sparseNodes} nodes."

private def batchSmall : IO Unit := do
  let runs : List (SeamRun widths) :=
    [⟨forward,4⟩,⟨missing,0⟩,⟨backward,3⟩,⟨forward,2⟩,⟨forward,3⟩]
  let some root := prepareRepeated [] prizes runs | throw (IO.userError "the small batch fixture was rejected")
  let some partly := root.retire 1 | throw (IO.userError "the preexisting retirement was rejected")
  let mut checked := 0
  let mut accepted := 0
  for (original,already) in [(root,[]),(partly,[1])] do
    for lo in List.range 14 do
      for hi in List.range 14 do
        let interval := (List.range (hi-lo)).map (lo+·)
        let fits := lo < hi && hi ≤ 12 && interval.all (fun i => !already.contains i)
        let batch := original.retireRange lo hi
        unless batch.isSome == fits do
          throw (IO.userError "the batch accepted the wrong live interval")
        if let some result := batch then
          let mut serial := original
          for i in interval do
            let some next := serial.retire i | throw (IO.userError "the sequential reference lost an ordinal")
            serial := next
          unless result.value == serial.value && result.activeSeams.length == serial.activeSeams.length &&
              result.program.retired.size == original.program.retired.size+(hi-lo) do
            throw (IO.userError "batch and serial optima or retirement counts differed")
          for i in List.range 14 do
            let pair := fun a : CVLab.FiniteCapacityFlow.WeightedArc => (a.tail,a.head,a.capacity)
            unless (result.seamArcAt i).map pair == (serial.seamArcAt i).map pair &&
                result.liveSeamInterval i == serial.liveSeamInterval i do
              throw (IO.userError "batch and serial occurrence or interval semantics differed")
          accepted := accepted+1
        checked := checked+1
  IO.println s!"{checked} batch requests matched admission. The {accepted} successful edits matched the sequential solver."

private def batchHuge : IO Unit := do
  let span : Nat := 2^128
  let runs : List (SeamRun widths) := [⟨forward,span/2⟩,⟨missing,0⟩,⟨forward,span/2⟩,⟨backward,2⟩]
  let some root := prepareRepeated [] prizes runs
    | throw (IO.userError "the huge batch fixture was rejected")
  let some partly := root.retireRange 1 (span-1) | throw (IO.userError "a partial huge run could not be retired")
  let some whole := root.retireRange 0 span | throw (IO.userError "the coalesced forward arcs could not be retired")
  let some both := root.retireRange 0 (span+2) | throw (IO.userError "the two-direction batch could not be retired")
  let height := CVLab.NamedBalancedFold.levels root.count
  let calls := CVLab.OrdinalMask.rangeVisits height root.baseCount (root.baseCount+span)
  let nodes := whole.program.retired.tree.nodes
  let capacity (state : RepeatedSeamCheckpoint [] prizes runs) (ordinal : Nat) :=
    (state.seamArcAt ordinal).map (·.capacity)
  let delta (hi : Nat) :=
    (root.seamRangeDelta 0 hi).map (fun arc => (arc.tail,arc.head,arc.capacity))
  unless delta span == [(7,8,3*span)] && delta (span+2) == [(7,8,3*span),(8,7,6)] &&
      root.value == 1 && partly.value == 1 && whole.value == 2 && both.value == 2 &&
      calls ≤ 4*height+1 && nodes < 600 &&
      partly.program.retired.size == span-2 && whole.program.retired.size == span &&
      both.program.retired.size == span+2 && !both.flow.rows.contains 7 8 &&
      whole.program.source.height == root.program.source.height &&
      capacity partly 0 == some 3 && capacity partly 1 == some 0 &&
      capacity partly (span-1) == some 3 && capacity whole (span-1) == some 0 &&
      capacity whole span == some 3 && capacity root (span-1) == some 3 &&
      capacity both span == some 0 && capacity both (span+1) == some 0 &&
      partly.liveSeamInterval 1 == some (span-1,span+2) &&
      whole.liveSeamInterval 0 == some (span,span+2) &&
      (both.liveSeamInterval 0).isNone && (partly.retireRange 0 2).isNone do
    throw (IO.userError "the huge interval changed an unrelated slot, branch, or optimum")
  for rule in [life,highLife] do
    let reference := evolve rule 3 ((IndependentGliderQueries.grid widths whole.threshold.val).decode 0)
    for lane in List.finRange 2 do
      for row in List.range 7 do
        let marker := Glider.marker 3 lane.val row
        unless whole.cellAt 3 marker == reference marker do
          throw (IO.userError "a batch retirement changed the interpretation of a marker")
  IO.println s!"One directed total retired 2^128 occurrences across two leaves and raised the optimum from 1 to 2. Its mask update made {calls} calls and left {nodes} nodes."
  IO.println "Two opposite directed totals retired 2^128+2 occurrences and removed the neighbor pair."

def main : IO Unit := do
  small
  huge
  retirements
  retirementIndex
  manyRuns
  liveIntervalsSmall
  liveIntervalsDense
  batchSmall
  batchHuge

import CVLab.ThresholdFiberReplay

open CVLab CVLab.HighLifeRowBlocks.Clause CVLab.ThresholdSeamClosure
open CVLab.ThresholdSeamClosure.EndpointSignatures (portName denseRoot)
open CVLab.ThresholdSeamClosure.Fiber
open CVLab.IndependentChainConditionalBudget (Layout Port)
open CVLab.IndependentGliderQueries (Thresholds)
open CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private abbrev narrow : Fin 2 → Nat := fun _ => 2

private def edges : List (Seam narrow) :=
  [⟨0,0,1,0⟩,⟨0,0,1,1⟩,⟨0,1,1,0⟩,⟨0,1,1,1⟩,⟨1,0,0,0⟩,
    ⟨1,0,0,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩,⟨0,1,0,0⟩,⟨1,1,1,0⟩]

private def thresholds : List (Thresholds narrow) :=
  (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y => Fin.cases x (fun _ => y)

private def sameCuts {m : Nat} {widths : Fin m → Nat} (a b : Thresholds widths) : Bool :=
  (List.finRange m).all fun i => (a i).val == (b i).val

private def accepted {m : Nat} {widths : Fin m → Nat} (seams : List (Seam widths)) (t : Thresholds widths) : Bool :=
  seams.all fun e => (t e.src).val > e.trigger.val || (t e.dst).val ≤ e.target.val

private def samePlan {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)} (a b : Option (Plan seams)) : Bool :=
  match a,b with
  | none,none => true
  | some a,some b => a.runs == b.runs && sameCuts a.ends.least b.ends.least && sameCuts a.ends.greatest b.ends.greatest
  | _,_ => false

private def tiny : IO Unit := do
  let layout := Layout.build narrow
  let ports := List.finRange layout.size
  let keys := (List.range (2^layout.size)).map fun bits => ports.filter fun p => bits.testBit p.val
  let mut compared := 0
  let mut rejected := 0
  let mut replays := 0
  let mut refined := 0
  for mask in [:2^edges.length] do
    let seams := edges.zipIdx.filterMap fun (arc,i) => if mask.testBit i then some arc else none
    let g := geometry seams
    let root := denseRoot seams layout
    let legal := thresholds.filter (accepted seams)
    for outer in keys do
      for bits in [:2^outer.length] do
        let first := outer.zipIdx.map fun (p,i) => (layout.port p,bits.testBit i)
        let fiber := legal.filter fun t =>
          first.all (fun (p,value) => MarkerInterface.bit t (portName p) == value)
        let compiled := g.compile first
        let split := first.length / 2
        if let some partialPlan := g.compile (first.take split) then
          unless samePlan (partialPlan.refine (first.drop split)) compiled do
            throw (IO.userError s!"incremental and rebuilt plans differed at seams {mask} and response {bits}")
          refined := refined+1
        match compiled, fiber with
        | none, [] => rejected := rejected+1
        | some plan, seed::rest =>
          let key := expand plan.runs
          let low := plan.ends.least
          let high := plan.ends.greatest
          let all := seed::rest
          let acceptsEnd := fun t => all.any (sameCuts t)
          let inside := fun t => (List.finRange 2).all fun i => (low i).val ≤ (t i).val && (t i).val ≤ (high i).val
          let expected := (root.fiberSummary outer (layout.values seed)).freeRepresentatives.length
          unless acceptsEnd low && acceptsEnd high && all.all inside &&
              key.length == expected && count plan.runs == expected &&
              ((List.range expected).all fun i => at? plan.runs i == key[i]?) &&
              (at? plan.runs expected).isNone do
            throw (IO.userError s!"extrema, count or ordinal disagreed at seams {mask} and response {bits}")
          for t in all do
            let some recovered := plan.replay (MarkerInterface.bit t)
              | throw (IO.userError "consistent key was rejected")
            unless sameCuts t recovered do throw (IO.userError "the second batch recovered a different state")
            replays := replays+1
          compared := compared+1
        | _,_ => throw (IO.userError s!"incorrect admission at seams {mask} and response {bits}")
  IO.println s!"Verified {compared} legal fibers, {rejected} rejected transcripts and {replays} exact replays on small seams."
  IO.println s!"Compared {refined} incremental plans or rejections with recompilation of the complete transcript."

private def physical : IO Unit := do
  let seams : List (Seam narrow) := [⟨0,1,1,0⟩,⟨1,0,0,0⟩]
  let g := geometry seams
  let first : List (Port narrow) := [⟨1,1⟩,⟨1,1⟩]
  for rule in [life,highLife] do
    for t in thresholds.filter (accepted seams) do
      let sample := evolvedRead rule 3 t
      let transcript := first.map fun p => (p,sample (portName p))
      let some plan := g.compile transcript | throw (IO.userError "valid repeated physical probes were rejected")
      let some recovered := plan.replay sample | throw (IO.userError "physical replay was rejected")
      unless sameCuts recovered t do throw (IO.userError "physical replay returned the wrong thresholds")
  let probe : Port narrow := ⟨0,0⟩
  unless (g.compile [(probe,true),(probe,false)]).isNone do
    throw (IO.userError "a pair of contradictory answers to the same marker was accepted")
  let some fixed := (geometry ([] : List (Seam narrow))).compile [((⟨0,0⟩ : Port narrow),false)]
    | throw (IO.userError "a legal partial answer was rejected")
  let invalid : MarkerInterface.Name 2 → Bool := fun a => a == (1,0)
  unless (fixed.replay invalid).isNone do
    throw (IO.userError "a second answer that is not monotone on one lane was accepted")
  IO.println "Recovered the legal Life and HighLife patterns from physical generation-three reads and rejected conflicting transcripts."

private abbrev big : Nat := 2^128-1
private abbrev wide : Fin 2 → Nat := fun _ => big
private def left : Port wide := ⟨0,⟨big-2,by decide⟩⟩
private def right : Port wide := ⟨1,⟨1,by decide⟩⟩

private def huge : IO Unit := do
  let seams : List (Seam wide) := [⟨0,left.2,1,right.2⟩]
  let g := geometry seams
  let some large := g.compile [(left,false),(right,false)]
    | throw (IO.userError "wide legal transcript was rejected")
  let total := count large.runs
  unless large.runs.length == 2 && total == 2^128-2 &&
      at? large.runs 0 == some (0,big-1) && at? large.runs 1 == some (1,2) &&
      at? large.runs (total-1) == some (1,big-1) && (at? large.runs total).isNone do
    throw (IO.userError "could not address the large compressed key")
  unless (g.compile [(left,true),(right,false)]).isNone do
    throw (IO.userError "the wide seam allowed an inconsistent transcript")
  let some small := g.compile [(left,false),(right,true)]
    | throw (IO.userError "wide small-fiber transcript was rejected")
  let t : Thresholds wide := Fin.cases ⟨big,by decide⟩ (fun _ => ⟨0,Nat.zero_lt_succ _⟩)
  let time := 2^128+3
  let byTime := IndependentGliderQueries.read wide t time
  let sample (name : MarkerInterface.Name 2) := byTime (Glider.marker time name.1.val name.2)
  let some recovered := small.replay sample | throw (IO.userError "wide far-clock reads did not replay")
  unless count small.runs == 2 && sameCuts recovered t do
    throw (IO.userError "wide far-clock replay returned an incorrect result")
  IO.println s!"Two runs represent {total} probe addresses. Another fiber of the same geometry replayed two reads at time {time}."

def main : IO Unit := do
  tiny
  physical
  huge

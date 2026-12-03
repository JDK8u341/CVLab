import CVLab.IndependentChainBatchRead
import CVLab.HighLifeConditionalWitnessMemo
import CVLab.CoupledChainConditionalBudget

open CVLab CVLab.HighLifeRowBlocks.Clause CVLab.IndependentChainConditionalBudget
open IndependentGliderQueries (Thresholds)
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

private def widths3 (a b c : Nat) (i : Fin 3) : Nat :=
  if i.val == 0 then a else if i.val == 1 then b else c

private def thresholds (widths : Fin 3 → Nat) : List (Thresholds widths) :=
  (List.finRange (widths 0+1)).flatMap fun a =>
    (List.finRange (widths 1+1)).flatMap fun b =>
      (List.finRange (widths 2+1)).map fun c =>
        Fin.cases a (Fin.cases b (Fin.cases c (fun i => Fin.elim0 i)))

private def exhaustiveAllocations : IO Unit := do
  let mut cases := 0
  for a in List.range 5 do
    for b in List.range 5 do
      for c in List.range 5 do
        let widths := widths3 a b c
        for first in List.range (a+b+c+2) do
          let reference := (List.range (first+1)).foldl (fun best p =>
            (List.range (first-p+1)).foldl (fun best q =>
              min best (a/(p+1)+b/(q+1)+c/(first-p-q+1))) best) (a+b+c)
          let answer := allocate widths first
          unless answer.cost == reference && total answer.counts ≤ first &&
              total (fun i => laneBudget (widths i) (answer.counts i)) == answer.cost do
            throw (IO.userError s!"different allocation at widths {a}, {b}, {c} with budget {first}")
          cases := cases+1
  IO.println s!"Compared {cases} budget cases against all feasible distributions on three small lanes."

private def exhaustiveFibers (widths : Fin 3 → Nat) : IO Unit := do
  let layout := Layout.build widths
  let ports := List.finRange layout.size
  let settings := thresholds widths
  let mut best := Array.replicate (layout.size+1) layout.size
  let mut fibers := 0
  for mask in List.range (2^layout.size) do
    let outer := ports.filter fun i => mask.testBit i.val
    let named := outer.map layout.port
    let mut worst := 0
    for t in settings do
      let here := outer.map (layout.values t)
      let fiber := settings.filter fun w => outer.map (layout.values w) == here
      let varying := ports.filter fun i => fiber.any (fun w => layout.values w i != layout.values t i)
      unless widthSum named t == varying.length do throw (IO.userError "the interval sum miscounted a fiber")
      worst := max worst varying.length
      fibers := fibers+1
    for first in List.range' outer.length (layout.size+1-outer.length) do
      best := best.modify first (min worst)
  for first in List.range (layout.size+1) do
    unless (allocate widths first).cost == best[first]! do
      throw (IO.userError "allocation disagreed with the exhaustive first-batch reference")
  IO.println s!"Compared {fibers} finite fibers on {layout.size} named ports against explicit threshold sets."

private def compiled : IO Unit := do
  let widths := widths3 2 5 0
  let layout := Layout.build widths
  let root := layout.root
  let plan := layout.plan
  let budget := allocate widths 2
  let chosen := (balancedKey widths budget.counts).map fun p => (p.1,p.2.val)
  let ports := List.finRange layout.size
  let outer := ports.filter fun i => chosen.contains (layout.name i)
  let mut state := ConditionalWitnessMemo.prepare root plan outer
  let mut worst := 0
  let clock := 10^80+3
  for t in thresholds widths do
    let vals := layout.values t
    let legal : root.Accepts vals := (layout.root_exact _).mpr ⟨t,rfl⟩
    let run := state.read vals legal
    let interval := widthSum (outer.map layout.port) t
    unless run.inner.values == ports.map vals && run.inner.cache.key.length == interval &&
        run.inner.cache.key.length ≤ budget.cost && run.inner.rows == interval do
      throw (IO.userError "the actual memo disagreed with the independent coordinate budget")
    for rule in [life,highLife] do
      let initial := (IndependentGliderQueries.grid widths t).decode 0
      let stepped := evolve rule 3 initial
      let first := readFirst (outer.map layout.port) (markAt 3 stepped)
      let recovered := first.readSecond (markAt 3 stepped)
      unless first.key.length == interval && (List.finRange 3).all
          (fun i => recovered.get i == (t i).val) do
        throw (IO.userError "two-batch recovery on the physical sampler disagreed")
      for j in ports do
        let p := layout.port j
        let atTime := Glider.marker 3 p.1.val p.2.val
        let far := Glider.marker clock p.1.val p.2.val
        unless stepped atTime == vals j && IndependentGliderQueries.read widths t clock far == vals j do
          throw (IO.userError "physical marker and named port differ")
    worst := max worst run.inner.cache.key.length
    state := run.state
  for t in thresholds widths do
    let vals := layout.values t
    let legal : root.Accepts vals := (layout.root_exact _).mpr ⟨t,rfl⟩
    let run := state.read vals legal
    unless run.inner.hit && run.compilations == 0 && run.inner.rows == 0 do
      throw (IO.userError "a visited fiber did not hit on its cached inner key")
  unless worst == budget.cost do throw (IO.userError "the reference did not attain the budget")
  IO.println s!"Compiled 18 threshold vectors through the persistent cache. Worst read counts were {outer.length} and {worst}."
  IO.println "Life and HighLife agreed on all marker reads at step 3, and the direct reader gave the same values at a far clock."

private def wide : IO Unit := do
  let n := 2^128-1
  let widths := widths3 n n 0
  let result := allocate widths 2
  let outer := balancedKey widths result.counts
  let zeros : Thresholds widths := fun _ => 0
  unless result.cost == 2^128-2 && outer.length == 2 && widthSum outer zeros == result.cost do
    throw (IO.userError "wide endpoint budgeting disagreed with the exact value")
  let full := allocate (widths3 2 5 0) (10^70)
  unless full.cost == 0 && total full.counts == 7 do
    throw (IO.userError "an excessive allowance constructed the wrong plan")
  IO.println "On two 128-bit threshold domains, the allocator and endpoint check used two first-batch markers."

private def aligned : IO Unit := do
  let n := 15
  let widths := CoupledChainConditionalBudget.widths n
  let layout := Layout.build widths
  let root := CoupledChainConditionalBudget.root layout
  let plan := CoupledChainConditionalBudget.plan layout
  let markers := (Chain.balancedMarkers n 3 3).map Fin.val
  let ports := List.finRange layout.size
  let outer := ports.filter fun i => (layout.name i).1 == 0 && markers.contains (layout.name i).2
  let mut state := ConditionalWitnessMemo.prepare root plan outer
  let mut worst := 0
  for t in List.finRange (n+1) do
    let vals := CoupledChainConditionalBudget.values layout t
    let legal : root.Accepts vals := (CoupledChainConditionalBudget.root_exact _ _).mpr ⟨t,rfl⟩
    let run := state.read vals legal
    unless run.inner.values == ports.map vals && run.inner.cache.key.length == 3 do
      throw (IO.userError "synchronized lanes failed to share the conditional key")
    worst := max worst run.inner.cache.key.length
    state := run.state
  let independent := allocate widths 3
  let disagrees : Thresholds widths := fun i => if i == 0 then 0 else 1
  unless outer.length == 3 && independent.cost == 12 && worst == 3 && !root.check (layout.values disagrees) do
    throw (IO.userError "the paired-lane comparison disagreed with its budget or admissions")
  IO.println s!"At the same first budget {outer.length}, independent lanes need {independent.cost} more probes and synchronized lanes need {worst}."

def main : IO Unit := do
  exhaustiveAllocations
  exhaustiveFibers (widths3 2 2 2)
  exhaustiveFibers (widths3 1 2 3)
  exhaustiveFibers (widths3 0 3 2)
  exhaustiveFibers (widths3 0 0 0)
  compiled
  wide
  aligned

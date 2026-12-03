import CVLab.HighLifeChainConditionalBudget
import CVLab.HighLifeConditionalWitnessMemo

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause CVLab.HighLifeRowBlocks.Clause.Chain

private def inspect (n p b expectedGroups : Nat) : IO Unit := do
  let root := summarizeLocal (clauses n) id
  let plan := allMarkersPlan n
  let outer := balancedMarkers n p b
  let mut state := ConditionalWitnessMemo.prepare root plan outer
  let mut groups := 0
  let mut worstBatch := 0
  let mut worstAdaptive := 0
  for t in List.finRange (n+1) do
    let legal : root.Accepts (bits t) := (summary_thresholds _).mpr ⟨t,rfl⟩
    let run := state.read (bits t) legal
    let (low, high) := markerBounds outer t
    let adaptive := locateBy n (fun i => decide (t.val ≤ i))
    unless run.inner.values == (List.finRange n).map (bits t) && adaptive.index == t.val &&
        !run.inner.hit && outer.length ≤ p &&
        run.inner.cache.key.length == high-low && run.inner.cache.key.length ≤ b do
      throw (IO.userError s!"disagreement at threshold {t}, width {n}")
    state := run.state
    groups := groups+run.compilations
    worstBatch := max worstBatch (outer.length+run.inner.cache.key.length)
    worstAdaptive := max worstAdaptive adaptive.comparisons
  for t in List.finRange (n+1) do
    let legal : root.Accepts (bits t) := (summary_thresholds _).mpr ⟨t,rfl⟩
    let run := state.read (bits t) legal
    unless run.inner.hit && run.compilations == 0 && run.outerNodes == 0 && run.inner.nodes == 0 &&
        run.inner.values == (List.finRange n).map (bits t) do
      throw (IO.userError s!"warm plan changed its readout at threshold {t}")
  unless plan.key.length == n && groups == expectedGroups do
    throw (IO.userError "unexpected primary key or number of visited groups")
  IO.println s!"{n} markers, {groups} fibers. Worst coordinate reads: fixed {plan.key.length}, two batches {worstBatch}, adaptive {worstAdaptive}."

def main : IO Unit := do
  inspect 0 0 0 1
  inspect 15 3 3 4
  inspect 63 7 7 8
  inspect 16 4 3 5

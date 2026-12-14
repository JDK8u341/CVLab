import CVLab.PlanarIndexRepair
import Lean

open CVLab CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual CVLab.PlanarResidual.SparseTile Lean Elab Command

/-! Axiom audit for all CVLab.PlanarIndex + CVLab.PlanarResidual theorems,
    plus live executable benchmarks of:
    1. Exact collisionProbes for Life and HighLife (on = false / true).
    2. Half-plane collar stitching (`SparseTile.stitchHalfPlane`) on both
       quiet non-crossing seams (0 probes) and active cross-seam collisions.
    3. Sparse superposition (`SparseTile.compose`) on both separated flights
       (0 overlap, 0 probes) and active 26-tick collision repair.
    Output is piped to `experiments/planar_residual.py` for independent infinite-plane audit. -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab.PlanarResidual).isPrefixOf userName || (`CVLab.PlanarIndex).isPrefixOf userName then
      if let .axiomInfo premise := info then
        unless premise.isUnsafe && Compiler.isEagerLambdaLiftingName name do
          throwError "Unexpected axiom {name}"
      if let .thmInfo _ := info then
        let (_, next) := ((CollectAxioms.collect name).run environment).run shared
        for i in [shared.axioms.size:next.axioms.size] do
          let axiomName := next.axioms[i]!
          unless allowed.contains axiomName do
            throwError "Theorem {name} depends on unexpected axiom {axiomName}"
        shared := next
        checked := checked + 1
  if checked < 60 then
    throwError "Expected at least 60 PlanarIndex/PlanarResidual theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarIndex + CVLab.PlanarResidual theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

/-- Exact 1-step sparse evolution of a finite live set using expand 1. -/
private def stepSparse (r : Rule) (s : Mask) : Mask :=
  let cfg : Config := fun p => s.contains p
  maskFilter (expand 1 s) fun p => step r cfg p

/-- Precompute an exact trace array of length `steps + 1` for a finite seed. -/
private def exactHistory (high : Bool) (seed : List Point) (steps : Nat) : Array Mask := Id.run do
  let r := rasterRule high
  let mut cur : Mask := Std.TreeSet.ofList seed
  let mut arr : Array Mask := Array.mkEmpty (steps + 1)
  arr := arr.push cur
  for _ in [0:steps] do
    cur := stepSparse r cur
    arr := arr.push cur
  return arr

/-- Execute `unitLocalTile` sparse residual repair over 26 ticks and return
    (initialDefects, totalProbes, peakResidual, finalResidual, finalLivePoints). -/
private def runUnitLocal (high on : Bool) : IO (Nat × Nat × Nat × Nat × List Point) := do
  let m := unitMesh (rasterRule high)
  let t := unitLocalTile high on
  let d0 := t.defects 0
  let mut diff : Mask := maskEmpty
  let mut probes := 0
  let mut peak := 0
  for n in [0:26] do
    let stepP := (expand 1 diff).size
    probes := probes + stepP
    diff := repair m t.trace n (t.defects n) diff
    if diff.size > peak then peak := diff.size
  let finalLive := collisionBoxMask.toList.filter fun p =>
    applyBits (CVLab.layer t.trace 26) diff p
  return (d0.size, probes, peak, diff.size, finalLive)

/-- Execute half-plane collar stitching (`halfPlanePorts` + `repair`) on two
    individually exact histories `histA` (left) and `histB` (right). -/
private def runHalfPlaneStitch (label : String) (high : Bool)
    (histA histB : Array Mask) (cut : Int) (steps : Nat) : IO Unit := do
  let m := unitMesh (rasterRule high)
  let suppA (n : Nat) : Mask := if h : n < histA.size then histA[n] else maskEmpty
  let suppB (n : Nat) : Mask := if h : n < histB.size then histB[n] else maskEmpty
  let traceA : Trace := fun (n,p) => (suppA n).contains p
  let traceB : Trace := fun (n,p) => (suppB n).contains p
  let stitched : Trace := fun z => if inLeft cut z then traceA z else traceB z
  let mut diff : Mask := maskEmpty
  let mut totalPortCount := 0
  let mut totalDefCount := 0
  let mut totalProbeCount := 0
  for n in [0:steps] do
    let mis := SparseTile.mismatchMask traceA traceB (suppA n) (suppB n) n
    let ports := SparseTile.halfPlanePorts 1 cut n mis
    let defs := refresh maskEmpty ports (defect m stitched n)
    totalPortCount := totalPortCount + ports.size
    totalDefCount := totalDefCount + defs.size
    totalProbeCount := totalProbeCount + (expand 1 diff).size
    diff := repair m stitched n defs diff
  let initBox := (maskUnion (maskFilter (suppA 0) fun p => inLeft cut (0,p))
    (maskFilter (suppB 0) fun p => !inLeft cut (0,p))).toList
  let finalBase := maskUnion (maskFilter (suppA steps) fun p => inLeft cut (steps,p))
    (maskFilter (suppB steps) fun p => !inLeft cut (steps,p))
  let finalCand := maskUnion finalBase diff
  let finalLive := finalCand.toList.filter fun p => applyBits (CVLab.layer stitched steps) diff p
  let ruleFlag := if high then 1 else 0
  IO.println s!"stitch {label} {ruleFlag} {steps} {totalPortCount} {totalDefCount} {totalProbeCount} {diff.size} | {fmtPoints initBox} | {fmtPoints finalLive}"

/-- Execute sparse superposition (`overlap` + `repair`) on two individually
    exact histories `histA` and `histB` without any geometric cut. -/
private def runSuperpose (label : String) (high : Bool)
    (histA histB : Array Mask) (steps : Nat) : IO Unit := do
  let m := unitMesh (rasterRule high)
  let suppA (n : Nat) : Mask := if h : n < histA.size then histA[n] else maskEmpty
  let suppB (n : Nat) : Mask := if h : n < histB.size then histB[n] else maskEmpty
  let traceA : Trace := fun (n,p) => (suppA n).contains p
  let traceB : Trace := fun (n,p) => (suppB n).contains p
  let merged : Trace := SparseTile.mergeTrace traceA traceB
  let mut diff : Mask := maskEmpty
  let mut totalOvCount := 0
  let mut totalDefCount := 0
  let mut totalProbeCount := 0
  for n in [0:steps] do
    let ov := maskInter (expand 1 (suppA n)) (expand 1 (suppB n))
    let defs := refresh maskEmpty ov (defect m merged n)
    totalOvCount := totalOvCount + ov.size
    totalDefCount := totalDefCount + defs.size
    totalProbeCount := totalProbeCount + (expand 1 diff).size
    diff := repair m merged n defs diff
  let initBox := (maskUnion (suppA 0) (suppB 0)).toList
  let finalCand := maskUnion (maskUnion (suppA steps) (suppB steps)) diff
  let finalLive := finalCand.toList.filter fun p => applyBits (CVLab.layer merged steps) diff p
  let ruleFlag := if high then 1 else 0
  IO.println s!"compose {label} {ruleFlag} {steps} {totalOvCount} {totalDefCount} {totalProbeCount} {diff.size} | {fmtPoints initBox} | {fmtPoints finalLive}"

def main : IO Unit := do
  -- 1. Exact local collision probe counts for all 4 (rule, on) cases.
  for high in [false, true] do
    for on in [false, true] do
      let (d0, probes, peak, finalDiff, finalLive) ← runUnitLocal high on
      unless finalDiff == 0 do
        throw (IO.userError s!"Residual failed to re-synchronize: high={high} on={on} finalDiff={finalDiff}")
      unless probes ≤ 25 * 345 do
        throw (IO.userError s!"Probe bound violated: probes={probes}")
      let ruleFlag := if high then 1 else 0
      let onFlag := if on then 1 else 0
      IO.println s!"collision {ruleFlag} {onFlag} {d0} {probes} {peak} {finalDiff} | {fmtPoints (tile high on)} | {fmtPoints finalLive}"

  -- 2. Half-plane collar stitching & sparse superposition on quiet vs colliding tiles.
  for high in [false, true] do
    let farLeft := exactHistory high ((data high).map fun p => add p (-24, 0)) 8
    let farRight := exactHistory high ((clock high).map fun p => add p (16, 0)) 8
    runHalfPlaneStitch "quiet_seam" high farLeft farRight 0 8
    runSuperpose "quiet_superpose" high farLeft farRight 8

    -- Active cross-seam collision: exact left packet + exact right (latch ++ clock) over 26 ticks.
    let crossLeft := exactHistory high (data high) 26
    let crossRight := exactHistory high (latch high ++ clock high) 26
    runHalfPlaneStitch "active_seam" high crossLeft crossRight 0 26
    runSuperpose "active_superpose" high crossLeft crossRight 26

  -- 3. Huge-horizon witness check: verify adaptive mesh times for k = 10^100, extra = 10^100.
  let huge : Nat := 10^100
  let mHuge := indexMesh false huge huge
  unless mHuge.time 1 == 48 * huge && mHuge.time 27 == 48 * huge + 26 &&
      mHuge.time 28 == 48 * huge + 26 + huge do
    throw (IO.userError "Huge-horizon adaptive mesh time mismatch")
  IO.println "residual_checked"

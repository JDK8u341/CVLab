import CVLab.PlanarAsync
import Lean

open CVLab CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual CVLab.PlanarSchedule Lean Elab Command

/-! Axiom audit for all `CVLab.PlanarSchedule` theorems (including Round 4
    `PlanarDynamic` and `PlanarAsync`), plus zero-template live benchmarks of:
    1. Mixed-period zoo (Life: Pulsar P=3, Pentadecathlon P=15, Toad P=2,
       Beacon P=2, MWSS P=4, HWSS P=4; HighLife: Toad, Beacon, MWSS, HWSS)
       at non-mod-4 `T = 97` and `T = 10^50 + 7` (0 evolve probes!).
    2. Raw 7-cell Life Pi-heptomino (previously unsettleable in Round 3 due to
       its two 6-cell half-traffic-lights) and HighLife Pi-heptomino at
       `T = 203` and `T = 10^50 + 203`.
    3. Raw 10-cell 2-glider honeyfarm collision at `T = 123` and `T = 10^50 + 123`:
       Life certifies the 24-cell tight-box honeyfarm as a single P=1 carrier
       via composite-bounce fallback; HighLife annihilates cleanly to 0 cells.
    4. Raw 7-cell Herschel methuselah (Life & HighLife) at non-mod-4 `T = 163`
       and `T = 10^50 + 163`.
    5. Recursive asynchronous 3-source divide-and-conquer (Pi-heptomino at
       `(-300,0)`, Herschel at `(+300,0)`, 2-glider kickback at `(0,+500)`) in
       both Life and HighLife at `T = 213` and `T = 10^50 + 213`.
    Output is piped to `experiments/planar_async.py` for independent audit. -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checked := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    if (`CVLab.PlanarSchedule).isPrefixOf userName then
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
  if checked < 1000 then
    throwError "Expected at least 1000 CVLab.PlanarSchedule theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarSchedule theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

private def shiftPts (d : Point) (ps : List Point) : List Point :=
  ps.map fun p => add p d

private def toadSeed : List Point :=
  [(1,0),(2,0),(3,0),(0,1),(1,1),(2,1)]

private def beaconSeed : List Point :=
  [(0,0),(1,0),(0,1),(3,2),(2,3),(3,3)]

private def pulsarSeed : List Point :=
  let q : List Point := [(2,1),(3,1),(4,1),(1,2),(1,3),(1,4),(6,2),(6,3),(6,4),(2,6),(3,6),(4,6)]
  [-1, 1].flatMap fun s1 => [-1, 1].flatMap fun s2 => q.map fun p => (s1 * p.1, s2 * p.2)

private def pentadecathlonSeed : List Point :=
  [(-1,-1),(-1,0),(-1,1),(0,0),(1,0),(2,-1),(2,0),(2,1),
   (4,-1),(4,0),(4,1),(5,-1),(5,0),(5,1),(7,-1),(7,0),(7,1),
   (8,0),(9,0),(10,-1),(10,0),(10,1)]

private def mwssSeed : List Point :=
  [(2,0),(0,1),(4,1),(5,2),(0,3),(5,3),(1,4),(2,4),(3,4),(4,4),(5,4)]

private def hwssSeed : List Point :=
  [(2,0),(3,0),(0,1),(5,1),(6,2),(0,3),(6,3),(1,4),(2,4),(3,4),(4,4),(5,4),(6,4)]

private def piHeptomino : List Point :=
  [(0,0),(1,0),(2,0),(0,1),(2,1),(0,2),(2,2)]

private def herschelSeed : List Point :=
  [(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3)]

private def honeyfarmInit : List Point :=
  [(-12,-10),(-11,-12),(-11,-10),(-10,-11),(-10,-10),
   (11,-11),(11,-10),(11,-9),(12,-9),(13,-10)]

private def kickbackNEInit : List Point :=
  [(-6,-10),(-5,-9),(-4,-11),(-4,-10),(-4,-9),
   (10,10),(10,11),(11,10),(11,12),(12,10)]

private def mixedZooLifeMask : Mask :=
  Std.TreeSet.ofList (
    shiftPts (-80, 0) pulsarSeed ++
    shiftPts (80, 0) pentadecathlonSeed ++
    shiftPts (0, -40) toadSeed ++
    shiftPts (0, 40) beaconSeed ++
    shiftPts (120, 0) mwssSeed ++
    shiftPts (120, 30) hwssSeed
  )

private def mixedZooHighMask : Mask :=
  Std.TreeSet.ofList (
    shiftPts (0, -40) toadSeed ++
    shiftPts (0, 40) beaconSeed ++
    shiftPts (120, 0) mwssSeed ++
    shiftPts (120, 30) hwssSeed
  )

private def asyncMultiMask : Mask :=
  Std.TreeSet.ofList (
    shiftPts (-300, 0) piHeptomino ++
    shiftPts (300, 0) herschelSeed ++
    shiftPts (0, 500) kickbackNEInit
  )

private def fmtPeriods {high : Bool} (w : DynWorld high) : String :=
  let ps := (w.carriers.map fun c => c.carrier.period).mergeSort (· ≤ ·)
  if ps.isEmpty then "-" else String.intercalate "," (ps.map toString)

private def emitRun (label : String) (high : Bool) (maxP T : Nat) (m : Mask) : IO Unit := do
  let (wEnd, st) := DynWorld.runMask high maxP T m
  let forever := if wEnd.clusters.isEmpty && (dynAllPairsSafeTicks wEnd.carriers).isNone then 1 else 0
  let ruleFlag := if high then 1 else 0
  IO.println s!"run {label} {ruleFlag} {T} {st.evolveProbes} {st.detectProbes} {st.macroJumps} {st.ticksSkipped} {st.discoveries} {st.asyncSplits} {st.peakClusters} {wEnd.clusters.length} {wEnd.carriers.length} {forever} {fmtPeriods wEnd} | {fmtPoints m.toList} | {fmtPoints wEnd.toMask.toList}"
  (← IO.getStdout).flush

private def emitHuge (label : String) (high : Bool) (maxP T : Nat) (m : Mask) : IO Unit := do
  let (wEnd, st) := DynWorld.runMask high maxP T m
  let forever := if wEnd.clusters.isEmpty && (dynAllPairsSafeTicks wEnd.carriers).isNone then 1 else 0
  let ruleFlag := if high then 1 else 0
  IO.println s!"huge {label} {ruleFlag} {T} {st.evolveProbes} {st.detectProbes} {st.macroJumps} {st.ticksSkipped} {st.discoveries} {st.asyncSplits} {st.peakClusters} {wEnd.clusters.length} {wEnd.carriers.length} {forever} {fmtPeriods wEnd}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let maxP : Nat := 16
  let huge : Nat := 10^50

  -- 1. Mixed-period zero-template zoos at non-mod-4 T = 97 and T = 10^50 + 7.
  emitRun "mixed_zoo_life" false maxP 97 mixedZooLifeMask
  emitRun "mixed_zoo_high" true  maxP 97 mixedZooHighMask

  -- 2. Raw Pi-heptomino (Life & HighLife) at non-mod-4 T = 203.
  let piMask := Std.TreeSet.ofList piHeptomino
  emitRun "pi_life" false maxP 203 piMask
  emitRun "pi_high" true  maxP 203 piMask

  -- 3. Raw 2-glider honeyfarm collision (Life -> 24-cell composite still life; HighLife -> 0 cells).
  let hfMask := Std.TreeSet.ofList honeyfarmInit
  emitRun "honeyfarm_life" false maxP 123 hfMask
  emitRun "honeyfarm_high" true  maxP 123 hfMask

  -- 4. Raw 7-cell Herschel (Life & HighLife) at non-mod-4 T = 163.
  let herMask := Std.TreeSet.ofList herschelSeed
  emitRun "herschel_life" false maxP 163 herMask
  emitRun "herschel_high" true  maxP 163 herMask

  -- 5. Recursive asynchronous 3-source divide-and-conquer (Life & HighLife) at non-mod-4 T = 213.
  emitRun "async_multi_life" false maxP 213 asyncMultiMask
  emitRun "async_multi_high" true  maxP 213 asyncMultiMask

  -- 6. Huge-horizon (10^50 + non-mod-4 offset) zero-template forever-certified runs.
  emitHuge "huge_mixed_zoo_life" false maxP (huge + 7) mixedZooLifeMask
  emitHuge "huge_mixed_zoo_high" true  maxP (huge + 7) mixedZooHighMask
  emitHuge "huge_pi_life"        false maxP (huge + 203) piMask
  emitHuge "huge_pi_high"        true  maxP (huge + 203) piMask
  emitHuge "huge_honeyfarm_life" false maxP (huge + 123) hfMask
  emitHuge "huge_honeyfarm_high" true  maxP (huge + 123) hfMask
  emitHuge "huge_herschel_life"  false maxP (huge + 163) herMask
  emitHuge "huge_herschel_high"  true  maxP (huge + 163) herMask
  emitHuge "huge_async_multi_life" false maxP (huge + 213) asyncMultiMask
  emitHuge "huge_async_multi_high" true  maxP (huge + 213) asyncMultiMask

  IO.println "async_checked"

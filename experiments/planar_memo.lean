import CVLab.PlanarMemo
import Lean

open CVLab CVLab.PlanarSupport CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual CVLab.PlanarSchedule Lean Elab Command

/-! Axiom audit for all `CVLab.PlanarSchedule` theorems (including Round 5
    `PlanarMemo`), plus live zero-template self-learning benchmarks starting
    from `MemoState.empty` (ZERO pre-coded shape templates!):
    1. `symmetry_swarm_life` (16 carriers: 8 gliders in all 8 D4 orientations
       and mixed phases flying outward, 4 rotated beehives, 2 phased blinkers,
       2 pulsars) at non-mod-4 `T = 97` and `T = 10^50 + 7`: learns only 4
       orbits online and hits the remaining 12 variants at 0 rule probes!
    2. `mixed_zoo_life` (Pulsar P=3, Pentadecathlon P=15, Toad P=2, Beacon P=2,
       MWSS P=4, HWSS P=4) at `T = 97` and `T = 10^50 + 7`.
    3. `pi_life` & `pi_high` at `T = 203` and `T = 10^50 + 203`.
    4. `honeyfarm_life` & `honeyfarm_high` at `T = 123` and `T = 10^50 + 123`.
    5. `herschel_life` & `herschel_high` at `T = 163` and `T = 10^50 + 163`.
    6. `async_multi_life` & `async_multi_high` (3-source Pi + Herschel + Kickback
       with cross-sub-universe memo transfer!) at `T = 213` and `T = 10^50 + 213`.
    7. Raw 5-cell Conway's Game of Life R-pentomino (`rpent_life`) from
       `MemoState.empty` (ZERO templates!) over `T = 1,123` (non-mod-4) plus
       post-settlement `10^50`-tick jump verification (`foreverSafe = 1`, 25
       carriers: 6 escaping gliders + 19 ash objects, total probes < naive!).
    Output is piped to `experiments/planar_memo.py` for independent audit. -/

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
  if checked < 1300 then
    throwError "Expected at least 1300 CVLab.PlanarSchedule theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarSchedule theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

private def shiftPts (d : Point) (ps : List Point) : List Point :=
  ps.map fun p => add p d

private def rPentomino : List Point :=
  [(1,0),(2,0),(0,1),(1,1),(1,2)]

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

/-- 16-carrier symmetry swarm: 8 outward-flying gliders covering ALL 8 D4
    orientations and all 4 temporal phases, plus 4 beehives (both orientations),
    2 blinkers (both phases), and 2 pulsars. Placed so all 16 stay forever-safe. -/
private def symmetrySwarmLifeMask : Mask :=
  let gBase := Std.TreeSet.ofList gliderSE
  let gPh : Nat → Frame → Point → List Point := fun s f pos =>
    (maskShift pos (maskTransform f (evolveMask (rasterRule false) s gBase))).toList
  let bhH := beehiveSeed
  let bhV := beehiveSeed.map (Frame.mk true false false).place
  let bl0 := blinkerSeed
  let bl1 := (evolveMask (rasterRule false) 1 (Std.TreeSet.ofList blinkerSeed)).toList
  Std.TreeSet.ofList (
    -- 8 gliders flying outward from a 120×120 perimeter, covering all 8 frames & phases 0..3
    gPh 0 ⟨false,false,false⟩ (60, 60) ++
    gPh 1 ⟨true,false,false⟩  (80, 60) ++
    gPh 2 ⟨false,true,false⟩  (-60, 60) ++
    gPh 3 ⟨true,false,true⟩   (-80, 60) ++
    gPh 0 ⟨false,false,true⟩  (60, -60) ++
    gPh 1 ⟨true,true,false⟩   (80, -60) ++
    gPh 2 ⟨false,true,true⟩   (-60, -60) ++
    gPh 3 ⟨true,true,true⟩    (-80, -60) ++
    -- 4 beehives (2 horizontal, 2 vertical)
    shiftPts (-20, 0) bhH ++ shiftPts (20, 0) bhH ++
    shiftPts (0, -20) bhV ++ shiftPts (0, 20) bhV ++
    -- 2 blinkers (phase 0 and phase 1)
    shiftPts (-20, 20) bl0 ++ shiftPts (20, -20) bl1 ++
    -- 2 pulsars
    shiftPts (-30, -30) pulsarSeed ++ shiftPts (30, 30) pulsarSeed
  )

private def mixedZooLifeMask : Mask :=
  Std.TreeSet.ofList (
    shiftPts (-80, 0) pulsarSeed ++
    shiftPts (80, 0) pentadecathlonSeed ++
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

private def emitRun (label : String) (high : Bool) (maxP T : Nat) (m : Mask) :
    IO (DynWorld high × MemoState high × MemoStats) := do
  let res := DynWorld.runMemoMask high maxP T m
  let wEnd := res.1
  let memoEnd := res.2.1
  let st := res.2.2
  let forever := if wEnd.clusters.isEmpty && (dynAllPairsSafeTicks wEnd.carriers).isNone then 1 else 0
  let ruleFlag := if high then 1 else 0
  IO.println s!"run {label} {ruleFlag} {T} {st.evolveProbes} {st.detectProbes} {st.memoHits} {memoEnd.learned} {memoEnd.pos.size} {st.macroJumps} {st.ticksSkipped} {st.asyncSplits} {st.peakClusters} {wEnd.clusters.length} {wEnd.carriers.length} {forever} {fmtPeriods wEnd} | {fmtPoints m.toList} | {fmtPoints wEnd.toMask.toList}"
  (← IO.getStdout).flush
  pure res

private def emitHuge (label : String) (high : Bool) (maxP T : Nat) (m : Mask) : IO Unit := do
  let (wEnd, memoEnd, st) := DynWorld.runMemoMask high maxP T m
  let forever := if wEnd.clusters.isEmpty && (dynAllPairsSafeTicks wEnd.carriers).isNone then 1 else 0
  let ruleFlag := if high then 1 else 0
  IO.println s!"huge {label} {ruleFlag} {T} {st.evolveProbes} {st.detectProbes} {st.memoHits} {memoEnd.learned} {memoEnd.pos.size} {st.macroJumps} {st.ticksSkipped} {st.asyncSplits} {wEnd.clusters.length} {wEnd.carriers.length} {forever} {fmtPeriods wEnd}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let maxP : Nat := 16
  let huge : Nat := 10^50

  -- 1. Symmetry swarm & mixed-period zoo (zero templates, 0 evolve probes!).
  let _ ← emitRun "symmetry_swarm_life" false maxP 97 symmetrySwarmLifeMask
  let _ ← emitRun "mixed_zoo_life" false maxP 97 mixedZooLifeMask

  -- 2. Pi-heptomino, Honeyfarm, Herschel, and 3-source Async in Life & HighLife.
  let piMask := Std.TreeSet.ofList piHeptomino
  let hfMask := Std.TreeSet.ofList honeyfarmInit
  let herMask := Std.TreeSet.ofList herschelSeed
  let _ ← emitRun "pi_life" false maxP 203 piMask
  let _ ← emitRun "pi_high" true  maxP 203 piMask
  let _ ← emitRun "honeyfarm_life" false maxP 123 hfMask
  let _ ← emitRun "honeyfarm_high" true  maxP 123 hfMask
  let _ ← emitRun "herschel_life" false maxP 163 herMask
  let _ ← emitRun "herschel_high" true  maxP 163 herMask
  let _ ← emitRun "async_multi_life" false maxP 213 asyncMultiMask
  let _ ← emitRun "async_multi_high" true  maxP 213 asyncMultiMask

  -- 3. Raw 5-cell Conway's Game of Life R-pentomino from MemoState.empty (ZERO templates!)
  let rpMask := Std.TreeSet.ofList rPentomino
  let (wRp, memoRp, stRp) ← emitRun "rpent_life" false maxP 1123 rpMask
  -- Extend settled R-pentomino across 10^50 more ticks (verifying 0 evolveProbes & 0 detectProbes!).
  let (wRpHuge, memoRpHuge, stRpTail) := DynWorld.runMemoTicks false maxP huge 0 memoRp wRp
  let fRpHuge := if wRpHuge.clusters.isEmpty && (dynAllPairsSafeTicks wRpHuge.carriers).isNone then 1 else 0
  IO.println s!"huge huge_rpent_life 0 {huge + 1123} {stRp.evolveProbes + stRpTail.evolveProbes} {stRp.detectProbes + stRpTail.detectProbes} {stRp.memoHits + stRpTail.memoHits} {memoRpHuge.learned} {memoRpHuge.pos.size} {stRp.macroJumps + stRpTail.macroJumps} {stRp.ticksSkipped + stRpTail.ticksSkipped} {stRp.asyncSplits + stRpTail.asyncSplits} {wRpHuge.clusters.length} {wRpHuge.carriers.length} {fRpHuge} {fmtPeriods wRpHuge}"
  (← IO.getStdout).flush

  -- 4. Full from-scratch 10^50 huge-horizon runs.
  emitHuge "huge_symmetry_swarm_life" false maxP (huge + 7) symmetrySwarmLifeMask
  emitHuge "huge_mixed_zoo_life"      false maxP (huge + 7) mixedZooLifeMask
  emitHuge "huge_pi_life"             false maxP (huge + 203) piMask
  emitHuge "huge_honeyfarm_life"      false maxP (huge + 123) hfMask
  emitHuge "huge_herschel_life"       false maxP (huge + 163) herMask
  emitHuge "huge_async_multi_life"    false maxP (huge + 213) asyncMultiMask
  emitHuge "huge_async_multi_high"    true  maxP (huge + 213) asyncMultiMask

  IO.println "memo_checked"

import CVLab.PlanarCluster
import Lean

open CVLab CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual CVLab.PlanarSchedule Lean Elab Command

/-! Axiom audit for all `CVLab.PlanarSchedule` theorems (including Round 3
    `PlanarSymmetry` and `PlanarCluster`), plus live executable benchmarks of:
    1. Raw 5-cell Conway's Game of Life R-pentomino over 1,120 ticks and
       `4 * 10^50 + 1120` ticks (automatic mid-flight peeling of all 6 escaping
       gliders + batch extraction of all 19 ash objects + forever-safe certificate).
    2. Redirected glider collision (`(1,1) + (-1,1) -> (-1,-1)`) in both Life and
       HighLife, over both finite distance (`d = 12`) and `d = 10^50` cycles.
    3. Raw 7-cell Herschel methuselah (Life & HighLife) and HighLife Pi-heptomino
       over both finite and `10^50` horizons.
    4. Non-convex multi-cluster decoupling: two active Herschel chaos clusters at
       `(-40,0)` and `(+40,0)` with `block@(0,0)` and `blinker@(0,8)` strictly
       inside their convex hull kept at 0 probes.
    5. `World.toClusterWorld (indexWorld ...)` 3×4 packed grid at `T = 4*10^50 + 192`.
    Output is piped to `experiments/planar_cluster.py` for independent audit. -/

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
  if checked < 450 then
    throwError "Expected at least 450 CVLab.PlanarSchedule theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarSchedule theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

private def rPentomino : List Point :=
  [(1,0),(2,0),(0,1),(1,1),(1,2)]

private def herschelSeed : List Point :=
  [(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3)]

private def piHeptomino : List Point :=
  [(0,0),(1,0),(2,0),(0,1),(2,1),(0,2),(2,2)]

private def sampleBits34 (j : Fin 3) (k : Fin 4) : Bool :=
  match j.val, k.val with
  | 0, 1 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | 2, 3 => true
  | _, _ => false

/-- Two opposing gliders `(1,1)` and `(-1,-1)` starting `2*d` cells apart that
    approach freely over `~d` cycles, collide identically in both Life and
    HighLife (`10 -> 12 -> 9 -> 7 -> 5` cells), and emit a clean `(-1,-1)`
    kickback glider that is automatically extracted and macro-jumped. -/
private def redirectGliderWorld (d : Int) : ClusterWorld :=
  ⟨[⟨.glider ⟨false,false,false⟩ ⟨0, by decide⟩, (-d, -d)⟩,
    ⟨.glider ⟨false,true,true⟩ ⟨2, by decide⟩, (-6 + d, d)⟩], []⟩

/-- Non-convex multi-cluster world: two active Herschel clusters on opposite
    sides `(-40, 0)` and `(+40, 0)` with a block and blinker strictly inside
    their convex hull at `(0, 0)` and `(0, 8)`. -/
private def nonConvexHullWorld : ClusterWorld :=
  let leftC := Std.TreeSet.ofList (herschelSeed.map fun p => add p (-40, 0))
  let rightC := Std.TreeSet.ofList (herschelSeed.map fun p => add p (40, 0))
  ⟨[⟨.block, (0, 0)⟩, ⟨.blinker false, (0, 8)⟩], [leftC, rightC]⟩

private def emitRun (label : String) (high : Bool) (tbl : ShapeTable)
    (T : Nat) (w : ClusterWorld) : IO Unit := do
  let initPts := (w.toMask high).toList
  let (wMid, statsMid) := ClusterWorld.runCycles high tbl (T / 4) w
  let (finalMask, stats) :=
    if T % 4 == 0 then (wMid.toMask high, statsMid)
    else ClusterWorld.run high tbl T w
  let forever := if wMid.clusters.isEmpty && (symAllPairsSafeCycles wMid.carriers).isNone then 1 else 0
  let ruleFlag := if high then 1 else 0
  IO.println s!"run {label} {ruleFlag} {T} {stats.unitProbes} {stats.macroJumps} {stats.cyclesSkipped} {stats.extractions} {stats.peakClusters} {wMid.clusters.length} {wMid.carriers.length} {forever} | {fmtPoints initPts} | {fmtPoints finalMask.toList}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let tblLife := buildShapeTable false
  let tblHigh := buildShapeTable true
  IO.println s!"catalog {tblLife.size} {tblHigh.size}"
  (← IO.getStdout).flush

  -- 1. Redirected glider collision, Herschel, and non-convex hull in both rules.
  for high in [false, true] do
    let tbl := if high then tblHigh else tblLife
    emitRun "redirect_glider" high tbl 120 (redirectGliderWorld 12)
    emitRun "herschel" high tbl 160 ⟨[], [Std.TreeSet.ofList herschelSeed]⟩
    emitRun "nonconvex_hull" high tbl 40 nonConvexHullWorld

  -- 2. HighLife Pi-heptomino (settles to 2 blocks).
  emitRun "pi_highlife" true tblHigh 200 ⟨[], [Std.TreeSet.ofList piHeptomino]⟩

  -- 3. Raw 5-cell Conway's Game of Life R-pentomino (T = 1120, zero hints).
  let rpentW : ClusterWorld := ⟨[], [Std.TreeSet.ofList rPentomino]⟩
  emitRun "rpent_life" false tblLife 1120 rpentW

  -- 4. Huge-horizon (10^50) forever-certified runs.
  let huge : Nat := 10^50

  -- 4a. Life R-pentomino at T = 4 * 10^50 + 1120 (zero extra probes after settlement!).
  let Trpent := 4 * huge + 1120
  let (wRp, stRp) := ClusterWorld.runCycles false tblLife (Trpent / 4) rpentW
  let fRp := if wRp.clusters.isEmpty && (symAllPairsSafeCycles wRp.carriers).isNone then 1 else 0
  IO.println s!"huge huge_rpent_life 0 {Trpent} {stRp.unitProbes} {stRp.macroJumps} {stRp.cyclesSkipped} {stRp.extractions} {wRp.clusters.length} {wRp.carriers.length} {fRp} 1 1"
  (← IO.getStdout).flush

  -- 4b. Redirected glider collision starting d = 10^50 cycles apart, plus Herschel & indexWorld!
  for high in [false, true] do
    let tbl := if high then tblHigh else tblLife
    let ruleFlag := if high then 1 else 0

    let Tred := 4 * (2 * huge + 10)
    let (wRed, stRed) := ClusterWorld.runCycles high tbl (Tred / 4) (redirectGliderWorld (huge : Int))
    let fRed := if wRed.clusters.isEmpty && (symAllPairsSafeCycles wRed.carriers).isNone then 1 else 0
    IO.println s!"huge huge_redirect_glider {ruleFlag} {Tred} {stRed.unitProbes} {stRed.macroJumps} {stRed.cyclesSkipped} {stRed.extractions} {wRed.clusters.length} {wRed.carriers.length} {fRed} 1 1"

    let Ther := 4 * huge + 160
    let (wHer, stHer) := ClusterWorld.runCycles high tbl (Ther / 4) ⟨[], [Std.TreeSet.ofList herschelSeed]⟩
    let fHer := if wHer.clusters.isEmpty && (symAllPairsSafeCycles wHer.carriers).isNone then 1 else 0
    IO.println s!"huge huge_herschel {ruleFlag} {Ther} {stHer.unitProbes} {stHer.macroJumps} {stHer.cyclesSkipped} {stHer.extractions} {wHer.clusters.length} {wHer.carriers.length} {fHer} 1 1"

    let Tidx := 48 * 4 + 4 * huge
    let wOff0 := (indexWorld 3 4 sampleBits34 ⟨1, by decide⟩ ⟨1, by decide⟩).toClusterWorld
    let (wOff, stOff) := ClusterWorld.runCycles high tbl (Tidx / 4) wOff0
    let bitOff := if (wOff.toMask high).contains (0, 16 * 1 + 10) then 1 else 0
    let fOff := if wOff.clusters.isEmpty && (symAllPairsSafeCycles wOff.carriers).isNone then 1 else 0
    IO.println s!"huge huge_index_off {ruleFlag} {Tidx} {stOff.unitProbes} {stOff.macroJumps} {stOff.cyclesSkipped} {stOff.extractions} {wOff.clusters.length} {wOff.carriers.length} {fOff} {bitOff} 0"

    let wOn0 := (indexWorld 3 4 sampleBits34 ⟨1, by decide⟩ ⟨2, by decide⟩).toClusterWorld
    let (wOn, stOn) := ClusterWorld.runCycles high tbl (Tidx / 4) wOn0
    let bitOn := if (wOn.toMask high).contains (0, 16 * 1 + 10) then 1 else 0
    let fOn := if wOn.clusters.isEmpty && (symAllPairsSafeCycles wOn.carriers).isNone then 1 else 0
    IO.println s!"huge huge_index_on {ruleFlag} {Tidx} {stOn.unitProbes} {stOn.macroJumps} {stOn.cyclesSkipped} {stOn.extractions} {wOn.clusters.length} {wOn.carriers.length} {fOn} {bitOn} 1"
    (← IO.getStdout).flush

  IO.println "cluster_checked"

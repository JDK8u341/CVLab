import CVLab.PlanarScheduler
import Lean

open CVLab CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual CVLab.PlanarSchedule Lean Elab Command

/-! Axiom audit for all `CVLab.PlanarSchedule` theorems (`PlanarSupportHorizon`,
    `PlanarEscape`, `PlanarScheduler`), plus live executable benchmarks of:
    1. Directional `maskSafeJump` vs orthogonal Chebyshev (asymptotic 4× gain).
    2. End-to-end adaptive scheduling on `indexWorld` with zero hand-coded
       schedule parameters (both finite horizons and `T = 192 + 4 * 10^50`).
    3. Multi-collision staggered lanes with automatic jump-collide-extract-jump.
    4. Automatic fleeing-carrier extraction from an active chaotic R-pentomino.
    Output is piped to `experiments/planar_scheduler.py` for independent audit. -/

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
  if checked < 40 then
    throwError "Expected at least 40 CVLab.PlanarSchedule theorems, found {checked}"
  logInfo m!"Audited {checked} CVLab.PlanarSchedule theorems."

private def fmtPoints (ps : List Point) : String :=
  String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

private def rPentomino : List Point :=
  [(1,0),(2,0),(0,1),(1,1),(1,2)]

private def sampleBits23 (j : Fin 2) (k : Fin 3) : Bool :=
  match j.val, k.val with
  | 0, 0 => true
  | 0, 2 => true
  | 1, 0 => true
  | 1, 2 => true
  | _, _ => false

private def sampleBits34 (j : Fin 3) (k : Fin 4) : Bool :=
  match j.val, k.val with
  | 0, 1 => true
  | 0, 3 => true
  | 1, 0 => true
  | 1, 2 => true
  | 2, 1 => true
  | 2, 3 => true
  | _, _ => false

private def quietWorld : World :=
  ⟨[⟨.gliderSE, (0, 0)⟩, ⟨.data, (20, -20)⟩, ⟨.clock, (-20, 30)⟩], maskEmpty⟩

private def staggeredWorld : World :=
  ⟨[⟨.latch, (0, 0)⟩, ⟨.clock, (24, 0)⟩, ⟨.data, (-24, 0)⟩,
    ⟨.latch, (0, 16)⟩, ⟨.clock, (72, 16)⟩,
    ⟨.gliderSE, (20, 40)⟩], maskEmpty⟩

private def escapeSoupWorld (high : Bool) : World :=
  let gCells := (Placed.cells high ⟨.gliderSE, (10, 12)⟩).toList
  let dCells := (Placed.cells high ⟨.data, (28, 0)⟩).toList
  ⟨[], Std.TreeSet.ofList (rPentomino ++ gCells ++ dCells)⟩

private def emitRun (label : String) (high : Bool) (T : Nat) (w : World) : IO Unit := do
  let initPts := (w.toMask high).toList
  let (wMid, _) := World.runCycles high (T / 4) w
  let (finalMask, stats) := World.run high T w
  let ruleFlag := if high then 1 else 0
  IO.println s!"run {label} {ruleFlag} {T} {stats.unitProbes} {stats.macroJumps} {stats.cyclesSkipped} {stats.extractions} {wMid.active.size} {wMid.carriers.length} | {fmtPoints initPts} | {fmtPoints finalMask.toList}"

private def emitHorizon (label : String) (dist : Nat) (ptsA ptsB : List Point) : IO Unit := do
  let mA : Mask := Std.TreeSet.ofList ptsA
  let mB : Mask := Std.TreeSet.ofList ptsB
  let dj := maskSafeJump mA mB
  let oj := [(1,0),(-1,0),(0,1),(0,-1)].foldl (fun best d => max best (maskDirHorizon d.1 d.2 mA mB)) 0
  IO.println s!"horizon {label} {dist} {dj} {oj} | {fmtPoints ptsA} | {fmtPoints ptsB}"

def main : IO Unit := do
  -- 1. Directional safe-jump horizons vs orthogonal Chebyshev.
  emitHorizon "diag_8" 8 [(0,0)] [(8,8)]
  emitHorizon "diag_20" 20 [(0,0)] [(20,20)]
  emitHorizon "diag_100" 100 [(0,0)] [(100,100)]
  emitHorizon "knight_8_16" 16 [(0,0)] [(8,16)]

  -- 2. Finite-horizon exact infinite-plane runs (Life & HighLife).
  for high in [false, true] do
    emitRun "quiet_ships" high 80 quietWorld
    emitRun "index_off" high 156 (indexWorld 2 3 sampleBits23 ⟨1, by decide⟩ ⟨1, by decide⟩)
    emitRun "index_on" high 173 (indexWorld 2 3 sampleBits23 ⟨0, by decide⟩ ⟨2, by decide⟩)
    emitRun "staggered_two" high 220 staggeredWorld
    emitRun "escape_rpent" high 40 (escapeSoupWorld high)

  -- 3. Huge-horizon (10^50) end-to-end adaptive runs with zero hand-coded schedule.
  let huge : Nat := 10^50
  for high in [false, true] do
    let ruleFlag := if high then 1 else 0
    -- Quiet world over 4 * 10^50 ticks: 0 unit probes, 1 macro jump.
    let (wQ, stQ) := World.runCycles high huge quietWorld
    IO.println s!"huge huge_quiet {ruleFlag} {4 * huge} {stQ.unitProbes} {stQ.macroJumps} {stQ.cyclesSkipped} {stQ.extractions} 0 0 {wQ.active.size} {wQ.carriers.length}"

    -- Packed 3×4 indexWorld over T = 48*4 + 4*10^50 ticks (bits 1 1 = false, bits 1 2 = true).
    let T := 48 * 4 + 4 * huge
    let wOff0 := indexWorld 3 4 sampleBits34 ⟨1, by decide⟩ ⟨1, by decide⟩
    let (wOff, stOff) := World.runCycles high (T / 4) wOff0
    let bitOff := if (wOff.toMask high).contains (0, 16 * 1 + 10) then 1 else 0
    IO.println s!"huge huge_index_off {ruleFlag} {T} {stOff.unitProbes} {stOff.macroJumps} {stOff.cyclesSkipped} {stOff.extractions} {bitOff} 0 {wOff.active.size} {wOff.carriers.length}"

    let wOn0 := indexWorld 3 4 sampleBits34 ⟨1, by decide⟩ ⟨2, by decide⟩
    let (wOn, stOn) := World.runCycles high (T / 4) wOn0
    let bitOn := if (wOn.toMask high).contains (0, 16 * 1 + 10) then 1 else 0
    IO.println s!"huge huge_index_on {ruleFlag} {T} {stOn.unitProbes} {stOn.macroJumps} {stOn.cyclesSkipped} {stOn.extractions} {bitOn} 1 {wOn.active.size} {wOn.carriers.length}"

  IO.println "scheduler_checked"

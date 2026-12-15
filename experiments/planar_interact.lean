import CVLab.PlanarInteract
import Lean

open CVLab CVLab.PlanarSupport CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual
  CVLab.PlanarSchedule CVLab.PlanarCompose Lean Elab Command

/-! Round 8 axiom audit (`CVLab.PlanarCompose` including `PlanarTimeCone` &
    `PlanarInteract` + `CVLab.PlanarSchedule`) and 9-scenario end-to-end
    executable verification suite for closed interacting composition `C = A ⋈ B`:

    1. Emergent new velocity (`SE ⋈ SW → NW` 90° kickback, Life): whole-plane
       exactness at `t = 0, 13, 26, 83` + deep future `T = 10^50 + 17`.
    2. Rule-dependent emergent fate (`honeyfarmInit`): Life stationary 24-cell
       Honeyfarm vs HighLife 0-cell total annihilation at `t = 0, 35, 120` & `10^50 + 17`.
    3. Delayed `10^50` collision without history re-evolution (`skippedTicks > 3*10^50`,
       tiny `simulatedTicks`), verified at `t = 0`, `t = 10^50`, mid-collision
       `t = 4*10^50 + 13`, post-settlement `4*10^50 + 83`, and `10^51 + 17`.
    4. Cascaded 2-stage emergent re-composition `(A ⋈ B) ⋈ E` (Stage-1 emergent NW
       glider absorbed by Stage-2 Fishhook Eater without re-evolving Stage 1),
       both finite whole-plane (`t = 0, 13, 60, 175, 220`) AND `10^50`-scale Stage 2!
    5. Automatic emergent secondary feedback into own background (`(par E A) ⋈ B`):
       `secondaryFeedbacks ≥ 1`, verified whole-plane at `t = 0, 13, 60, 175, 220` & `10^50 + 17`.
    6. Re-using `A ⋈ B` inside exponential combinators: settled Honeyfarm tiled into
       a `10^15 × 10^15 = 10^30` `array1D × array1D` lattice, verified at copy
       `(314159265358, 271828182845)` at `t = 0`, `t = 35`, and `t = 10^50 + 17`.
    7. Surgical `O(log n)` interaction inside a `10^15`-element `array1D` (`arraySplits ≥ 1`,
       leaving `10^15 - 1` copies unexpanded!), verified at copies `#0`, `#500,000,000,000`
       (`t = 0, 149, 10^50 + 17`), and `#999,999,999,999,999` (`10^50 + 17`).
    8. Unexpanded `2^256` `compileIndexBank 16 16` + `2^40` `binaryDouble` background +
       physical 2-bit interacting `AND` gate (`condBranches = 3`, 256 bank vars untouched!),
       verified across all 4 truth assignments `(0,0),(1,0),(0,1),(1,1)` at `t = 120` and `10^50 + 17`.
    9. Clean structured error diagnostic on non-settling budget (`maxSettleTicks = 5`). -/

run_cmd do
  let environment ← getEnv
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  let mut checkedCompose := 0
  let mut checkedSched := 0
  let mut shared : CollectAxioms.State := {}
  for (name, info) in environment.constants.toList do
    let userName := (privateToUserName? name).getD name
    let isCompose := (`CVLab.PlanarCompose).isPrefixOf userName
    let isSched := (`CVLab.PlanarSchedule).isPrefixOf userName
    if isCompose || isSched then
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
        if isCompose then checkedCompose := checkedCompose + 1
        if isSched then checkedSched := checkedSched + 1
  if checkedCompose < 1400 then
    throwError "Expected at least 1400 CVLab.PlanarCompose theorems, found {checkedCompose}"
  logInfo m!"Audited {checkedCompose} CVLab.PlanarCompose theorems and {checkedSched} CVLab.PlanarSchedule theorems."

private def fmtPoints (ps : List Point) : String :=
  if ps.isEmpty then "-"
  else String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

private def gliderSESeed : List Point :=
  [(0,2),(1,2),(2,2),(2,1),(1,0)]

private def nwSettled26 : List Point :=
  [(5,6),(5,7),(5,8),(6,6),(7,7)]

private def eaterFarSeed : List Point :=
  [(-33,-32),(-33,-31),(-32,-31),(-31,-31),(-31,-29),(-30,-30),(-30,-29)]

private def hfG1Seed : List Point :=
  [(-12,-10),(-11,-12),(-11,-10),(-10,-11),(-10,-10)]

private def hfG2Seed : List Point :=
  [(11,-11),(11,-10),(11,-9),(12,-9),(13,-10)]

private def pulsarSeed : List Point :=
  let q : List Point := [(2,1),(3,1),(4,1),(1,2),(1,3),(1,4),(6,2),(6,3),(6,4),(2,6),(3,6),(4,6)]
  [-1, 1].flatMap fun s1 => [-1, 1].flatMap fun s2 => q.map fun p => (s1 * p.1, s2 * p.2)

private def certifyCarrier (high : Bool) (maxP : Nat) (pts : List Point) :
    IO (DynPlaced (rasterRule high)) := do
  match (detectPlaced high maxP (Std.TreeSet.ofList pts)).1 with
  | some c => return c
  | none => throw (IO.userError "Failed to certify carrier online")

private def requireSome {α : Type} (label : String) : Option α → IO α
  | some a => return a
  | none => throw (IO.userError s!"Unexpected none for {label}")

private def requireBowtie {high : Bool} (label : String) (cfg : BowtieConfig)
    (A B : ValidIExpr high) : IO (ValidIExpr high × BowtieStats) := do
  match bowtie cfg A B with
  | .ok r => return r
  | .error msg => throw (IO.userError s!"bowtie failed for {label}: {msg}")

private def emitStats {high : Bool} (name : String) (C : ValidIExpr high) (st : BowtieStats) : IO Unit := do
  IO.println s!"STATS {name} {C.nodeCount} {st.unexpandedBgNodes} {st.skippedTicks} {st.simulatedTicks} {st.simulatedCells} {st.localRuleProbes} {st.condBranches} {st.arraySplits} {st.secondaryFeedbacks}"
  (← IO.getStdout).flush

/-- Full-plane exact check for finite expressions using `TimeCone.windowAt` (guaranteed unclipped). -/
private def emitFinite {high : Bool} (name : String) (env : Nat → Bool)
    (C : ValidIExpr high) (T : Nat) : IO Unit := do
  let initMask : Mask ← match C.timeCone.windowAt 0 with
    | none => pure maskEmpty
    | some (ix0, iy0, iw, ih) => pure (C.queryWindow env 0 ix0 iy0 iw ih).1
  let (x0, y0, w, h, outMask, visits) ← match C.timeCone.windowAt T with
    | none => pure ((0 : Int), (0 : Int), 1, 1, maskEmpty, 1)
    | some (x0, y0, w, h) =>
      let (m, vis) := C.queryWindow env T x0 y0 w h
      pure (x0, y0, w, h, m, vis)
  let hi := if high then 1 else 0
  IO.println s!"FINITE {name} {hi} {T} {x0} {y0} {w} {h} {C.nodeCount} {visits} {fmtPoints initMask.toList} {fmtPoints outMask.toList}"
  (← IO.getStdout).flush

/-- Local-window exact check against an independent local initial pattern evolved `localT` ticks
    and shifted by `(shiftX, shiftY)`. Ideal for `10^50` delayed collisions, `10^30` lattices,
    and `10^15` surgical arrays! -/
private def emitLocalWin {high : Bool} (name : String) (env : Nat → Bool)
    (C : ValidIExpr high) (T : Nat) (localT : Nat) (shiftX shiftY : Int)
    (x0 y0 : Int) (w h : Nat) (localInit : List Point) : IO Unit := do
  let (outMask, visits) := C.queryWindow env T x0 y0 w h
  let hi := if high then 1 else 0
  IO.println s!"LOCAL_WIN {name} {hi} {localT} {shiftX} {shiftY} {x0} {y0} {w} {h} {C.nodeCount} {visits} {fmtPoints localInit} {fmtPoints outMask.toList}"
  (← IO.getStdout).flush

/-- Deep-future single-carrier check via Python periodicity/velocity verification. -/
private def emitExpCarrier {high : Bool} (name : String) (env : Nat → Bool)
    (C : ValidIExpr high) (T : Nat) (P : Nat) (vx vy : Int) (copyT : Nat)
    (sx sy x0 y0 : Int) (w h : Nat) (seedPts : List Point) : IO Unit := do
  let (outMask, visits) := C.queryWindow env T x0 y0 w h
  let hi := if high then 1 else 0
  IO.println s!"EXP_CARRIER {name} {hi} {P} {vx} {vy} {copyT} {sx} {sy} {x0} {y0} {w} {h} {C.nodeCount} {visits} {fmtPoints seedPts} {fmtPoints outMask.toList}"
  (← IO.getStdout).flush

private def emitErr {high : Bool} (name : String) (cfg : BowtieConfig)
    (A B : ValidIExpr high) : IO Unit := do
  match bowtie cfg A B with
  | .ok _ => IO.println s!"BOWTIE_ERR {name} 0 unexpected_ok"
  | .error msg => IO.println s!"BOWTIE_ERR {name} 1 {msg.replace " " "_"}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let envFalse : Nat → Bool := fun _ => false
  let K : Nat := 10 ^ 50
  let Ki : Int := (K : Int)
  let bigT : Nat := K + 17
  let bigT2 : Nat := 10 ^ 51 + 17

  -- Certify basic carriers online (zero hardcoded templates!)
  let gSE_c ← certifyCarrier false 4 gliderSESeed
  let eater_c ← certifyCarrier false 4 eaterFarSeed
  let hfG1_c ← certifyCarrier false 4 hfG1Seed
  let hfG2_c ← certifyCarrier false 4 hfG2Seed
  let hfG1H_c ← certifyCarrier true 4 hfG1Seed
  let hfG2H_c ← certifyCarrier true 4 hfG2Seed
  let nw26_c ← certifyCarrier false 4 nwSettled26
  let pulsar_c ← certifyCarrier false 4 pulsarSeed

  let flipX : Frame := ⟨false, true, false⟩
  let exprA : ValidIExpr false := ValidIExpr.ofCarrier gSE_c
  let exprB : ValidIExpr false := ValidIExpr.trans (12, 4) (ValidIExpr.advance 1 (ValidIExpr.sym flipX exprA))
  let exprEater : ValidIExpr false := ValidIExpr.ofCarrier eater_c

  -- =========================================================================
  -- Scenario 1: Emergent new velocity (SE ⋈ SW → NW 90° kickback, Life)
  -- =========================================================================
  let (cKick, stKick) ← requireBowtie "kickback_nw" {} exprA exprB
  emitStats "kickback_nw" cKick stKick
  emitFinite "s1_kickback_t0" envFalse cKick 0
  emitFinite "s1_kickback_t13" envFalse cKick 13
  emitFinite "s1_kickback_t26" envFalse cKick 26
  emitFinite "s1_kickback_t83" envFalse cKick 83
  -- At T = 10^50 + 17, emergent NW glider started at nwSettled26 at t = 26:
  -- elapsed since t=26 is bigT - 26; moves (-1,-1) per 4 ticks!
  let dtKick : Nat := bigT - 26
  let qKick : Int := ((dtKick / 4 : Nat) : Int)
  emitExpCarrier "s1_kickback_nw_1e50" envFalse cKick bigT 4 (-1) (-1) dtKick
    0 0 (5 - qKick - 4) (6 - qKick - 4) 12 12 nwSettled26

  -- =========================================================================
  -- Scenario 2: Rule-dependent emergent fate (Life Honeyfarm vs HighLife Annihilation)
  -- =========================================================================
  let exprHf1 : ValidIExpr false := ValidIExpr.ofCarrier hfG1_c
  let exprHf2 : ValidIExpr false := ValidIExpr.ofCarrier hfG2_c
  let (cHfLife, stHfLife) ← requireBowtie "honeyfarm_life" {} exprHf1 exprHf2
  emitStats "honeyfarm_life" cHfLife stHfLife
  emitFinite "s2_hf_life_t0" envFalse cHfLife 0
  emitFinite "s2_hf_life_t35" envFalse cHfLife 35
  emitFinite "s2_hf_life_t120" envFalse cHfLife 120
  emitLocalWin "s2_hf_life_1e50" envFalse cHfLife bigT 120 0 0 (-20) (-10) 45 45 (hfG1Seed ++ hfG2Seed)

  let exprHf1H : ValidIExpr true := ValidIExpr.ofCarrier hfG1H_c
  let exprHf2H : ValidIExpr true := ValidIExpr.ofCarrier hfG2H_c
  let (cHfHigh, stHfHigh) ← requireBowtie "annihilate_highlife" {} exprHf1H exprHf2H
  emitStats "annihilate_highlife" cHfHigh stHfHigh
  emitFinite "s2_hf_high_t0" envFalse cHfHigh 0
  emitFinite "s2_hf_high_t35" envFalse cHfHigh 35
  emitFinite "s2_hf_high_t120" envFalse cHfHigh 120
  emitLocalWin "s2_hf_high_1e50" envFalse cHfHigh bigT 120 0 0 (-20) (-10) 45 45 (hfG1Seed ++ hfG2Seed)

  -- =========================================================================
  -- Scenario 3: Delayed 10^50 collision WITHOUT history re-evolution!
  -- =========================================================================
  let exprAFar : ValidIExpr false := ValidIExpr.trans (-Ki, -Ki) exprA
  let exprBFar : ValidIExpr false := ValidIExpr.trans (Ki, -Ki) exprB
  let (cDelay, stDelay) ← requireBowtie "delayed_1e50_kickback" {} exprAFar exprBFar
  emitStats "delayed_1e50_kickback" cDelay stDelay
  -- Pre-collision t = 0: check A at (-K, -K) and B at (K, -K)
  emitLocalWin "s3_delay_t0_A" envFalse cDelay 0 0 (-Ki) (-Ki) (-Ki - 3) (-Ki - 3) 10 10 gliderSESeed
  -- Mid-approach t = K: A moved (+K/4, +K/4) to (-3K/4, -3K/4)
  let qK : Int := ((K / 4 : Nat) : Int)
  emitExpCarrier "s3_delay_mid_approach" envFalse cDelay K 4 1 1 K
    (-Ki) (-Ki) (-Ki + qK - 3) (-Ki + qK - 3) 10 10 gliderSESeed
  -- Mid-collision transient at t = 4*K + 13 (exact same local collision at origin!)
  let kickInitPts : List Point := (cKick.queryWindow envFalse 0 (-20) (-20) 50 50).1.toList
  emitLocalWin "s3_delay_mid_collision" envFalse cDelay (4 * K + 13) 13 0 0 (-5) (-5) 25 25 kickInitPts
  -- Post-settlement emergent NW glider at t = 4*K + 83
  emitLocalWin "s3_delay_post_83" envFalse cDelay (4 * K + 83) 83 0 0 (-20) (-20) 25 25 kickInitPts
  -- Deep future t = 10^51 + 17: elapsed since settlement (4*K + 26) is 6*K - 9!
  let dtDelayDeep : Nat := bigT2 - (4 * K + 26)
  let qDD : Int := ((dtDelayDeep / 4 : Nat) : Int)
  emitExpCarrier "s3_delay_deep_1e51" envFalse cDelay bigT2 4 (-1) (-1) dtDelayDeep
    0 0 (5 - qDD - 4) (6 - qDD - 4) 12 12 nwSettled26

  -- =========================================================================
  -- Scenario 4: Cascaded 2-stage emergent re-composition `(A ⋈ B) ⋈ E`
  -- =========================================================================
  let (cCasc, stCasc) ← requireBowtie "cascade_stage2_eater" {} cKick exprEater
  emitStats "cascade_stage2_eater" cCasc stCasc
  emitFinite "s4_casc_t0" envFalse cCasc 0
  emitFinite "s4_casc_t13" envFalse cCasc 13
  emitFinite "s4_casc_t60" envFalse cCasc 60
  emitFinite "s4_casc_t161" envFalse cCasc 161
  emitFinite "s4_casc_t220" envFalse cCasc 220
  emitLocalWin "s4_casc_1e50" envFalse cCasc bigT 220 0 0 (-40) (-40) 20 20 (kickInitPts ++ eaterFarSeed)

  -- 10^50-scale 2-stage cascade: Stage-2 Eater placed (-K, -K) away along emergent NW ray!
  let exprEater1e50 : ValidIExpr false := ValidIExpr.trans (-Ki, -Ki) exprEater
  let (cCasc1e50, stCasc1e50) ← requireBowtie "cascade_stage2_1e50" {} cKick exprEater1e50
  emitStats "cascade_stage2_1e50" cCasc1e50 stCasc1e50
  -- Mid-absorption 14-cell transient at t = 4*K + 161 near (-K, -K)!
  emitLocalWin "s4_casc1e50_mid_abs" envFalse cCasc1e50 (4 * K + 161) 135 (-Ki) (-Ki) (-Ki - 40) (-Ki - 40) 22 22 (nwSettled26 ++ eaterFarSeed)
  -- Settled at t = 10^51 + 17 near (-K, -K): Eater intact alone!
  emitLocalWin "s4_casc1e50_settled" envFalse cCasc1e50 bigT2 0 (-Ki) (-Ki) (-Ki - 40) (-Ki - 40) 20 20 eaterFarSeed

  -- =========================================================================
  -- Scenario 5: Emergent secondary feedback into own background `(par E A) ⋈ B`
  -- =========================================================================
  let exprAWithBg ← requireSome "par_eater_A" (ValidIExpr.par? exprEater exprA)
  let (cFb, stFb) ← requireBowtie "secondary_feedback_eater" {} exprAWithBg exprB
  emitStats "secondary_feedback_eater" cFb stFb
  emitFinite "s5_fb_t0" envFalse cFb 0
  emitFinite "s5_fb_t13" envFalse cFb 13
  emitFinite "s5_fb_t60" envFalse cFb 60
  emitFinite "s5_fb_t161" envFalse cFb 161
  emitFinite "s5_fb_t220" envFalse cFb 220
  emitLocalWin "s5_fb_1e50" envFalse cFb bigT 220 0 0 (-40) (-40) 20 20 (kickInitPts ++ eaterFarSeed)

  -- =========================================================================
  -- Scenario 6: Re-using `A ⋈ B` inside exponential combinators (`10^30` Honeyfarm lattice!)
  -- =========================================================================
  let row1e15 ← requireSome "row1e15_hf" (ValidIExpr.array1D? .axX (10 ^ 15) (64, 0) 0 cHfLife)
  let lat1e30 ← requireSome "lat1e30_hf" (ValidIExpr.array1D? .axY (10 ^ 15) (0, 64) 0 row1e15)
  let ix : Int := 314159265358
  let iy : Int := 271828182845
  let sx6 : Int := ix * 64
  let sy6 : Int := iy * 64
  emitLocalWin "s6_lat1e30_t0" envFalse lat1e30 0 0 sx6 sy6 (sx6 - 20) (sy6 - 20) 45 45 (hfG1Seed ++ hfG2Seed)
  emitLocalWin "s6_lat1e30_t35" envFalse lat1e30 35 35 sx6 sy6 (sx6 - 20) (sy6 - 20) 45 45 (hfG1Seed ++ hfG2Seed)
  emitLocalWin "s6_lat1e30_1e50" envFalse lat1e30 bigT 120 sx6 sy6 (sx6 - 20) (sy6 - 20) 45 45 (hfG1Seed ++ hfG2Seed)

  -- =========================================================================
  -- Scenario 7: Surgical O(log n) interaction inside a `10^15`-element `array1D`!
  -- =========================================================================
  let bus1e15 ← requireSome "bus1e15_eater" (ValidIExpr.array1D? .axX (10 ^ 15) (1000, 0) 0 exprEater)
  let midIdx : Int := 500000000000
  let nwAtMid : ValidIExpr false := ValidIExpr.trans (midIdx * 1000, 0) (ValidIExpr.ofCarrier nw26_c)
  let (cSurg, stSurg) ← requireBowtie "surgical_1e15_array" {} bus1e15 nwAtMid
  emitStats "surgical_1e15_array" cSurg stSurg
  -- Copy #0 untouched at T = 10^50 + 17
  emitLocalWin "s7_surg_copy0_1e50" envFalse cSurg bigT 0 0 0 (-40) (-40) 20 20 eaterFarSeed
  -- Copy #500,000,000,000 at T = 0 (Eater + NW glider), T = 135 (14-cell mid-absorption), T = 10^50 + 17 (Eater settled!)
  let sxMid : Int := midIdx * 1000
  emitLocalWin "s7_surg_mid_t0" envFalse cSurg 0 0 sxMid 0 (sxMid - 40) (-40) 55 55 (nwSettled26 ++ eaterFarSeed)
  emitLocalWin "s7_surg_mid_t135" envFalse cSurg 135 135 sxMid 0 (sxMid - 40) (-40) 22 22 (nwSettled26 ++ eaterFarSeed)
  emitLocalWin "s7_surg_mid_1e50" envFalse cSurg bigT 0 sxMid 0 (sxMid - 40) (-40) 20 20 eaterFarSeed
  -- Last copy #(10^15 - 1) untouched at T = 10^50 + 17
  let lastIdx : Int := 999999999999999
  let sxLast : Int := lastIdx * 1000
  emitLocalWin "s7_surg_last_1e50" envFalse cSurg bigT 0 sxLast 0 (sxLast - 40) (-40) 20 20 eaterFarSeed

  -- =========================================================================
  -- Scenario 8: Unexpanded `2^256` memory bank + `2^40` shared DAG background + physical 2-bit AND gate!
  -- =========================================================================
  let bank2p256 : ValidIExpr false := ValidIExpr.trans (0, -2000) (ValidIExpr.ofDAG (compileIndexBank false 16 16))
  let pulsarDag2p40 ← match (Spec.binaryDouble (24, 0) 40 (.carrier pulsar_c) : Spec false).compile with
    | .ok d => pure d
    | .error msg => throw (IO.userError s!"pulsar 2^40 Spec.compile failed: {msg}")
  let huge2p40 : ValidIExpr false := ValidIExpr.trans (0, -5000) (ValidIExpr.ofDAG pulsarDag2p40)
  let gateA ← requireSome "gateA_par" (ValidIExpr.par? bank2p256 (ValidIExpr.gated 256 exprHf1))
  let gateB ← requireSome "gateB_par" (ValidIExpr.par? huge2p40 (ValidIExpr.gated 257 exprHf2))
  let (cGate, stGate) ← requireBowtie "bank2p256_2p40_and_gate" {} gateA gateB
  emitStats "bank2p256_2p40_and_gate" cGate stGate
  let mkEnv (b256 b257 : Bool) : Nat → Bool := fun v =>
    if v == 256 then b256
    else if v == 257 then b257
    else if v < 256 then ((v / 16) + (v % 16)) % 2 == 0
    else false
  -- Verify ALL 4 truth assignments `(v256, v257)` at origin window at T = 120!
  emitLocalWin "s8_gate_00_t120" (mkEnv false false) cGate 120 120 0 0 (-30) (-20) 70 70 []
  emitLocalWin "s8_gate_10_t120" (mkEnv true false) cGate 120 120 0 0 (-30) (-20) 70 70 hfG1Seed
  emitLocalWin "s8_gate_01_t120" (mkEnv false true) cGate 120 120 0 0 (-30) (-20) 70 70 hfG2Seed
  emitLocalWin "s8_gate_11_t120" (mkEnv true true) cGate 120 120 0 0 (-30) (-20) 70 70 (hfG1Seed ++ hfG2Seed)
  -- Verify deep future T = 10^50 + 17:
  -- (a) AND-gate origin honeyfarm on (1,1) vs empty on (1,0)
  emitLocalWin "s8_gate_11_origin_1e50" (mkEnv true true) cGate bigT 120 0 0 (-20) (-10) 45 45 (hfG1Seed ++ hfG2Seed)
  emitLocalWin "s8_gate_10_origin_1e50" (mkEnv true false) cGate bigT 120 0 0 (-20) (-10) 45 45 []
  -- (b) Unexpanded 2^256 bank packet (j=11, k=13, bit=true since (11+13)%2==0) at T = 10^50 + 17
  let q1 : Int := ((bigT / 4 : Nat) : Int)
  let sxBank : Int := -24 * 13
  let syBank : Int := -2000 + 16 * 11
  emitExpCarrier "s8_gate_bank_pkt_1e50" (mkEnv true true) cGate bigT 4 2 0 bigT
    sxBank syBank (sxBank + 2 * q1 - 10) (syBank - 1) 16 9 (PlanarIndex.data false)
  -- (c) Unexpanded 2^40 Pulsar copy #738197504 at T = 10^50 + 17
  let pCopy : Int := 738197504
  let sxP : Int := pCopy * 24
  let syP : Int := -5000
  emitExpCarrier "s8_gate_pulsar_2p40_1e50" (mkEnv true true) cGate bigT 3 0 0 bigT
    sxP syP (sxP - 8) (syP - 8) 17 17 pulsarSeed

  -- =========================================================================
  -- Scenario 9: Clean structured failure diagnostic on tight settle budget
  -- =========================================================================
  emitErr "s9_tight_settle_budget" { maxSettleTicks := 5, settleChunk := 5 } exprA exprB

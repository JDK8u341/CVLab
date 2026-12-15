import CVLab.PlanarSynth
import Lean

open CVLab CVLab.PlanarSupport CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual
  CVLab.PlanarSchedule CVLab.PlanarCompose Lean Elab Command

/-! Round 7b axiom audit (`CVLab.PlanarCompose` including `PlanarSynth` +
    `CVLab.PlanarSchedule`) and end-to-end executable verification suite for
    `compileIndexBank` and the typed compositional synthesis compiler `Spec.compile`:
    1. Exact universally-admitted `compileIndexBank` (1 shared `dataCarrier` leaf):
       - `bank_life_3x4` (12 external vars, 4 diverse bit matrices, whole-plane
         Python `cvlab.life.step` at `T = 53` + deep future `T = 10^50 + 17`),
       - `bank_high_2x5` (HighLife 10 external vars, 2 bit matrices at `T = 77` +
         deep future `T = 10^50 + 23`),
       - `bank_life_16x16` (256 external vars = `2^256` states in 1 shared DAG,
         verified at `T = 10^50 + 17` with `O(log H + log K)` query depth).
    2. Simultaneous multi-lane probed circuits via `Spec.compile` (mixing active
       `Spec.probedLane` `readerReaction` probes AND `Spec.indexBank` in ONE DAG):
       - `mixed_probed_bank_life` & `mixed_probed_bank_high`: verified whole-plane
         mid-collision (`T = 60`), post-settlement (`T = 130`), and at `T = 10^50 + 17`
         (exact readouts `(0, 10) = true`, `(0, 26) = false` + moving bank glider).
    3. Multi-stage `Spec.compile` circuits & exponential factory:
       - `spec_circuit_life` (combining `grid2D`, `bus`, `orient`, `gated`, `choose`
         verified whole-plane on both truth branches at `T = 123`),
       - `spec_factory_2p30_life` (combining `binaryDouble` `2^30` copies + `grid2D`
         + `indexBank 8 8` in one `Spec.compile`, verified at `T = 10^50 + 19`).
    4. Structured error-diagnostic rejections (`Spec.compile = .error msg`). -/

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
  if checkedCompose < 620 then
    throwError "Expected at least 620 CVLab.PlanarCompose theorems, found {checkedCompose}"
  logInfo m!"Audited {checkedCompose} CVLab.PlanarCompose theorems and {checkedSched} CVLab.PlanarSchedule theorems."

private def fmtPoints (ps : List Point) : String :=
  if ps.isEmpty then "-"
  else String.intercalate ";" (ps.map fun p => s!"{p.1},{p.2}")

private def pulsarSeed : List Point :=
  let q : List Point := [(2,1),(3,1),(4,1),(1,2),(1,3),(1,4),(6,2),(6,3),(6,4),(2,6),(3,6),(4,6)]
  [-1, 1].flatMap fun s1 => [-1, 1].flatMap fun s2 => q.map fun p => (s1 * p.1, s2 * p.2)

private def pentadecathlonSeed : List Point :=
  [(-1,-1),(-1,0),(-1,1),(0,0),(1,0),(2,-1),(2,0),(2,1),
   (4,-1),(4,0),(4,1),(5,-1),(5,0),(5,1),(7,-1),(7,0),(7,1),
   (8,0),(9,0),(10,-1),(10,0),(10,1)]

private def honeyfarmInit : List Point :=
  [(-12,-10),(-11,-12),(-11,-10),(-10,-11),(-10,-10),
   (11,-11),(11,-10),(11,-9),(12,-9),(13,-10)]

private def certifyCarrier (high : Bool) (maxP : Nat) (pts : List Point) :
    IO (DynPlaced (rasterRule high)) := do
  match (detectPlaced high maxP (Std.TreeSet.ofList pts)).1 with
  | some c => return c
  | none => throw (IO.userError "Failed to certify carrier online")

private def certifyReaction (label : String) (high : Bool) (maxP N : Nat) (pts : List Point) :
    IO (Reaction high) := do
  let init := Std.TreeSet.ofList pts
  let res := DynWorld.runMemoMask high maxP N init
  if h1 : res.1.clusters.isEmpty = true then
    if h2 : dynAllPairsSafeTicks res.1.carriers = none then
      return Reaction.ofMemoSettledTight high maxP N init (List.isEmpty_iff.mp h1) h2
    else throw (IO.userError s!"Reaction {label} carriers not forever-safe")
  else throw (IO.userError s!"Reaction {label} did not settle by N={N}")

private def requireCompile {high : Bool} (label : String) (s : Spec high) :
    IO (AdmittedDAG high) := do
  match s.compile with
  | .ok A => return A
  | .error msg => throw (IO.userError s!"Spec.compile failed for {label}: {msg}")

private def boxWindow (B : ConeBox) : Int × Int × Nat × Nat :=
  if B.isEmpty then (0, 0, 1, 1)
  else
    let D : Int := (B.denom : Int)
    let xMin : Int := B.loX / D - 1
    let xMax : Int := B.hiX / D + 1
    let yMin : Int := B.loY / D - 1
    let yMax : Int := B.hiY / D + 1
    (xMin, yMin, (xMax - xMin + 1).toNat, (yMax - yMin + 1).toNat)

private def emitFinite {high : Bool} (name : String) (env : Nat → Bool)
    (A : AdmittedDAG high) (T : Nat) : IO Unit := do
  let (ix0, iy0, iw, ih) := boxWindow A.rootBox
  let (initMask, _) := A.queryWindow env 0 ix0 iy0 iw ih
  let Astep := A.stepSymbolic T
  let (x0, y0, w, h) := boxWindow Astep.rootBox
  let (outMask, visits) := Astep.queryWindow env 0 x0 y0 w h
  let cost := Astep.cost
  let hi := if high then 1 else 0
  IO.println s!"FINITE {name} {hi} {T} {x0} {y0} {w} {h} {cost.nodeCount} {cost.varCount} {cost.maxDenominator} {cost.paramBits} {visits} {fmtPoints initMask.toList} {fmtPoints outMask.toList}"
  (← IO.getStdout).flush

private def emitExpCarrier {high : Bool} (name : String) (env : Nat → Bool)
    (A : AdmittedDAG high) (T : Nat) (P : Nat) (vx vy : Int)
    (copyT : Nat) (sx sy x0 y0 : Int) (w h : Nat) (seedPts : List Point) : IO Unit := do
  let Astep := A.stepSymbolic T
  let (outMask, visits) := Astep.queryWindow env 0 x0 y0 w h
  let cost := Astep.cost
  let hi := if high then 1 else 0
  IO.println s!"EXP_CARRIER {name} {hi} {P} {vx} {vy} {copyT} {sx} {sy} {x0} {y0} {w} {h} {cost.nodeCount} {cost.varCount} {cost.maxDenominator} {cost.paramBits} {visits} {fmtPoints seedPts} {fmtPoints outMask.toList}"
  (← IO.getStdout).flush

private def emitReadout {high : Bool} (name : String) (env : Nat → Bool)
    (A : AdmittedDAG high) (T : Nat) (p : Point) (expected : Bool) : IO Unit := do
  let Astep := A.stepSymbolic T
  let (actual, visits) := Astep.queryPoint env 0 p
  let cost := Astep.cost
  let hi := if high then 1 else 0
  let expI := if expected then 1 else 0
  let actI := if actual then 1 else 0
  IO.println s!"READOUT {name} {hi} {T} {p.1} {p.2} {expI} {actI} {cost.nodeCount} {cost.varCount} {visits}"
  (← IO.getStdout).flush

private def emitCompileErr {high : Bool} (name : String) (s : Spec high) : IO Unit := do
  match s.compile with
  | .ok _ => IO.println s!"COMPILE_ERR {name} 0 unexpected_ok"
  | .error msg => IO.println s!"COMPILE_ERR {name} 1 {msg.replace " " "_"}"
  (← IO.getStdout).flush

def main : IO Unit := do
  let envFalse : Nat → Bool := fun _ => false
  let bigT : Nat := 10 ^ 50 + 17
  let bigT2 : Nat := 10 ^ 50 + 23
  let bigT3 : Nat := 10 ^ 50 + 19

  -- 1. Exact universally-admitted compileIndexBank (1 shared dataCarrier leaf)
  let bankLife3x4 := compileIndexBank false 3 4
  let envEmpty3x4 : Nat → Bool := packEnv (fun (_ : Fin 3) (_ : Fin 4) => false)
  let envFull3x4 : Nat → Bool := packEnv (fun (_ : Fin 3) (_ : Fin 4) => true)
  let envChecker3x4 : Nat → Bool := packEnv (fun (j : Fin 3) (k : Fin 4) => (j.val + k.val) % 2 == 0)
  let envDiag3x4 : Nat → Bool := packEnv (fun (j : Fin 3) (k : Fin 4) => j.val == k.val || (j.val == 2 && k.val == 3))
  emitFinite "bank_life_3x4_empty" envEmpty3x4 bankLife3x4 53
  emitFinite "bank_life_3x4_full" envFull3x4 bankLife3x4 53
  emitFinite "bank_life_3x4_checker" envChecker3x4 bankLife3x4 53
  emitFinite "bank_life_3x4_diag" envDiag3x4 bankLife3x4 53

  -- Deep-future T = 10^50 + 17 local window check on packet (j=2, k=3) of bank_life_3x4_diag
  let q1 : Int := ((bigT / 4 : Nat) : Int)
  let sx34 : Int := -24 * 3
  let sy34 : Int := 16 * 2
  emitExpCarrier "bank_life_3x4_exp_1e50" envDiag3x4 bankLife3x4 bigT 4 2 0 bigT
    sx34 sy34 (sx34 + 2 * q1 - 10) (sy34 - 1) 16 9 (PlanarIndex.data false)

  -- HighLife 2x5 memory bank
  let bankHigh2x5 := compileIndexBank true 2 5
  let envHighAlt : Nat → Bool := packEnv (fun (j : Fin 2) (k : Fin 5) => (j.val + k.val) % 2 == 1)
  let envHighFull : Nat → Bool := packEnv (fun (_ : Fin 2) (_ : Fin 5) => true)
  emitFinite "bank_high_2x5_alt" envHighAlt bankHigh2x5 77
  emitFinite "bank_high_2x5_full" envHighFull bankHigh2x5 77
  let q2 : Int := ((bigT2 / 4 : Nat) : Int)
  let sx25 : Int := -24 * 4
  let sy25 : Int := 16 * 1
  emitExpCarrier "bank_high_2x5_exp_1e50" envHighAlt bankHigh2x5 bigT2 4 2 0 bigT2
    sx25 sy25 (sx25 + 2 * q2 - 10) (sy25 - 1) 16 9 (PlanarIndex.data true)

  -- 16x16 Life bank = 256 external variables (2^256 states) in ONE shared 1-leaf AdmittedDAG!
  let bankLife16x16 := compileIndexBank false 16 16
  let env16x16 : Nat → Bool := packEnv (fun (j : Fin 16) (k : Fin 16) => (j.val + k.val) % 2 == 0)
  let sx16 : Int := -24 * 13
  let sy16 : Int := 16 * 11
  emitExpCarrier "bank_life_16x16_2p256_1e50" env16x16 bankLife16x16 bigT 4 2 0 bigT
    sx16 sy16 (sx16 + 2 * q1 - 10) (sy16 - 1) 16 9 (PlanarIndex.data false)

  -- 2. Simultaneous multi-lane probed circuits via Spec.compile
  --    Lane 0: active readerReaction (on=true, k=1, settles at t=74, readout (0,10)=true)
  --    Lane 1 (y+16): active readerReaction (on=false, k=2, settles at t=122, readout (0,26)=false)
  --    Lanes 2-3 (y+32): parameterized 2x3 indexBank (6 external variables)
  let specMixedLife : Spec false := Spec.compose [
    .probedLane true 1,
    .place (0, 16) (.probedLane false 2),
    .place (0, 32) (.indexBank 2 3)
  ]
  let aMixedLife ← requireCompile "mixed_probed_bank_life" specMixedLife
  let envMix : Nat → Bool := packEnv (fun (j : Fin 2) (k : Fin 3) => (j.val == 0 && k.val == 1) || (j.val == 1 && k.val == 2))
  emitFinite "mixed_probed_bank_mid_life" envMix aMixedLife 60
  emitFinite "mixed_probed_bank_set_life" envMix aMixedLife 130
  emitReadout "mixed_life_lane0_1e50" envMix aMixedLife bigT (0, 10) true
  emitReadout "mixed_life_lane1_1e50" envMix aMixedLife bigT (0, 26) false
  let sxM : Int := -24 * 2
  let syM : Int := 32 + 16 * 1
  emitExpCarrier "mixed_life_bank_pkt_1e50" envMix aMixedLife bigT 4 2 0 bigT
    sxM syM (sxM + 2 * q1 - 10) (syM - 1) 16 9 (PlanarIndex.data false)

  -- HighLife simultaneous multi-lane probed circuit
  let specMixedHigh : Spec true := Spec.compose [
    .probedLane true 1,
    .place (0, 16) (.probedLane false 2),
    .place (0, 32) (.indexBank 2 3)
  ]
  let aMixedHigh ← requireCompile "mixed_probed_bank_high" specMixedHigh
  emitFinite "mixed_probed_bank_mid_high" envMix aMixedHigh 60
  emitFinite "mixed_probed_bank_set_high" envMix aMixedHigh 130
  emitReadout "mixed_high_lane0_1e50" envMix aMixedHigh bigT (0, 10) true
  emitReadout "mixed_high_lane1_1e50" envMix aMixedHigh bigT (0, 26) false
  emitExpCarrier "mixed_high_bank_pkt_1e50" envMix aMixedHigh bigT 4 2 0 bigT
    sxM syM (sxM + 2 * q1 - 10) (syM - 1) 16 9 (PlanarIndex.data true)

  -- 3. Multi-stage Spec.compile circuit (grid2D + bus + orient + gated + choose)
  let pulsar ← certifyCarrier false 4 pulsarSeed
  let penta ← certifyCarrier false 16 pentadecathlonSeed
  let glider ← certifyCarrier false 4 gliderSE
  let honeyfarmRx ← certifyReaction "honeyfarm" false 16 100 honeyfarmInit
  let rot90 : Frame := ⟨true, true, false⟩

  let specCircuit : Spec false := Spec.compose [
    .place (-60, 0) (.choose 0 (.orient rot90 (.carrier penta)) (.carrier pulsar)),
    .grid2D .axX 2 (20, 0) 1 .axY 2 (0, 20) 2 (.carrier pulsar),
    .place (0, 50) (.bus .axX 2 (34, 0) 0 (.reaction honeyfarmRx)),
    .place (0, 80) (.gated 1 (.probedLane true 1))
  ]
  let aCircuit ← requireCompile "spec_circuit_life" specCircuit
  let envC0 : Nat → Bool := fun v => v == 0
  let envC1 : Nat → Bool := fun v => v == 1
  emitFinite "spec_circuit_env10_life" envC0 aCircuit 123
  emitFinite "spec_circuit_env01_life" envC1 aCircuit 123

  -- Exponential factory via ONE Spec.compile call:
  -- 2^30 binary-doubled Pulsar bus (y=-200) + 8x8 indexBank (y in [1,117]) + 10^12 x 10^12 Penta lattice (y>=390)!
  let specFactory : Spec false := Spec.compose [
    .place (0, -200) (.binaryDouble (24, 0) 30 (.carrier pulsar)),
    .indexBank 8 8,
    .place (0, 400) (.grid2D .axX (10 ^ 12) (24, 0) 1 .axY (10 ^ 12) (0, 24) 2 (.carrier penta))
  ]
  let aFactory ← requireCompile "spec_factory_2p30_life" specFactory
  -- Verify copy idx = 738197504 of the 2^30 binary-doubled Pulsar bus at T = 10^50 + 19!
  let copyIdx : Int := 738197504
  let sxF : Int := copyIdx * 24
  let syF : Int := -200
  emitExpCarrier "spec_factory_2p30_1e50" envFalse aFactory bigT3 3 0 0 bigT3
    sxF syF (sxF - 8) (syF - 8) 17 17 pulsarSeed

  -- 4. Structured error-diagnostic rejections (Spec.compile = .error msg)
  emitCompileErr "err_overlap_probed" (Spec.par (.probedLane true 1) (.probedLane false 1) : Spec false)
  emitCompileErr "err_tight_bus" (.bus .axX 5 (6, 0) 0 (.carrier pulsar) : Spec false)
  let specHeadon : Spec false := .par
    (.place (-20, -20) (.carrier glider))
    (.place (20, 20) (.orient ⟨false, true, true⟩ (.carrier glider)))
  emitCompileErr "err_headon_carriers" specHeadon

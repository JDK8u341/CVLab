import CVLab.PlanarDAG
import Lean

open CVLab CVLab.PlanarSupport CVLab.PlanarRaster CVLab.PlanarIndex CVLab.PlanarResidual
  CVLab.PlanarSchedule CVLab.PlanarCompose Lean Elab Command

/-! Round 6 axiom audit (`CVLab.PlanarCompose` + `CVLab.PlanarSchedule`) and
    end-to-end executable verification suite for `PlanarExpr` & `PlanarDAG`:
    1. Finite whole-plane tests (cross-verified cell-for-cell against Python
       `cvlab.life.step`):
       - `expr_mixed_lattice_life` (`3×4` phase-staggered mixed-period Pulsar P=3
         + D4-rotated Pentadecathlon P=15 + Blinker P=2 lattice at non-mod-4 `T = 53`),
       - `expr_reaction_grid_life` (`2×3` 2-glider honeyfarm reaction lattice +
         D4-symmetric copy, verified BOTH mid-collision `T = 17` AND post-settlement `T = 123`),
       - `expr_kickback_bus_life` (`1×3` diagonal kickback reaction bus, verified
         BOTH mid-collision `T = 19` AND post-settlement `T = 123`),
       - `expr_herschel_high` (`2×2` HighLife Herschel reaction grid, verified
         BOTH mid-collision `T = 23` AND post-settlement `T = 143`),
       - `expr_param_circuit_life` (shared 4-variable parameterized DAG admitted ONCE
         symbolically, verified across ALL `2^4 = 16` external environments at `T = 123`).
    2. Explicit negative causal admission rejections (`admit = none`):
       - overlapping stationary carriers,
       - converging head-on gliders,
       - `array1D` stride below `minGap`,
       - `array1D` over opposing-velocity sub-expression (`vLo < vHi`).
    3. Exponential-scale benchmarks (`10^30` structures & `2^40` binary-doubling DAG
       at `T = 10^50 + 17`, using `stepSymbolic` + `queryWindow`):
       - `exp_lattice_1e30_life`: `10^15 × 10^15` phase-staggered Pentadecathlon lattice,
       - `exp_reaction_1e30_life`: `10^15 × 10^15` honeyfarm reaction grid,
       - `exp_kickback_1e15_life`: `10^15` diagonal kickback glider bus,
       - `exp_binary_double_2p40_life`: depth-40 binary-doubling shared DAG
         (`82` nodes → `2^40 ≈ 1.1 × 10^12` copies, `O(depth)` node visits). -/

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
  if checkedCompose < 55 then
    throwError "Expected at least 55 CVLab.PlanarCompose theorems, found {checkedCompose}"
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

private def kickbackNEInit : List Point :=
  [(-6,-10),(-5,-9),(-4,-11),(-4,-10),(-4,-9),
   (10,10),(10,11),(11,10),(11,12),(12,10)]

private def herschelSeed : List Point :=
  [(0,0),(0,1),(0,2),(1,1),(2,1),(2,2),(2,3)]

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

private def requireAdmit {high : Bool} (label : String) (dag : PlanarDAG high) :
    IO (AdmittedDAG high) := do
  match dag.admit with
  | some A => return A
  | none => throw (IO.userError s!"Expected DAG {label} to admit, got none")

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

private def emitReject {high : Bool} (name : String) (dag : PlanarDAG high) : IO Unit := do
  let rej := match dag.admit with | none => 1 | some _ => 0
  IO.println s!"REJECT {name} {rej}"

def main : IO Unit := do
  let envFalse : Nat → Bool := fun _ => false

  -- Online zero-template certification of carriers & settled reactions
  let pulsar ← certifyCarrier false 4 pulsarSeed
  let penta ← certifyCarrier false 16 pentadecathlonSeed
  let glider ← certifyCarrier false 4 gliderSE
  let blinker ← certifyCarrier false 4 blinkerSeed

  let honeyfarmRx ← certifyReaction "honeyfarm" false 16 100 honeyfarmInit
  let kickbackRx ← certifyReaction "kickback" false 16 80 kickbackNEInit
  let herschelHighRx ← certifyReaction "herschel_high" true 16 160 herschelSeed

  -- 1. Finite: 3x4 phase-staggered mixed-period lattice (P=3 Pulsar + D4-rotated P=15 Penta + P=2 Blinker)
  let rot90 : Frame := ⟨true, true, false⟩
  let dagMixed : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iPul) := b.addCarrier pulsar
    let (b, iPen0) := b.addCarrier penta
    let (b, iPenR) := b.addSym rot90 iPen0
    let (b, iPen) := b.addTrans (16, 0) iPenR
    let (b, iBli0) := b.addCarrier blinker
    let (b, iBli) := b.addTrans (0, 14) iBli0
    let (b, iU1) := b.addPar iPul iPen
    let (b, iCell) := b.addPar iU1 iBli
    let (b, iRow) := b.addArray1D .axX 4 (36, 0) 1 iCell
    let (b, iGrid) := b.addArray1D .axY 3 (0, 34) 2 iRow
    return b.finish iGrid
  let aMixed ← requireAdmit "mixed_lattice" dagMixed
  emitFinite "expr_mixed_lattice_life" envFalse aMixed 53

  -- 2. Finite: 2x3 honeyfarm reaction lattice + D4-symmetric copy (mid-collision T=17 AND settled T=123!)
  let dagRxGrid : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iHf) := b.addReaction honeyfarmRx
    let (b, iRow) := b.addArray1D .axX 3 (34, 0) 0 iHf
    let (b, iGrid) := b.addArray1D .axY 2 (0, 34) 0 iRow
    let (b, iSym0) := b.addSym ⟨false, true, false⟩ iHf
    let (b, iSym) := b.addTrans (-45, 0) iSym0
    let (b, iAll) := b.addPar iGrid iSym
    return b.finish iAll
  let aRxGrid ← requireAdmit "reaction_grid" dagRxGrid
  emitFinite "expr_rx_grid_mid_life" envFalse aRxGrid 17
  emitFinite "expr_rx_grid_settled_life" envFalse aRxGrid 123

  -- 3. Finite: 1x3 phase-staggered diagonal kickback bus (mid-collision T=19 AND post-flight T=123!)
  let dagKickBus : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iKb) := b.addReaction kickbackRx
    let (b, iBus) := b.addArray1D .axDiagM 3 (32, -32) 3 iKb
    return b.finish iBus
  let aKickBus ← requireAdmit "kickback_bus" dagKickBus
  emitFinite "expr_kick_bus_mid_life" envFalse aKickBus 19
  emitFinite "expr_kick_bus_settled_life" envFalse aKickBus 123

  -- 4. Finite: HighLife 2x2 Herschel reaction grid (mid-collision T=23 AND settled T=163!)
  let dagHerHigh : PlanarDAG true := Id.run do
    let b := DagBuilder.empty true
    let (b, iH) := b.addReaction herschelHighRx
    let (b, iR) := b.addArray1D .axX 2 (30, 0) 0 iH
    let (b, iG) := b.addArray1D .axY 2 (0, 30) 0 iR
    return b.finish iG
  let aHerHigh ← requireAdmit "herschel_high" dagHerHigh
  emitFinite "expr_herschel_mid_high" envFalse aHerHigh 23
  emitFinite "expr_herschel_settled_high" envFalse aHerHigh 163

  -- 5. Finite: 4-variable shared parameterized DAG (admitted ONCE, verified on ALL 16 envs at T=123!)
  let dagParam : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iEmp) := b.addEmpty
    let (b, iHf) := b.addReaction honeyfarmRx
    let (b, iHfGate) := b.addCond 0 iHf iEmp
    -- Share iHfGate at TWO locations in the DAG!
    let (b, iHf2) := b.addTrans (36, 0) iHfGate
    let (b, iHfPair) := b.addPar iHfGate iHf2
    let (b, iPul) := b.addCarrier pulsar
    let (b, iPulPos) := b.addTrans (-30, 0) iPul
    let (b, iPulGate) := b.addCond 1 iPulPos iEmp
    let (b, iPen0) := b.addCarrier penta
    let (b, iPenR) := b.addSym rot90 iPen0
    let (b, iPenPos) := b.addTrans (0, 34) iPenR
    let (b, iPenGate) := b.addCond 2 iPenPos iEmp
    let (b, iGli) := b.addCarrier glider
    let (b, iGliPos) := b.addTrans (55, 40) iGli
    let (b, iGliGate) := b.addCond 3 iGliPos iEmp
    let (b, iA) := b.addPar iHfPair iPulGate
    let (b, iB) := b.addPar iPenGate iGliGate
    let (b, iAll) := b.addPar iA iB
    return b.finish iAll
  let aParam ← requireAdmit "param_circuit" dagParam
  for mask in [0:16] do
    let env : Nat → Bool := fun v => ((mask >>> v) &&& 1) == 1
    emitFinite s!"expr_param_env{mask}_life" env aParam 123

  -- 6. Negative causal admission rejection suite
  -- 6a. Overlapping stationary carriers
  let dagBadOverlap : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iP) := b.addCarrier pulsar
    let (b, iP2) := b.addTrans (4, 0) iP
    let (b, iPar) := b.addPar iP iP2
    return b.finish iPar
  emitReject "reject_overlap_pulsars" dagBadOverlap

  -- 6b. Converging head-on gliders (SW + NE heading toward origin)
  let dagBadGliders : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iG1) := b.addCarrier glider
    let (b, iG1p) := b.addTrans (-20, -20) iG1
    let (b, iG2r) := b.addSym ⟨false, true, true⟩ iG1
    let (b, iG2p) := b.addTrans (20, 20) iG2r
    let (b, iPar) := b.addPar iG1p iG2p
    return b.finish iPar
  emitReject "reject_headon_gliders" dagBadGliders

  -- 6c. Tight array1D stride below minGap
  let dagBadStride : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iP) := b.addCarrier pulsar
    let (b, iArr) := b.addArray1D .axX 10 (5, 0) 0 iP
    return b.finish iArr
  emitReject "reject_tight_array_stride" dagBadStride

  -- 6d. array1D over diverging opposing gliders (vLo < vHi along axX)
  let dagBadSpread : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iG1) := b.addCarrier glider
    let (b, iG1p) := b.addTrans (20, 20) iG1
    let (b, iG2r) := b.addSym ⟨false, true, true⟩ iG1
    let (b, iG2p) := b.addTrans (-20, -20) iG2r
    let (b, iDiv) := b.addPar iG1p iG2p
    let (b, iArr) := b.addArray1D .axX 10 (200, 0) 0 iDiv
    return b.finish iArr
  emitReject "reject_velocity_spread_array" dagBadSpread

  -- 7. Exponential-scale benchmarks at T = 10^50 + 17!
  let T50 : Nat := 10 ^ 50 + 17
  let N15 : Nat := 10 ^ 15

  -- 7a. 10^15 × 10^15 = 10^30 phase-staggered Pentadecathlon lattice at T = 10^50 + 17
  let dagExpLat : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iPen) := b.addCarrier penta
    let (b, iRow) := b.addArray1D .axX N15 (30, 0) 1 iPen
    let (b, iGrid) := b.addArray1D .axY N15 (0, 25) 2 iRow
    return b.finish iGrid
  let aExpLat0 ← requireAdmit "exp_lattice_1e30" dagExpLat
  let aExpLat := aExpLat0.stepSymbolic T50
  let kx : Nat := 314159265358979
  let ky : Nat := 271828182845904
  let sx : Int := (kx : Int) * 30
  let sy : Int := (ky : Int) * 25
  let (mExpLat, vExpLat) := aExpLat.queryWindow envFalse 0 (sx - 6) (sy - 6) 24 16
  let cExpLat := aExpLat.cost
  IO.println s!"EXP_CARRIER exp_lattice_1e30_life 0 15 0 0 {kx * 1 + ky * 2 + T50} {sx} {sy} {sx - 6} {sy - 6} 24 16 {cExpLat.nodeCount} {cExpLat.maxDenominator} {cExpLat.paramBits} {vExpLat} {fmtPoints pentadecathlonSeed} {fmtPoints mExpLat.toList}"

  -- 7b. 10^15 × 10^15 = 10^30 honeyfarm reaction grid at T = 10^50 + 17
  let dagExpRx : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iHf) := b.addReaction honeyfarmRx
    let (b, iRow) := b.addArray1D .axX N15 (34, 0) 0 iHf
    let (b, iGrid) := b.addArray1D .axY N15 (0, 34) 0 iRow
    return b.finish iGrid
  let aExpRx0 ← requireAdmit "exp_reaction_1e30" dagExpRx
  let aExpRx := aExpRx0.stepSymbolic T50
  let rxKx : Nat := 123456789012345
  let rxKy : Nat := 987654321098765
  let rxSx : Int := (rxKx : Int) * 34
  let rxSy : Int := (rxKy : Int) * 34
  let (mExpRx, vExpRx) := aExpRx.queryWindow envFalse 0 (rxSx - 6) (rxSy - 10) 20 20
  let cExpRx := aExpRx.cost
  IO.println s!"EXP_REACTION exp_reaction_1e30_life 0 {honeyfarmRx.settleTicks} 1 0 0 {T50} {rxSx} {rxSy} {rxSx - 6} {rxSy - 10} 20 20 {cExpRx.nodeCount} {cExpRx.maxDenominator} {cExpRx.paramBits} {vExpRx} {fmtPoints honeyfarmInit} {fmtPoints mExpRx.toList}"

  -- 7c. 10^15-reaction diagonal kickback glider bus at T = 10^50 + 17
  let dagExpBus : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iKb) := b.addReaction kickbackRx
    let (b, iBus) := b.addArray1D .axDiagM N15 (32, -32) 3 iKb
    return b.finish iBus
  let aExpBus0 ← requireAdmit "exp_kickback_1e15" dagExpBus
  let aExpBus := aExpBus0.stepSymbolic T50
  let kbK : Nat := 424242424242424
  let kbT : Nat := kbK * 3 + T50
  let kbDt : Nat := kbT - kickbackRx.settleTicks
  let kbShiftX : Int := (kbK : Int) * 32
  let kbShiftY : Int := -(kbK : Int) * 32
  -- At t=52 glider sits at (5..7, 5..7); after settleTicks=80 (+28 ticks = +7 cells), sits at (12..14, 12..14)
  let kbFlight : Int := ((kbDt / 4 : Nat) : Int)
  let kbWinX : Int := kbShiftX + kbFlight + 9
  let kbWinY : Int := kbShiftY + kbFlight + 9
  let (mExpBus, vExpBus) := aExpBus.queryWindow envFalse 0 kbWinX kbWinY 10 10
  let cExpBus := aExpBus.cost
  IO.println s!"EXP_REACTION exp_kickback_1e15_life 0 {kickbackRx.settleTicks} 4 1 1 {kbT} {kbShiftX} {kbShiftY} {kbWinX} {kbWinY} 10 10 {cExpBus.nodeCount} {cExpBus.maxDenominator} {cExpBus.paramBits} {vExpBus} {fmtPoints kickbackNEInit} {fmtPoints mExpBus.toList}"

  -- 7d. Depth-40 binary-doubling shared DAG (82 nodes → 2^40 ≈ 1.1×10^12 copies of Pulsar at T = 10^50 + 2!)
  let T50b : Nat := 10 ^ 50 + 2
  let dagBin40 : PlanarDAG false := Id.run do
    let b := DagBuilder.empty false
    let (b, iPul) := b.addCarrier pulsar
    let (b, iRoot) := b.addBinaryDouble (20, 0) 40 iPul
    return b.finish iRoot
  let aBin40_0 ← requireAdmit "binary_double_2p40" dagBin40
  let aBin40 := aBin40_0.stepSymbolic T50b
  let binK : Nat := 733007751850
  let binSx : Int := (binK : Int) * 20
  let (mBin40, vBin40) := aBin40.queryWindow envFalse 0 (binSx - 8) (-8) 17 17
  let cBin40 := aBin40.cost
  IO.println s!"EXP_CARRIER exp_binary_double_2p40_life 0 3 0 0 {T50b} {binSx} 0 {binSx - 8} -8 17 17 {cBin40.nodeCount} {cBin40.maxDenominator} {cBin40.paramBits} {vBin40} {fmtPoints pulsarSeed} {fmtPoints mBin40.toList}"

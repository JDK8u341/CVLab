import CVLab.PlanarDAG
import CVLab.PlanarIndexGrid

namespace CVLab.PlanarCompose

open CVLab PlanarSupport PlanarRaster PlanarIndex PlanarResidual PlanarSchedule

/-! ### Typed Compositional Synthesis Compiler & Exact `PlanarIndex` Memory-Bank Bridge

Unifies the entire 2D research arc into a single verified synthesis layer:

1. **Certified `PlanarIndex` Primitives (`dataCarrier`, `settledCarrier`, `readerReaction`)**:
   - Directly lifts Round 1's kernel-verified `PlanarIndex.data`, `settled`,
     and `reader` (both Life and HighLife) into first-class `DynPlaced` and
     `Reaction` primitives without re-running dynamic discovery.
2. **Exact Parameterized $H \times K$ Memory-Bank Compilation (`indexBankDag`, `compileIndexBank`)**:
   - Compiles the entire $2^{HK}$-state left-half-plane family
     `PlanarIndex.grid high H K bits` (which Round 1's `PlanarIndexLower` proved
     requires $\ge 2^{HK}$ static summary states) into a SINGLE causally admitted
     shared `AdmittedDAG` using only **1 shared `dataCarrier` leaf**, $O(H \cdot K)$
     nodes, $H \cdot K$ explicit external input variables, and balanced binary-tree
     query depth $O(\log H + \log K)$.
   - Proves BOTH **universal causal admission** for ALL `H, K : Nat`
     (`compileIndexBank`) AND **exact all-time semantic equivalence**
     (`compileIndexBank_eval`, `compileIndexBank_query`), plus **simultaneous
     multi-lane probed circuits** mixing active `readerReaction` probes and full
     parameterized memory banks in one `AdmittedDAG`.
3. **High-Level Typed Compositional Synthesis Compiler (`Spec`, `Spec.compile`, `Spec.compile_sound`)**:
   - Compiles structured specifications (`carrier`, `reaction`, `place`, `orient`,
     `advance`, `bus`, `grid2D`, `gated`, `choose`, `par`, `compose`,
     `binaryDouble`, `indexBank`, `probedLane`) into a shared `AdmittedDAG` with
     structured node-level diagnostic errors on causal admission failure, proved
     exact for every external environment `env : Nat → Bool`, every generation
     `t ∈ ℕ`, and every coordinate `p ∈ ℤ²`.
-/

/-! ### Prefix-preserving `DagBuilder` monotonicity infrastructure -/

private theorem maskConfig_ofList (ps : List Point) :
    maskConfig (Std.TreeSet.ofList ps) = finitePattern ps := by
  funext p
  apply Bool.eq_iff_iff.mpr
  exact Std.TreeSet.mem_ofList

/-- `b2` extends `b1` purely by appending new DAG nodes without modifying
    any existing node `< b1.nodes.size`. -/
def DagExt {high : Bool} (b1 b2 : DagBuilder high) : Prop :=
  ∃ hle : b1.nodes.size ≤ b2.nodes.size,
    ∀ (i : Nat) (hi : i < b1.nodes.size), b2.nodes[i]'(Nat.lt_of_lt_of_le hi hle) = b1.nodes[i]

theorem DagExt.refl {high : Bool} (b : DagBuilder high) : DagExt b b :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem DagExt.trans {high : Bool} {b1 b2 b3 : DagBuilder high}
    (h12 : DagExt b1 b2) (h23 : DagExt b2 b3) : DagExt b1 b3 := by
  obtain ⟨hle1,heq1⟩ := h12
  obtain ⟨hle2,heq2⟩ := h23
  refine ⟨Nat.le_trans hle1 hle2, fun i hi => ?_⟩
  rw [heq2 i (Nat.lt_of_lt_of_le hi hle1),heq1 i hi]

theorem DagExt.push {high : Bool} (b : DagBuilder high) (op : DagOp high) :
    DagExt b (b.push op).1 := by
  refine ⟨by simp [DagBuilder.push], fun i hi => ?_⟩
  exact Array.getElem_push_lt hi

theorem evalAt_of_dagExt {high : Bool} {b1 b2 : DagBuilder high}
    (hext : DagExt b1 b2) (env : Nat → Bool) (r1 r2 : Nat) :
    ∀ (i : Nat), i < b1.nodes.size →
      (b2.finish r2).evalAt env i = (b1.finish r1).evalAt env i := by
  obtain ⟨hle,hget⟩ := hext
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hi
    have hi1 : i < (b1.finish r1).nodes.size := hi
    have hi2 : i < (b2.finish r2).nodes.size := Nat.lt_of_lt_of_le hi hle
    rw [PlanarDAG.evalAt,PlanarDAG.evalAt,dif_pos hi2,dif_pos hi1]
    have hnode : (b2.finish r2).nodes[i]'hi2 = (b1.finish r1).nodes[i]'hi1 := hget i hi
    rw [hnode]
    cases (b1.finish r1).nodes[i]'hi1 with
    | empty => rfl
    | carrier _ => rfl
    | reaction _ => rfl
    | trans d a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | sym f a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | advance dt a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | par a c =>
      dsimp only
      by_cases hab : a < i ∧ c < i
      · rw [dif_pos hab,dif_pos hab,ih a hab.1 (Nat.lt_trans hab.1 hi),ih c hab.2 (Nat.lt_trans hab.2 hi)]
      · rw [dif_neg hab,dif_neg hab]
    | array1D ax n step phaseStep a =>
      dsimp only
      by_cases ha : a < i
      · rw [dif_pos ha,dif_pos ha,ih a ha (Nat.lt_trans ha hi)]
      · rw [dif_neg ha,dif_neg ha]
    | cond v a c =>
      dsimp only
      by_cases hab : a < i ∧ c < i
      · rw [dif_pos hab,dif_pos hab,ih a hab.1 (Nat.lt_trans hab.1 hi),ih c hab.2 (Nat.lt_trans hab.2 hi)]
      · rw [dif_neg hab,dif_neg hab]

theorem eval_of_dagExt {high : Bool} {b1 b2 : DagBuilder high}
    (hext : DagExt b1 b2) (env : Nat → Bool) (i : Nat) (hi : i < b1.nodes.size) :
    (b2.finish i).eval env = (b1.finish i).eval env :=
  evalAt_of_dagExt hext env i i i hi

private theorem evalAt_addEmpty {high : Bool} (b : DagBuilder high) (env : Nat → Bool) :
    let res := b.addEmpty
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = emptyConfig := by
  refine ⟨DagExt.push b .empty, by simp [DagBuilder.addEmpty,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addEmpty DagBuilder.finish
  have hi : (b.push .empty).2 < (b.push .empty).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push .empty).1.nodes[(b.push .empty).2]'hi = .empty := Array.getElem_push_eq
  rw [hget]

private theorem evalAt_addCarrier {high : Bool} (b : DagBuilder high) (c : DynPlaced (rasterRule high))
    (env : Nat → Bool) :
    let res := b.addCarrier c
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = c.eval := by
  refine ⟨DagExt.push b (.carrier c), by simp [DagBuilder.addCarrier,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addCarrier DagBuilder.finish
  have hi : (b.push (.carrier c)).2 < (b.push (.carrier c)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.carrier c)).1.nodes[(b.push (.carrier c)).2]'hi = .carrier c := Array.getElem_push_eq
  rw [hget]

private theorem evalAt_addReaction {high : Bool} (b : DagBuilder high) (R : Reaction high)
    (env : Nat → Bool) :
    let res := b.addReaction R
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = R.eval := by
  refine ⟨DagExt.push b (.reaction R), by simp [DagBuilder.addReaction,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addReaction DagBuilder.finish
  have hi : (b.push (.reaction R)).2 < (b.push (.reaction R)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.reaction R)).1.nodes[(b.push (.reaction R)).2]'hi = .reaction R := Array.getElem_push_eq
  rw [hget]

private theorem evalAt_addTrans {high : Bool} (b : DagBuilder high) (d : Point) (a : Nat)
    (ha : a < b.nodes.size) (env : Nat → Bool) :
    let res := b.addTrans d a
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = shift d ((b.finish a).eval env) := by
  refine ⟨DagExt.push b (.trans d a), by simp [DagBuilder.addTrans,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addTrans DagBuilder.finish
  have hi : (b.push (.trans d a)).2 < (b.push (.trans d a)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.trans d a)).1.nodes[(b.push (.trans d a)).2]'hi = .trans d a := Array.getElem_push_eq
  rw [hget]; dsimp only
  have ha' : a < (b.push (.trans d a)).2 := ha
  rw [dif_pos ha']
  exact congrArg (shift d) (evalAt_of_dagExt (DagExt.push b (.trans d a)) env a (b.push (.trans d a)).2 a ha)

private theorem evalAt_addSym {high : Bool} (b : DagBuilder high) (f : Frame) (a : Nat)
    (ha : a < b.nodes.size) (env : Nat → Bool) :
    let res := b.addSym f a
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = ((b.finish a).eval env) ∘ f.read := by
  refine ⟨DagExt.push b (.sym f a), by simp [DagBuilder.addSym,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addSym DagBuilder.finish
  have hi : (b.push (.sym f a)).2 < (b.push (.sym f a)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.sym f a)).1.nodes[(b.push (.sym f a)).2]'hi = .sym f a := Array.getElem_push_eq
  rw [hget]; dsimp only
  have ha' : a < (b.push (.sym f a)).2 := ha
  rw [dif_pos ha']
  exact congrArg (· ∘ f.read) (evalAt_of_dagExt (DagExt.push b (.sym f a)) env a (b.push (.sym f a)).2 a ha)

private theorem evalAt_addAdvance {high : Bool} (b : DagBuilder high) (dt a : Nat)
    (ha : a < b.nodes.size) (env : Nat → Bool) :
    let res := b.addAdvance dt a
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = evolve (rasterRule high) dt ((b.finish a).eval env) := by
  refine ⟨DagExt.push b (.advance dt a), by simp [DagBuilder.addAdvance,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addAdvance DagBuilder.finish
  have hi : (b.push (.advance dt a)).2 < (b.push (.advance dt a)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.advance dt a)).1.nodes[(b.push (.advance dt a)).2]'hi = .advance dt a := Array.getElem_push_eq
  rw [hget]; dsimp only
  have ha' : a < (b.push (.advance dt a)).2 := ha
  rw [dif_pos ha']
  exact congrArg (evolve (rasterRule high) dt)
    (evalAt_of_dagExt (DagExt.push b (.advance dt a)) env a (b.push (.advance dt a)).2 a ha)

private theorem evalAt_addPar {high : Bool} (b : DagBuilder high) (a c : Nat)
    (ha : a < b.nodes.size) (hc : c < b.nodes.size) (env : Nat → Bool) :
    let res := b.addPar a c
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = merge ((b.finish a).eval env) ((b.finish c).eval env) := by
  refine ⟨DagExt.push b (.par a c), by simp [DagBuilder.addPar,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addPar DagBuilder.finish
  have hi : (b.push (.par a c)).2 < (b.push (.par a c)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.par a c)).1.nodes[(b.push (.par a c)).2]'hi = .par a c := Array.getElem_push_eq
  rw [hget]; dsimp only
  have hab : a < (b.push (.par a c)).2 ∧ c < (b.push (.par a c)).2 := ⟨ha,hc⟩
  rw [dif_pos hab]
  exact congr (congrArg merge
    (evalAt_of_dagExt (DagExt.push b (.par a c)) env a (b.push (.par a c)).2 a ha))
    (evalAt_of_dagExt (DagExt.push b (.par a c)) env c (b.push (.par a c)).2 c hc)

private theorem evalAt_addArray1D {high : Bool} (b : DagBuilder high) (ax : ConeAxis)
    (n : Nat) (step : Point) (phaseStep a : Nat) (ha : a < b.nodes.size) (env : Nat → Bool) :
    let res := b.addArray1D ax n step phaseStep a
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = arrayConfig (rasterRule high) n step phaseStep ((b.finish a).eval env) := by
  refine ⟨DagExt.push b (.array1D ax n step phaseStep a), by simp [DagBuilder.addArray1D,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addArray1D DagBuilder.finish
  have hi : (b.push (.array1D ax n step phaseStep a)).2 <
      (b.push (.array1D ax n step phaseStep a)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.array1D ax n step phaseStep a)).1.nodes[(b.push (.array1D ax n step phaseStep a)).2]'hi =
      .array1D ax n step phaseStep a := Array.getElem_push_eq
  rw [hget]; dsimp only
  have ha' : a < (b.push (.array1D ax n step phaseStep a)).2 := ha
  rw [dif_pos ha']
  exact congrArg (arrayConfig (rasterRule high) n step phaseStep)
    (evalAt_of_dagExt (DagExt.push b (.array1D ax n step phaseStep a)) env a
      (b.push (.array1D ax n step phaseStep a)).2 a ha)

private theorem evalAt_addCond {high : Bool} (b : DagBuilder high) (v a c : Nat)
    (ha : a < b.nodes.size) (hc : c < b.nodes.size) (env : Nat → Bool) :
    let res := b.addCond v a c
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = if env v then (b.finish a).eval env else (b.finish c).eval env := by
  refine ⟨DagExt.push b (.cond v a c), by simp [DagBuilder.addCond,DagBuilder.push], ?_⟩
  unfold PlanarDAG.eval DagBuilder.addCond DagBuilder.finish
  have hi : (b.push (.cond v a c)).2 < (b.push (.cond v a c)).1.nodes.size := by simp [DagBuilder.push]
  rw [PlanarDAG.evalAt,dif_pos hi]
  have hget : (b.push (.cond v a c)).1.nodes[(b.push (.cond v a c)).2]'hi = .cond v a c := Array.getElem_push_eq
  rw [hget]; dsimp only
  have hab : a < (b.push (.cond v a c)).2 ∧ c < (b.push (.cond v a c)).2 := ⟨ha,hc⟩
  rw [dif_pos hab]
  cases env v
  · exact evalAt_of_dagExt (DagExt.push b (.cond v a c)) env c (b.push (.cond v a c)).2 c hc
  · exact evalAt_of_dagExt (DagExt.push b (.cond v a c)) env a (b.push (.cond v a c)).2 a ha

/-! ### Certified `PlanarIndex` Primitives (`dataCarrier`, `settledCarrier`, `readerReaction`) -/

/-- `PlanarIndex.data high` certified directly as an eastbound period-4 `DynCarrier`
    (velocity `(2, 0)` per 4 ticks, sweep box `[-8, 1] × [1, 5]`). -/
def dataDynCarrier (high : Bool) : DynCarrier (rasterRule high) where
  seed := Std.TreeSet.ofList (PlanarIndex.data high)
  period := 4
  pos := by decide
  vel := (2, 0)
  boxMin := (-8, 1)
  boxMax := (1, 5)
  cycle := by
    rw [maskConfig_ofList]
    exact PlanarIndex.data_cycle high
  sweep := by
    intro t ht p hp
    rw [maskConfig_ofList] at hp
    exact PlanarIndex.data_sweep high t (by omega) p hp

def dataCarrier (high : Bool) : DynPlaced (rasterRule high) :=
  ⟨dataDynCarrier high, (0, 0), 0⟩

theorem eval_dataCarrier (high : Bool) :
    (dataCarrier high).eval = finitePattern (PlanarIndex.data high) := by
  unfold DynPlaced.eval DynCarrier.place dataCarrier dataDynCarrier
  dsimp only
  rw [maskConfig_ofList]
  funext p
  simp [evolve,shift,sub]

/-- `PlanarIndex.settled high on` certified as a period-1 still-life `DynCarrier`. -/
def settledDynCarrier (high on : Bool) : DynCarrier (rasterRule high) where
  seed := Std.TreeSet.ofList (PlanarIndex.settled high on)
  period := 1
  pos := by decide
  vel := (0, 0)
  boxMin := (0, 9)
  boxMax := (7, 11)
  cycle := by
    rw [maskConfig_ofList]
    change step (rasterRule high) (finitePattern (PlanarIndex.settled high on)) = _
    rw [PlanarIndex.settled_fixed high on]
    funext p; simp [shift,sub]
  sweep := by
    intro t ht p hp
    have ht0 : t = 0 := by omega
    subst ht0
    rw [evolve,maskConfig_ofList] at hp
    exact PlanarIndex.settled_bounds high on p hp

def settledCarrier (high on : Bool) : DynPlaced (rasterRule high) :=
  ⟨settledDynCarrier high on, (0, 0), 0⟩

theorem eval_settledCarrier (high on : Bool) :
    (settledCarrier high on).eval = finitePattern (PlanarIndex.settled high on) := by
  unfold DynPlaced.eval DynCarrier.place settledCarrier settledDynCarrier
  dsimp only
  rw [maskConfig_ofList]
  funext p; simp [evolve,shift,sub]

def readerPoints (high on : Bool) (k : Nat) : List Point :=
  (if on then (PlanarIndex.data high).map (fun p => add p (-24 * (k : Int), 0)) else []) ++
    (PlanarIndex.latch high ++ (PlanarIndex.clock high).map (fun p => add p (24 * (k : Int), 0)))

theorem finitePattern_readerPoints (high on : Bool) (k : Nat) :
    finitePattern (readerPoints high on k) = PlanarIndex.reader high on k := by
  unfold readerPoints PlanarIndex.reader PlanarIndex.selector PlanarIndex.packet PlanarIndex.timer
  rw [← merge_lists,← merge_lists,translate_finitePattern]
  cases on
  · funext p; simp [PlanarIndex.optional,merge,finitePattern,emptyConfig]
  · simp only [ite_true,PlanarIndex.optional,translate_finitePattern]

private def buildFramesLoop (high : Bool) (init : Mask) :
    (rem t : Nat) → (cur : Mask) →
    maskConfig cur = evolve (rasterRule high) t (maskConfig init) →
    (acc : Array Mask) → acc.size = t →
    (∀ (s : Nat) (hs : s < acc.size), maskConfig acc[s] = evolve (rasterRule high) s (maskConfig init)) →
    { arr : Array Mask // ∀ (s : Nat) (hs : s < arr.size), maskConfig arr[s] = evolve (rasterRule high) s (maskConfig init) }
  | 0, _, _, _, acc, _, hacc => ⟨acc, hacc⟩
  | rem + 1, t, cur, hcur, acc, hsz, hacc =>
    let acc' := acc.push cur
    have hsz' : acc'.size = t + 1 := by rw [Array.size_push,hsz]
    have hacc' : ∀ (s : Nat) (hs : s < acc'.size), maskConfig acc'[s] = evolve (rasterRule high) s (maskConfig init) := by
      intro s hs
      rw [Array.size_push] at hs
      by_cases hlt : s < acc.size
      · rw [Array.getElem_push_lt hlt]; exact hacc s hlt
      · have heq : s = acc.size := by omega
        have hst : s = t := by omega
        subst heq; rw [Array.getElem_push_eq,hcur,hst]
    let next := stepSparse (rasterRule high) cur
    have hnext : maskConfig next = evolve (rasterRule high) (t + 1) (maskConfig init) := by
      rw [stepSparse_exact (rasterRule high) (quiet high) cur,hcur]
      exact (evolve_add (rasterRule high) t 1 (maskConfig init)).symm
    buildFramesLoop high init rem (t + 1) next hnext acc' hsz' hacc'

private def buildPreFrames (high : Bool) (init : Mask) (n : Nat) :
    { arr : Array Mask // ∀ (s : Nat) (hs : s < arr.size), maskConfig arr[s] = evolve (rasterRule high) s (maskConfig init) } :=
  buildFramesLoop high init n 0 init rfl #[] rfl (fun _ h => False.elim (Nat.not_lt_zero _ h))

/-- First-class `Reaction` primitive for an addressed `PlanarIndex.reader high on k`
    collision: starts from `readerPoints high on k`, stays within `y ∈ [0, 12]`
    at ALL times, caches all `48 * k + 26` pre-settlement frames for O(1) lookup,
    and settles forever at tick `48 * k + 26` into `settledCarrier high on`
    with exact readout `on` at `(0, 10)`! -/
def readerReaction (high on : Bool) (k : Nat) : Reaction high :=
  let init := Std.TreeSet.ofList (readerPoints high on k)
  let fr := buildPreFrames high init (48 * k + 26)
  { init := init
    settleTicks := 48 * k + 26
    outputs := [settledCarrier high on]
    settled := by
      intro dt
      dsimp only [init]
      rw [maskConfig_ofList,finitePattern_readerPoints,
          PlanarIndex.reader_late high on k (48 * k + 26 + dt) (by omega)]
      funext p
      apply Bool.eq_iff_iff.mpr
      simp only [PlanarIndex.layer_iff,List.mem_map,List.mem_cons,List.not_mem_nil,or_false]
      constructor
      · intro hp
        refine ⟨(settledCarrier high on).jumpTicks dt, ⟨settledCarrier high on, rfl, rfl⟩, ?_⟩
        rw [← DynPlaced.eval_jumpTicks,eval_settledCarrier,
            PlanarIndex.steady _ _ (PlanarIndex.settled_fixed high on)]
        exact hp
      · rintro ⟨c,⟨c0,rfl,rfl⟩,hp⟩
        rw [← DynPlaced.eval_jumpTicks,eval_settledCarrier,
            PlanarIndex.steady _ _ (PlanarIndex.settled_fixed high on)] at hp
        exact hp
    preLo := fun
      | .axX => -24 * (k : Int) - 8
      | .axY => 0
      | .axDiagP => -24 * (k : Int) - 8
      | .axDiagM => -24 * (k : Int) - 20
    preHi := fun
      | .axX => 24 * (k : Int) + 12
      | .axY => 12
      | .axDiagP => 24 * (k : Int) + 24
      | .axDiagM => 24 * (k : Int) + 12
    preBound := by
      intro t ht p hp ax
      dsimp only [init] at hp
      rw [maskConfig_ofList,finitePattern_readerPoints] at hp
      have hbd := PlanarIndex.reader_bounds high on k t p hp
      have hx : -24 * (k : Int) - 8 ≤ p.1 ∧ p.1 ≤ 24 * (k : Int) + 12 := by
        rcases hbd.2.2 with _ | ⟨_,hx1,hx2⟩ | ⟨_,_,hx1,hx2⟩
        · by_cases early : t ≤ 48 * k
          · rw [PlanarIndex.reader_early high on k t early] at hp
            rcases Bool.or_eq_true_iff.mp hp with ha | hb
            · have := PlanarIndex.packet_bound high k t p (PlanarIndex.optional_hit ha); omega
            · rcases Bool.or_eq_true_iff.mp hb with hl | htm
              · have := PlanarIndex.latch_bounds high p hl; omega
              · have := PlanarIndex.timer_bound high k t p htm; omega
          · rw [show t = 48 * k + (t - 48 * k) by omega,evolve_add,PlanarIndex.rendezvous] at hp
            have := PlanarIndex.tile_sweep high on (t - 48 * k) (by omega) p hp; omega
        · omega
        · omega
      cases ax <;> simp only [ConeAxis.dot] <;> omega
    preFrames := fr.1
    preFramesExact := fr.2 }

theorem eval_readerReaction (high on : Bool) (k : Nat) :
    (readerReaction high on k).eval = PlanarIndex.reader high on k := by
  unfold Reaction.eval readerReaction
  dsimp only
  rw [maskConfig_ofList,finitePattern_readerPoints]

theorem readerReaction_readout (high on : Bool) (k t : Nat) (late : 48 * k + 26 ≤ t) :
    (readerReaction high on k).queryDirect t (0, 10) = on := by
  rw [Reaction.queryDirect_exact,eval_readerReaction,PlanarIndex.reader_late high on k t late,
      PlanarIndex.marker]

/-! ### Universal `PlanarIndex` $H \times K$ Parameterized Memory-Bank Compiler -/

/-- Pack a 2D bit matrix `bits : Fin H → Fin K → Bool` into the flat external
    variable environment `idx ↦ bits (idx / K) (idx % K)`. -/
def packEnv {H K : Nat} (bits : Fin H → Fin K → Bool) (idx : Nat) : Bool :=
  if h1 : idx / K < H then
    if h2 : idx % K < K then bits ⟨idx / K, h1⟩ ⟨idx % K, h2⟩ else false
  else false

theorem packEnv_at {H K : Nat} (bits : Fin H → Fin K → Bool) (j : Fin H) (k : Fin K) :
    packEnv bits (j.val * K + k.val) = bits j k := by
  have hKpos : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have hdiv : (j.val * K + k.val) / K = j.val := by
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_div_left _ _ hKpos,Nat.div_eq_of_lt k.isLt,Nat.zero_add]
  have hmod : (j.val * K + k.val) % K = k.val := by
    rw [Nat.add_comm,Nat.mul_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt k.isLt]
  unfold packEnv
  rw [hdiv,hmod,dif_pos j.isLt,dif_pos k.isLt]

/-- Shared balanced-tree DAG builder for slots `lo .. lo + len - 1` of lane `j`,
    reusing a SINGLE `iData` (`dataCarrier high`) and `iEmpty` node. -/
private def buildLaneRange {high : Bool} (b : DagBuilder high) (iData iEmpty j K : Nat) :
    Nat → Nat → DagBuilder high × Nat
  | _, 0 => (b, iEmpty)
  | lo, 1 =>
    let (b1, iSh) := b.addTrans (-24 * (lo : Int), 16 * (j : Int)) iData
    b1.addCond (j * K + lo) iSh iEmpty
  | lo, len + 2 =>
    let half := (len + 2) / 2
    let (b1, iL) := buildLaneRange b iData iEmpty j K lo half
    let (b2, iR) := buildLaneRange b1 iData iEmpty j K (lo + half) (len + 2 - half)
    b2.addPar iL iR
termination_by _ len => len

/-- Shared balanced-tree DAG builder for lanes `lo .. lo + len - 1` of an `H × K` bank. -/
private def buildBankRange {high : Bool} (b : DagBuilder high) (iData iEmpty K : Nat) :
    Nat → Nat → DagBuilder high × Nat
  | _, 0 => (b, iEmpty)
  | lo, 1 => buildLaneRange b iData iEmpty lo K 0 K
  | lo, len + 2 =>
    let half := (len + 2) / 2
    let (b1, iL) := buildBankRange b iData iEmpty K lo half
    let (b2, iR) := buildBankRange b1 iData iEmpty K (lo + half) (len + 2 - half)
    b2.addPar iL iR
termination_by _ len => len

/-- Shared 1-leaf balanced-tree `PlanarDAG` encoding the ENTIRE $2^{HK}$-state
    `PlanarIndex.grid high H K` family in $O(H \cdot K)$ nodes and $O(\log H + \log K)$ depth. -/
def indexBankDag (high : Bool) (H K : Nat) : PlanarDAG high :=
  let b0 := DagBuilder.empty high
  let (b1, iEmpty) := b0.addEmpty
  let (b2, iData) := b1.addCarrier (dataCarrier high)
  let (b3, iRoot) := buildBankRange b2 iData iEmpty K 0 H
  b3.finish iRoot

private theorem buildLaneRange_spec {high : Bool} (b : DagBuilder high) (iData iEmpty j K : Nat)
    (hD : iData < b.nodes.size) (hE : iEmpty < b.nodes.size)
    (env : Nat → Bool)
    (heD : (b.finish iData).eval env = finitePattern (PlanarIndex.data high))
    (heE : (b.finish iEmpty).eval env = emptyConfig) :
    ∀ (len lo : Nat),
      let res := buildLaneRange b iData iEmpty j K lo len
      DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
      (∀ p, (res.1.finish res.2).eval env p = true ↔
        ∃ k : Nat, lo ≤ k ∧ k < lo + len ∧ env (j * K + k) = true ∧
          shift (-24 * (k : Int), 16 * (j : Int)) (finitePattern (PlanarIndex.data high)) p = true) := by
  intro len
  induction len using Nat.strongRecOn generalizing b with
  | ind len ih =>
    intro lo
    match len with
    | 0 =>
      unfold buildLaneRange
      refine ⟨DagExt.refl b, hE, fun p => ?_⟩
      rw [heE]
      constructor
      · intro h; simp [emptyConfig] at h
      · rintro ⟨k,h1,h2,_,_⟩; omega
    | 1 =>
      unfold buildLaneRange
      dsimp only
      obtain ⟨hext1,hsz1,hev1⟩ := evalAt_addTrans b (-24 * (lo : Int), 16 * (j : Int)) iData hD env
      have hE1 : iEmpty < (b.addTrans (-24 * (lo : Int), 16 * (j : Int)) iData).1.nodes.size :=
        Nat.lt_of_lt_of_le hE hext1.1
      obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addCond _ (j * K + lo) _ iEmpty hsz1 hE1 env
      refine ⟨hext1.trans hext2, hsz2, fun p => ?_⟩
      rw [hev2,hev1,heD,eval_of_dagExt hext1 env iEmpty hE,heE]
      cases hbit : env (j * K + lo)
      · simp only [Bool.false_eq_true,ite_false,emptyConfig]
        constructor
        · intro h; contradiction
        · rintro ⟨k,h1,h2,h3,_⟩
          have : k = lo := by omega
          subst this; rw [hbit] at h3; contradiction
      · simp only [ite_true]
        constructor
        · intro hp; exact ⟨lo,by omega,by omega,hbit,hp⟩
        · rintro ⟨k,h1,h2,_,hp⟩
          have : k = lo := by omega
          subst this; exact hp
    | len' + 2 =>
      unfold buildLaneRange
      dsimp only
      let half := (len' + 2) / 2
      have hhalfLt : half < len' + 2 := by omega
      have hremLt : len' + 2 - half < len' + 2 := by omega
      obtain ⟨hext1,hsz1,hspec1⟩ := ih half hhalfLt b hD hE heD heE lo
      have hD1 : iData < (buildLaneRange b iData iEmpty j K lo half).1.nodes.size :=
        Nat.lt_of_lt_of_le hD hext1.1
      have hE1 : iEmpty < (buildLaneRange b iData iEmpty j K lo half).1.nodes.size :=
        Nat.lt_of_lt_of_le hE hext1.1
      have heD1 : ((buildLaneRange b iData iEmpty j K lo half).1.finish iData).eval env =
          finitePattern (PlanarIndex.data high) := by
        rw [eval_of_dagExt hext1 env iData hD]; exact heD
      have heE1 : ((buildLaneRange b iData iEmpty j K lo half).1.finish iEmpty).eval env = emptyConfig := by
        rw [eval_of_dagExt hext1 env iEmpty hE]; exact heE
      obtain ⟨hext2,hsz2,hspec2⟩ := ih (len' + 2 - half) hremLt _ hD1 hE1 heD1 heE1 (lo + half)
      have hL2 : (buildLaneRange b iData iEmpty j K lo half).2 <
          (buildLaneRange (buildLaneRange b iData iEmpty j K lo half).1 iData iEmpty j K (lo + half) (len' + 2 - half)).1.nodes.size :=
        Nat.lt_of_lt_of_le hsz1 hext2.1
      obtain ⟨hext3,hsz3,hev3⟩ := evalAt_addPar _ _ _ hL2 hsz2 env
      refine ⟨(hext1.trans hext2).trans hext3, hsz3, fun p => ?_⟩
      rw [hev3,merge,Bool.or_eq_true,eval_of_dagExt hext2 env _ hsz1,hspec1 p,hspec2 p]
      constructor
      · rintro (⟨k,h1,h2,h3,h4⟩ | ⟨k,h1,h2,h3,h4⟩)
        · exact ⟨k,by omega,by omega,h3,h4⟩
        · exact ⟨k,by omega,by omega,h3,h4⟩
      · rintro ⟨k,h1,h2,h3,h4⟩
        by_cases hk : k < lo + half
        · exact Or.inl ⟨k,h1,hk,h3,h4⟩
        · exact Or.inr ⟨k,by omega,by omega,h3,h4⟩

private theorem buildBankRange_spec {high : Bool} (b : DagBuilder high) (iData iEmpty K : Nat)
    (hD : iData < b.nodes.size) (hE : iEmpty < b.nodes.size)
    (env : Nat → Bool)
    (heD : (b.finish iData).eval env = finitePattern (PlanarIndex.data high))
    (heE : (b.finish iEmpty).eval env = emptyConfig) :
    ∀ (len lo : Nat),
      let res := buildBankRange b iData iEmpty K lo len
      DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
      (∀ p, (res.1.finish res.2).eval env p = true ↔
        ∃ j k : Nat, lo ≤ j ∧ j < lo + len ∧ k < K ∧ env (j * K + k) = true ∧
          shift (-24 * (k : Int), 16 * (j : Int)) (finitePattern (PlanarIndex.data high)) p = true) := by
  intro len
  induction len using Nat.strongRecOn generalizing b with
  | ind len ih =>
    intro lo
    match len with
    | 0 =>
      unfold buildBankRange
      refine ⟨DagExt.refl b, hE, fun p => ?_⟩
      rw [heE]
      constructor
      · intro h; simp [emptyConfig] at h
      · rintro ⟨j,_,h1,h2,_,_,_⟩; omega
    | 1 =>
      unfold buildBankRange
      obtain ⟨hext,hsz,hspec⟩ := buildLaneRange_spec b iData iEmpty lo K hD hE env heD heE K 0
      refine ⟨hext, hsz, fun p => ?_⟩
      rw [hspec p]
      constructor
      · rintro ⟨k,_,hk,hbit,hp⟩
        exact ⟨lo,k,by omega,by omega,by omega,hbit,hp⟩
      · rintro ⟨j,k,h1,h2,hk,hbit,hp⟩
        have : j = lo := by omega
        subst this
        exact ⟨k,by omega,by omega,hbit,hp⟩
    | len' + 2 =>
      unfold buildBankRange
      dsimp only
      let half := (len' + 2) / 2
      have hhalfLt : half < len' + 2 := by omega
      have hremLt : len' + 2 - half < len' + 2 := by omega
      obtain ⟨hext1,hsz1,hspec1⟩ := ih half hhalfLt b hD hE heD heE lo
      have hD1 : iData < (buildBankRange b iData iEmpty K lo half).1.nodes.size :=
        Nat.lt_of_lt_of_le hD hext1.1
      have hE1 : iEmpty < (buildBankRange b iData iEmpty K lo half).1.nodes.size :=
        Nat.lt_of_lt_of_le hE hext1.1
      have heD1 : ((buildBankRange b iData iEmpty K lo half).1.finish iData).eval env =
          finitePattern (PlanarIndex.data high) := by
        rw [eval_of_dagExt hext1 env iData hD]; exact heD
      have heE1 : ((buildBankRange b iData iEmpty K lo half).1.finish iEmpty).eval env = emptyConfig := by
        rw [eval_of_dagExt hext1 env iEmpty hE]; exact heE
      obtain ⟨hext2,hsz2,hspec2⟩ := ih (len' + 2 - half) hremLt _ hD1 hE1 heD1 heE1 (lo + half)
      have hL2 : (buildBankRange b iData iEmpty K lo half).2 <
          (buildBankRange (buildBankRange b iData iEmpty K lo half).1 iData iEmpty K (lo + half) (len' + 2 - half)).1.nodes.size :=
        Nat.lt_of_lt_of_le hsz1 hext2.1
      obtain ⟨hext3,hsz3,hev3⟩ := evalAt_addPar _ _ _ hL2 hsz2 env
      refine ⟨(hext1.trans hext2).trans hext3, hsz3, fun p => ?_⟩
      rw [hev3,merge,Bool.or_eq_true,eval_of_dagExt hext2 env _ hsz1,hspec1 p,hspec2 p]
      constructor
      · rintro (⟨j,k,h1,h2,h3,h4,h5⟩ | ⟨j,k,h1,h2,h3,h4,h5⟩)
        · exact ⟨j,k,by omega,by omega,h3,h4,h5⟩
        · exact ⟨j,k,by omega,by omega,h3,h4,h5⟩
      · rintro ⟨j,k,h1,h2,h3,h4,h5⟩
        by_cases hj : j < lo + half
        · exact Or.inl ⟨j,k,h1,hj,h3,h4,h5⟩
        · exact Or.inr ⟨j,k,by omega,by omega,h3,h4,h5⟩

/-- Exact extensional equivalence between our shared 1-leaf `indexBankDag` and
    Round 1's `PlanarIndex.grid high H K bits`, for ALL `H, K : Nat` and ALL
    $2^{HK}$ bit assignments `bits : Fin H → Fin K → Bool`! -/
theorem indexBankDag_eval (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool) :
    (indexBankDag high H K).eval (packEnv bits) = PlanarIndex.grid high H K bits := by
  let b0 := DagBuilder.empty high
  obtain ⟨hext1,hE1,hevE1⟩ := evalAt_addEmpty b0 (packEnv bits)
  let b1 := b0.addEmpty.1
  let iE := b0.addEmpty.2
  obtain ⟨hext2,hD2,hevD2⟩ := evalAt_addCarrier b1 (dataCarrier high) (packEnv bits)
  let b2 := (b1.addCarrier (dataCarrier high)).1
  let iD := (b1.addCarrier (dataCarrier high)).2
  have hE2 : iE < b2.nodes.size := Nat.lt_of_lt_of_le hE1 hext2.1
  have hevE2 : (b2.finish iE).eval (packEnv bits) = emptyConfig := by
    rw [eval_of_dagExt hext2 (packEnv bits) iE hE1]; exact hevE1
  have hevD2' : (b2.finish iD).eval (packEnv bits) = finitePattern (PlanarIndex.data high) := by
    rw [hevD2,eval_dataCarrier]
  obtain ⟨_,_,hspec⟩ := buildBankRange_spec b2 iD iE K hD2 hE2 (packEnv bits) hevD2' hevE2 H 0
  funext p
  apply Bool.eq_iff_iff.mpr
  change ((buildBankRange b2 iD iE K 0 H).1.finish (buildBankRange b2 iD iE K 0 H).2).eval (packEnv bits) p = true ↔ _
  rw [hspec p,PlanarIndex.grid,PlanarIndex.layer_iff]
  constructor
  · rintro ⟨j,k,_,hj,hk,hbit,hp⟩
    let jF : Fin H := ⟨j, by omega⟩
    let kF : Fin K := ⟨k, hk⟩
    have hpb : bits jF kF = true := by
      have := packEnv_at bits jF kF
      change packEnv bits (j * K + k) = bits jF kF at this
      rw [← this]; exact hbit
    refine ⟨jF, List.mem_ofFn.mpr ⟨jF,rfl⟩, ?_⟩
    rw [shift,PlanarIndex.lane,PlanarIndex.layer_iff]
    refine ⟨kF, List.mem_ofFn.mpr ⟨kF,rfl⟩, ?_⟩
    simp only [PlanarIndex.optional,hpb,ite_true,PlanarIndex.packet,shift]
    have hsub : sub (sub p (0, 16 * (j : Int))) (-24 * (k : Int), 0) =
        sub p (-24 * (k : Int), 16 * (j : Int)) := by
      apply Prod.ext <;> simp [sub] <;> omega
    rw [hsub]; exact hp
  · rintro ⟨jF,_,hlane⟩
    rw [shift,PlanarIndex.lane,PlanarIndex.layer_iff] at hlane
    obtain ⟨kF,_,hopt⟩ := hlane
    cases hbit : bits jF kF
    · simp [PlanarIndex.optional,hbit,emptyConfig] at hopt
    · simp only [PlanarIndex.optional,hbit,ite_true,PlanarIndex.packet,shift] at hopt
      have hsub : sub (sub p (0, 16 * (jF.val : Int))) (-24 * (kF.val : Int), 0) =
          sub p (-24 * (kF.val : Int), 16 * (jF.val : Int)) := by
        apply Prod.ext <;> simp [sub] <;> omega
      rw [hsub] at hopt
      refine ⟨jF.val,kF.val,Nat.zero_le _,by omega,kF.isLt,?_,hopt⟩
      rw [packEnv_at bits jF kF,hbit]

/-! ### Universal Admission Proof for `indexBankDag high H K` (ALL `H, K : Nat`!) -/

private structure BoxEnv {high : Bool} (b : DagBuilder high) where
  boxes : Array ConeBox
  hsz : boxes.size = b.nodes.size
  hval : ∀ (i : Nat) (hi : i < b.nodes.size),
    boxStep boxes i b.nodes[i] = some (boxes[i]'(hsz ▸ hi))

private theorem boxStep_push_local {high : Bool} (boxes : Array ConeBox) (B : ConeBox)
    (i : Nat) (hi : i ≤ boxes.size) (op : DagOp high) :
    boxStep (boxes.push B) i op = boxStep boxes i op := by
  cases op with
  | empty => rfl
  | carrier _ => rfl
  | reaction _ => rfl
  | trans d a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := by omega
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | sym f a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := by omega
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | advance dt a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := by omega
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | par a c =>
    dsimp only [boxStep]
    by_cases hab : a < i ∧ c < i
    · have ha1 : a < boxes.size := by omega
      have hc1 : c < boxes.size := by omega
      have ha2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      have hc2 : c < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨hab.1,hab.2,ha2,hc2⟩,dif_pos ⟨hab.1,hab.2,ha1,hc1⟩,
          Array.getElem_push_lt ha1,Array.getElem_push_lt hc1]
    · rw [dif_neg (fun h => hab ⟨h.1,h.2.1⟩),dif_neg (fun h => hab ⟨h.1,h.2.1⟩)]
  | array1D ax n step phaseStep a =>
    dsimp only [boxStep]
    by_cases ha : a < i
    · have h1 : a < boxes.size := by omega
      have h2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨ha,h2⟩,dif_pos ⟨ha,h1⟩,Array.getElem_push_lt h1]
    · rw [dif_neg (fun h => ha h.1),dif_neg (fun h => ha h.1)]
  | cond v a c =>
    dsimp only [boxStep]
    by_cases hab : a < i ∧ c < i
    · have ha1 : a < boxes.size := by omega
      have hc1 : c < boxes.size := by omega
      have ha2 : a < (boxes.push B).size := by rw [Array.size_push]; omega
      have hc2 : c < (boxes.push B).size := by rw [Array.size_push]; omega
      rw [dif_pos ⟨hab.1,hab.2,ha2,hc2⟩,dif_pos ⟨hab.1,hab.2,ha1,hc1⟩,
          Array.getElem_push_lt ha1,Array.getElem_push_lt hc1]
    · rw [dif_neg (fun h => hab ⟨h.1,h.2.1⟩),dif_neg (fun h => hab ⟨h.1,h.2.1⟩)]

private def BoxEnv.pushBox {high : Bool} {b : DagBuilder high} (E : BoxEnv b)
    (op : DagOp high) (B : ConeBox) (hstep : boxStep E.boxes b.nodes.size op = some B) :
    BoxEnv (b.push op).1 where
  boxes := E.boxes.push B
  hsz := by simp [DagBuilder.push,E.hsz]
  hval := by
    intro i hi
    simp only [DagBuilder.push,Array.size_push] at hi
    by_cases hlt : i < b.nodes.size
    · have hb : i < E.boxes.size := E.hsz ▸ hlt
      simp only [DagBuilder.push]
      rw [Array.getElem_push_lt hlt,Array.getElem_push_lt hb,boxStep_push_local E.boxes B i (by omega)]
      exact E.hval i hlt
    · have heq : i = b.nodes.size := by omega
      subst heq
      simp only [DagBuilder.push]
      rw [Array.getElem_push_eq]
      have hlast : (E.boxes.push B)[b.nodes.size]'(by rw [Array.size_push,E.hsz]; omega) = B := by
        simp [Array.getElem_push,E.hsz]
      rw [hlast,boxStep_push_local E.boxes B b.nodes.size (by rw [E.hsz]; exact Nat.le_refl _)]
      exact hstep

private def nodeCache {high : Bool} : (op : DagOp high) →
    { arr : Array Mask // ∀ c, op = .carrier c →
      ∀ (s : Nat) (hs : s < arr.size),
        maskConfig arr[s] = evolve (rasterRule high) s (maskConfig c.carrier.seed) }
  | .carrier c =>
    let fr := c.buildPhaseFrames (quiet high)
    ⟨fr.1, fun c' heq => by injection heq with hc; subst hc; exact fr.2⟩
  | .empty => ⟨#[], fun _ h => by contradiction⟩
  | .reaction _ => ⟨#[], fun _ h => by contradiction⟩
  | .trans _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .sym _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .advance _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .par _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .array1D _ _ _ _ _ => ⟨#[], fun _ h => by contradiction⟩
  | .cond _ _ _ => ⟨#[], fun _ h => by contradiction⟩

private def BoxEnv.toAdmitted {high : Bool} {b : DagBuilder high} (E : BoxEnv b)
    (root : Nat) (hroot : root < b.nodes.size) : AdmittedDAG high :=
  let cache := b.nodes.map (fun op => (nodeCache op).1)
  have hcsz : cache.size = b.nodes.size := Array.size_map ..
  have hce : ∀ (i : Nat) (hi : i < b.nodes.size) (c : DynPlaced (rasterRule high)),
      b.nodes[i] = .carrier c →
      ∀ (s : Nat) (hs : s < (cache[i]'(hcsz ▸ hi)).size),
        maskConfig (cache[i]'(hcsz ▸ hi))[s] =
          evolve (rasterRule high) s (maskConfig c.carrier.seed) := by
    intro i hi c hop s hs
    have hget : cache[i]'(hcsz ▸ hi) = (nodeCache b.nodes[i]).1 := Array.getElem_map ..
    have hs' : s < (nodeCache b.nodes[i]).1.size := hget ▸ hs
    simpa [hget] using (nodeCache b.nodes[i]).2 c hop s hs'
  ⟨b.finish root, E.boxes, E.hsz, hroot, E.hval, cache, hcsz, hce⟩

private def BoxExt {high : Bool} {b1 b2 : DagBuilder high} (E1 : BoxEnv b1) (E2 : BoxEnv b2) : Prop :=
  ∃ hle : E1.boxes.size ≤ E2.boxes.size,
    ∀ (i : Nat) (hi : i < E1.boxes.size), E2.boxes[i]'(Nat.lt_of_lt_of_le hi hle) = E1.boxes[i]

private theorem BoxExt.refl {high : Bool} {b : DagBuilder high} (E : BoxEnv b) : BoxExt E E :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem BoxExt.trans {high : Bool} {b1 b2 b3 : DagBuilder high}
    {E1 : BoxEnv b1} {E2 : BoxEnv b2} {E3 : BoxEnv b3}
    (h12 : BoxExt E1 E2) (h23 : BoxExt E2 E3) : BoxExt E1 E3 := by
  obtain ⟨h1,e1⟩ := h12; obtain ⟨h2,e2⟩ := h23
  exact ⟨Nat.le_trans h1 h2, fun i hi => by rw [e2 i (Nat.lt_of_lt_of_le hi h1),e1 i hi]⟩

private theorem BoxExt.pushBox {high : Bool} {b : DagBuilder high} (E : BoxEnv b)
    (op : DagOp high) (B : ConeBox) (hstep : boxStep E.boxes b.nodes.size op = some B) :
    BoxExt E (E.pushBox op B hstep) :=
  ⟨by simp [BoxEnv.pushBox], fun i hi => Array.getElem_push_lt hi⟩

private theorem dataCarrier_coneBox_fields (high : Bool) :
    let B := (dataCarrier high).coneBox
    B.isEmpty = false ∧ B.denom = 4 ∧
    B.loX = -38 ∧ B.hiX = 4 ∧ B.vxLo = 2 ∧ B.vxHi = 2 ∧
    B.loY = 4 ∧ B.hiY = 20 ∧ B.vyLo = 0 ∧ B.vyHi = 0 := by
  cases high <;> decide

private theorem disjointForever_axX_gt {A B : ConeBox}
    (hAe : A.isEmpty = false) (hBe : B.isEmpty = false)
    (hAd : A.denom = 4) (hBd : B.denom = 4)
    (hsep : B.hiX + 12 ≤ A.loX) (hvel : B.vxHi ≤ A.vxLo) :
    ConeBox.disjointForever A B = true := by
  have hba : ConeBox.belowForeverAlong .axX B A = true := by
    unfold ConeBox.belowForeverAlong
    simp only [hAd,hBd,ConeBox.hiOf,ConeBox.loOf,ConeBox.vHiOf,ConeBox.vLoOf,
      ConeAxis.l1,Bool.and_eq_true,decide_eq_true_eq]
    omega
  unfold ConeBox.disjointForever
  simp [hAe,hBe,hba]

private theorem disjointForever_axY_lt {A B : ConeBox}
    (hAe : A.isEmpty = false) (hBe : B.isEmpty = false)
    (hAd : A.denom = 4) (hBd : B.denom = 4)
    (hsep : A.hiY + 12 ≤ B.loY) (hvel : A.vyHi ≤ B.vyLo) :
    ConeBox.disjointForever A B = true := by
  have hab : ConeBox.belowForeverAlong .axY A B = true := by
    unfold ConeBox.belowForeverAlong
    simp only [hAd,hBd,ConeBox.hiOf,ConeBox.loOf,ConeBox.vHiOf,ConeBox.vLoOf,
      ConeAxis.l1,Bool.and_eq_true,decide_eq_true_eq]
    omega
  unfold ConeBox.disjointForever
  simp [hAe,hBe,hab]

private theorem union_denom4_fields {A B : ConeBox}
    (hAe : A.isEmpty = false) (hBe : B.isEmpty = false)
    (hAd : A.denom = 4) (hBd : B.denom = 4) :
    let U := A.union B
    U.isEmpty = false ∧ U.denom = 4 ∧
    U.loX = min A.loX B.loX ∧ U.hiX = max A.hiX B.hiX ∧
    U.vxLo = min A.vxLo B.vxLo ∧ U.vxHi = max A.vxHi B.vxHi ∧
    U.loY = min A.loY B.loY ∧ U.hiY = max A.hiY B.hiY ∧
    U.vyLo = min A.vyLo B.vyLo ∧ U.vyHi = max A.vyHi B.vyHi := by
  have hD : Nat.lcm 4 4 = 4 := by decide
  have h44 : (4 : Nat) / 4 = 1 := by decide
  unfold ConeBox.union
  simp [hAe,hBe,hAd,hBd,hD,h44,ConeBox.mkOf,ConeBox.loOf,ConeBox.hiOf,ConeBox.vLoOf,ConeBox.vHiOf]

private theorem BoxEnv.get_push_eq {high : Bool} {b : DagBuilder high} (E : BoxEnv b)
    (op : DagOp high) (B : ConeBox) (hstep : boxStep E.boxes b.nodes.size op = some B)
    (h : (b.push op).2 < (E.pushBox op B hstep).boxes.size) :
    (E.pushBox op B hstep).boxes[(b.push op).2]'h = B := by
  have heq : (b.push op).2 = E.boxes.size := by simp [DagBuilder.push,E.hsz]
  simp [BoxEnv.pushBox,heq]

private def LaneFields (j lo len : Nat) (B : ConeBox) : Prop :=
  B.isEmpty = false ∧ B.denom = 4 ∧
  B.loX = -96 * ((lo + len - 1 : Nat) : Int) - 38 ∧
  B.hiX = -96 * (lo : Int) + 4 ∧
  B.vxLo = 2 ∧ B.vxHi = 2 ∧
  B.loY = 64 * (j : Int) + 4 ∧ B.hiY = 64 * (j : Int) + 20 ∧
  B.vyLo = 0 ∧ B.vyHi = 0

private def BankFields (lo len : Nat) (B : ConeBox) : Prop :=
  B.isEmpty = false ∧ B.denom = 4 ∧
  B.loY = 64 * (lo : Int) + 4 ∧ B.hiY = 64 * ((lo + len - 1 : Nat) : Int) + 20 ∧
  B.vyLo = 0 ∧ B.vyHi = 0

private theorem lane_singleton_fields (high : Bool) (j lo : Nat) :
    LaneFields j lo 1 ((dataCarrier high).coneBox.translate (-24 * (lo : Int), 16 * (j : Int))) := by
  rcases dataCarrier_coneBox_fields high with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  unfold LaneFields ConeBox.translate
  rw [h1]
  simp only [Bool.false_eq_true,ite_false,ConeBox.mkOf,ConeBox.loOf,ConeBox.hiOf,
    ConeBox.vLoOf,ConeBox.vHiOf,ConeAxis.dot]
  rw [h2,h3,h4,h5,h6,h7,h8,h9,h10]
  refine ⟨trivial,rfl,by omega,by omega,rfl,rfl,by omega,by omega,rfl,rfl⟩

private theorem lane_par_step {BL BR : ConeBox} {j lo half rem : Nat}
    (hh : half ≠ 0) (hr : rem ≠ 0)
    (hL : LaneFields j lo half BL) (hR : LaneFields j (lo + half) rem BR) :
    ConeBox.disjointForever BL BR = true ∧ LaneFields j lo (half + rem) (BL.union BR) := by
  rcases hL with ⟨l1,l2,l3,l4,l5,l6,l7,l8,l9,l10⟩
  rcases hR with ⟨r1,r2,r3,r4,r5,r6,r7,r8,r9,r10⟩
  have hdisj : ConeBox.disjointForever BL BR = true :=
    disjointForever_axX_gt l1 r1 l2 r2 (by omega) (by omega)
  rcases union_denom4_fields l1 r1 l2 r2 with ⟨u1,u2,u3,u4,u5,u6,u7,u8,u9,u10⟩
  exact ⟨hdisj, u1, u2, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

private theorem bank_par_step {BL BR : ConeBox} {lo half rem : Nat}
    (hh : half ≠ 0) (hr : rem ≠ 0)
    (hL : BankFields lo half BL) (hR : BankFields (lo + half) rem BR) :
    ConeBox.disjointForever BL BR = true ∧ BankFields lo (half + rem) (BL.union BR) := by
  rcases hL with ⟨l1,l2,l3,l4,l5,l6⟩
  rcases hR with ⟨r1,r2,r3,r4,r5,r6⟩
  have hdisj : ConeBox.disjointForever BL BR = true :=
    disjointForever_axY_lt l1 r1 l2 r2 (by omega) (by omega)
  rcases union_denom4_fields l1 r1 l2 r2 with ⟨u1,u2,_,_,_,_,u7,u8,u9,u10⟩
  exact ⟨hdisj, u1, u2, by omega, by omega, by omega, by omega⟩

private structure LaneBoxRes {high : Bool} (b : DagBuilder high) (E : BoxEnv b)
    (iData iEmpty j K lo len : Nat) where
  bOut : DagBuilder high
  root : Nat
  heq : (bOut, root) = buildLaneRange b iData iEmpty j K lo len
  env : BoxEnv bOut
  ext : BoxExt E env
  hroot : root < bOut.nodes.size
  hfields :
    let B := env.boxes[root]'(env.hsz ▸ hroot)
    if len = 0 then B.isEmpty = true else LaneFields j lo len B

private def buildLaneRange_box {high : Bool} (b : DagBuilder high) (E : BoxEnv b)
    (iData iEmpty j K : Nat)
    (hD : iData < b.nodes.size) (hE : iEmpty < b.nodes.size)
    (hBD : E.boxes[iData]'(E.hsz ▸ hD) = (dataCarrier high).coneBox)
    (hBE : (E.boxes[iEmpty]'(E.hsz ▸ hE)).isEmpty = true) :
    (lo len : Nat) → LaneBoxRes b E iData iEmpty j K lo len
  | lo, 0 =>
    have heq0 : (b, iEmpty) = buildLaneRange b iData iEmpty j K lo 0 := by
      unfold buildLaneRange; rfl
    ⟨b, iEmpty, heq0, E, BoxExt.refl E, hE,
      by simp only [ite_true]; exact hBE⟩
  | lo, 1 =>
    let d : Point := (-24 * (lo : Int), 16 * (j : Int))
    let b1 := (b.addTrans d iData).1
    let iSh := (b.addTrans d iData).2
    have hD_E : iData < E.boxes.size := E.hsz ▸ hD
    let Bsh := (E.boxes[iData]'hD_E).translate d
    have hstep1 : boxStep E.boxes b.nodes.size (.trans d iData) = some Bsh := by
      simp [boxStep,hD,hD_E,Bsh]
    let E1 := E.pushBox (.trans d iData) Bsh hstep1
    have hext1 : BoxExt E E1 := BoxExt.pushBox E (.trans d iData) Bsh hstep1
    have hSh1 : iSh < b1.nodes.size := by simp [b1,iSh,DagBuilder.addTrans,DagBuilder.push]
    have hE1 : iEmpty < b1.nodes.size := by simp [b1,DagBuilder.addTrans,DagBuilder.push]; omega
    have hSh_E1 : iSh < E1.boxes.size := E1.hsz ▸ hSh1
    have hE_E1 : iEmpty < E1.boxes.size := E1.hsz ▸ hE1
    have hBsh_get : E1.boxes[iSh]'hSh_E1 = Bsh := E.get_push_eq (.trans d iData) Bsh hstep1 hSh_E1
    have hBE1 : (E1.boxes[iEmpty]'hE_E1).isEmpty = true := by
      rw [hext1.2 iEmpty (E.hsz ▸ hE)]; exact hBE
    let Bcond := (E1.boxes[iSh]'hSh_E1).union (E1.boxes[iEmpty]'hE_E1)
    have hstep2 : boxStep E1.boxes b1.nodes.size (.cond (j * K + lo) iSh iEmpty) = some Bcond := by
      simp [boxStep,hSh1,hE1,hSh_E1,hE_E1,Bcond]
    let E2 := E1.pushBox (.cond (j * K + lo) iSh iEmpty) Bcond hstep2
    have hext2 : BoxExt E1 E2 := BoxExt.pushBox E1 (.cond (j * K + lo) iSh iEmpty) Bcond hstep2
    have hroot2 : (b1.addCond (j * K + lo) iSh iEmpty).2 < (b1.addCond (j * K + lo) iSh iEmpty).1.nodes.size := by
      simp [DagBuilder.addCond,DagBuilder.push]
    have hBcond_eq : Bcond = Bsh := by
      unfold Bcond
      rw [hBsh_get]
      unfold ConeBox.union
      have hdf := dataCarrier_coneBox_fields high
      have hBsh_ne : Bsh.isEmpty = false := by
        unfold Bsh ConeBox.translate; rw [hBD,hdf.1]; rfl
      simp [hBsh_ne,hBE1]
    ⟨(b1.addCond (j * K + lo) iSh iEmpty).1, (b1.addCond (j * K + lo) iSh iEmpty).2,
      by unfold buildLaneRange; rfl,
      E2, hext1.trans hext2, hroot2, by
      simp only [Nat.one_ne_zero,ite_false]
      have hget2 : E2.boxes[(b1.addCond (j * K + lo) iSh iEmpty).2]'(E2.hsz ▸ hroot2) = Bsh := by
        rw [← hBcond_eq]
        exact E1.get_push_eq (.cond (j * K + lo) iSh iEmpty) Bcond hstep2 (E2.hsz ▸ hroot2)
      rw [hget2]
      change LaneFields j lo 1 ((E.boxes[iData]'hD_E).translate d)
      rw [hBD]
      exact lane_singleton_fields high j lo⟩
  | lo, len' + 2 =>
    let half := (len' + 2) / 2
    have hhalfPos : half ≠ 0 := by omega
    have hremPos : len' + 2 - half ≠ 0 := by omega
    have hsum : half + (len' + 2 - half) = len' + 2 := by omega
    let res1 := buildLaneRange_box b E iData iEmpty j K hD hE hBD hBE lo half
    have hD1 : iData < res1.bOut.nodes.size := by
      have := res1.ext.1; rw [E.hsz,res1.env.hsz] at this; exact Nat.lt_of_lt_of_le hD this
    have hE1 : iEmpty < res1.bOut.nodes.size := by
      have := res1.ext.1; rw [E.hsz,res1.env.hsz] at this; exact Nat.lt_of_lt_of_le hE this
    have hBD1 : res1.env.boxes[iData]'(res1.env.hsz ▸ hD1) = (dataCarrier high).coneBox := by
      rw [res1.ext.2 iData (E.hsz ▸ hD)]; exact hBD
    have hBE1 : (res1.env.boxes[iEmpty]'(res1.env.hsz ▸ hE1)).isEmpty = true := by
      rw [res1.ext.2 iEmpty (E.hsz ▸ hE)]; exact hBE
    let res2 := buildLaneRange_box res1.bOut res1.env iData iEmpty j K hD1 hE1 hBD1 hBE1 (lo + half) (len' + 2 - half)
    have hL2 : res1.root < res2.bOut.nodes.size := by
      have := res2.ext.1; rw [res1.env.hsz,res2.env.hsz] at this
      exact Nat.lt_of_lt_of_le res1.hroot this
    have hR2 : res2.root < res2.bOut.nodes.size := res2.hroot
    have hL_E2 : res1.root < res2.env.boxes.size := res2.env.hsz ▸ hL2
    have hR_E2 : res2.root < res2.env.boxes.size := res2.env.hsz ▸ hR2
    have hBL_eq : res2.env.boxes[res1.root]'hL_E2 = res1.env.boxes[res1.root]'(res1.env.hsz ▸ res1.hroot) :=
      res2.ext.2 res1.root (res1.env.hsz ▸ res1.hroot)
    let BL := res2.env.boxes[res1.root]'hL_E2
    let BR := res2.env.boxes[res2.root]'hR_E2
    have hf1 : LaneFields j lo half BL := by
      have h := res1.hfields
      simp only [hhalfPos,ite_false] at h
      change LaneFields j lo half (res2.env.boxes[res1.root]'hL_E2)
      rw [hBL_eq]; exact h
    have hf2 : LaneFields j (lo + half) (len' + 2 - half) BR := by
      have h := res2.hfields
      simp only [hremPos,ite_false] at h
      exact h
    have hpar := lane_par_step hhalfPos hremPos hf1 hf2
    let Bpar := BL.union BR
    have hstep : boxStep res2.env.boxes res2.bOut.nodes.size (.par res1.root res2.root) = some Bpar := by
      simp [boxStep,hL2,hR2,hL_E2,hR_E2,BL,BR,hpar.1,Bpar]
    let E3 := res2.env.pushBox (.par res1.root res2.root) Bpar hstep
    have hext3 : BoxExt res2.env E3 := BoxExt.pushBox res2.env (.par res1.root res2.root) Bpar hstep
    have hroot3 : (res2.bOut.addPar res1.root res2.root).2 < (res2.bOut.addPar res1.root res2.root).1.nodes.size := by
      simp [DagBuilder.addPar,DagBuilder.push]
    ⟨(res2.bOut.addPar res1.root res2.root).1, (res2.bOut.addPar res1.root res2.root).2,
      by unfold buildLaneRange
         dsimp only
         rw [← res1.heq,← res2.heq],
      E3, (res1.ext.trans res2.ext).trans hext3, hroot3, by
      have hne0 : len' + 2 ≠ 0 := by omega
      simp only [hne0,ite_false]
      have hget3 : E3.boxes[(res2.bOut.addPar res1.root res2.root).2]'(E3.hsz ▸ hroot3) = Bpar :=
        res2.env.get_push_eq (.par res1.root res2.root) Bpar hstep (E3.hsz ▸ hroot3)
      rw [hget3]
      have hres := hpar.2
      rw [hsum] at hres
      exact hres⟩
termination_by _ len => len

private structure BankBoxRes {high : Bool} (b : DagBuilder high) (E : BoxEnv b)
    (iData iEmpty K lo len : Nat) where
  bOut : DagBuilder high
  root : Nat
  heq : (bOut, root) = buildBankRange b iData iEmpty K lo len
  env : BoxEnv bOut
  ext : BoxExt E env
  hroot : root < bOut.nodes.size
  hfields :
    let B := env.boxes[root]'(env.hsz ▸ hroot)
    if len = 0 ∨ K = 0 then B.isEmpty = true else BankFields lo len B

private def buildBankRange_box {high : Bool} (b : DagBuilder high) (E : BoxEnv b)
    (iData iEmpty K : Nat)
    (hD : iData < b.nodes.size) (hE : iEmpty < b.nodes.size)
    (hBD : E.boxes[iData]'(E.hsz ▸ hD) = (dataCarrier high).coneBox)
    (hBE : (E.boxes[iEmpty]'(E.hsz ▸ hE)).isEmpty = true) :
    (lo len : Nat) → BankBoxRes b E iData iEmpty K lo len
  | lo, 0 =>
    have heq0 : (b, iEmpty) = buildBankRange b iData iEmpty K lo 0 := by
      unfold buildBankRange; rfl
    ⟨b, iEmpty, heq0, E, BoxExt.refl E, hE,
      by simp only [true_or,ite_true]; exact hBE⟩
  | lo, 1 =>
    let res := buildLaneRange_box b E iData iEmpty lo K hD hE hBD hBE 0 K
    ⟨res.bOut, res.root,
      by unfold buildBankRange; exact res.heq,
      res.env, res.ext, res.hroot, by
      have hf := res.hfields
      by_cases hK : K = 0
      · simp only [hK,or_true,ite_true]
        simpa [hK] using hf
      · simp only [Nat.one_ne_zero,hK,or_self,ite_false]
        simp only [hK,ite_false] at hf
        rcases hf with ⟨f1,f2,_,_,_,_,f7,f8,f9,f10⟩
        exact ⟨f1,f2,f7,by rw [Nat.add_sub_cancel]; exact f8,f9,f10⟩⟩
  | lo, len' + 2 =>
    let half := (len' + 2) / 2
    have hhalfPos : half ≠ 0 := by omega
    have hremPos : len' + 2 - half ≠ 0 := by omega
    have hsum : half + (len' + 2 - half) = len' + 2 := by omega
    let res1 := buildBankRange_box b E iData iEmpty K hD hE hBD hBE lo half
    have hD1 : iData < res1.bOut.nodes.size := by
      have := res1.ext.1; rw [E.hsz,res1.env.hsz] at this; exact Nat.lt_of_lt_of_le hD this
    have hE1 : iEmpty < res1.bOut.nodes.size := by
      have := res1.ext.1; rw [E.hsz,res1.env.hsz] at this; exact Nat.lt_of_lt_of_le hE this
    have hBD1 : res1.env.boxes[iData]'(res1.env.hsz ▸ hD1) = (dataCarrier high).coneBox := by
      rw [res1.ext.2 iData (E.hsz ▸ hD)]; exact hBD
    have hBE1 : (res1.env.boxes[iEmpty]'(res1.env.hsz ▸ hE1)).isEmpty = true := by
      rw [res1.ext.2 iEmpty (E.hsz ▸ hE)]; exact hBE
    let res2 := buildBankRange_box res1.bOut res1.env iData iEmpty K hD1 hE1 hBD1 hBE1 (lo + half) (len' + 2 - half)
    have hL2 : res1.root < res2.bOut.nodes.size := by
      have := res2.ext.1; rw [res1.env.hsz,res2.env.hsz] at this
      exact Nat.lt_of_lt_of_le res1.hroot this
    have hR2 : res2.root < res2.bOut.nodes.size := res2.hroot
    have hL_E2 : res1.root < res2.env.boxes.size := res2.env.hsz ▸ hL2
    have hR_E2 : res2.root < res2.env.boxes.size := res2.env.hsz ▸ hR2
    have hBL_eq : res2.env.boxes[res1.root]'hL_E2 = res1.env.boxes[res1.root]'(res1.env.hsz ▸ res1.hroot) :=
      res2.ext.2 res1.root (res1.env.hsz ▸ res1.hroot)
    let BL := res2.env.boxes[res1.root]'hL_E2
    let BR := res2.env.boxes[res2.root]'hR_E2
    have hdisj : ConeBox.disjointForever BL BR = true := by
      by_cases hK : K = 0
      · have h1 := res1.hfields
        simp only [hK,or_true,ite_true] at h1
        have hBLe : BL.isEmpty = true := by
          change (res2.env.boxes[res1.root]'hL_E2).isEmpty = true
          rw [hBL_eq]; exact h1
        unfold ConeBox.disjointForever
        simp [hBLe]
      · have h1 := res1.hfields
        have h2 := res2.hfields
        simp only [hhalfPos,hremPos,hK,or_self,ite_false] at h1 h2
        have hf1 : BankFields lo half BL := by
          change BankFields lo half (res2.env.boxes[res1.root]'hL_E2)
          rw [hBL_eq]; exact h1
        exact (bank_par_step hhalfPos hremPos hf1 h2).1
    let Bpar := BL.union BR
    have hstep : boxStep res2.env.boxes res2.bOut.nodes.size (.par res1.root res2.root) = some Bpar := by
      simp [boxStep,hL2,hR2,hL_E2,hR_E2,BL,BR,hdisj,Bpar]
    let E3 := res2.env.pushBox (.par res1.root res2.root) Bpar hstep
    have hext3 : BoxExt res2.env E3 := BoxExt.pushBox res2.env (.par res1.root res2.root) Bpar hstep
    have hroot3 : (res2.bOut.addPar res1.root res2.root).2 < (res2.bOut.addPar res1.root res2.root).1.nodes.size := by
      simp [DagBuilder.addPar,DagBuilder.push]
    ⟨(res2.bOut.addPar res1.root res2.root).1, (res2.bOut.addPar res1.root res2.root).2,
      by unfold buildBankRange
         dsimp only
         rw [← res1.heq,← res2.heq],
      E3, (res1.ext.trans res2.ext).trans hext3, hroot3, by
      have hget3 : E3.boxes[(res2.bOut.addPar res1.root res2.root).2]'(E3.hsz ▸ hroot3) = Bpar :=
        res2.env.get_push_eq (.par res1.root res2.root) Bpar hstep (E3.hsz ▸ hroot3)
      by_cases hK : K = 0
      · simp only [hK,or_true,ite_true]
        rw [hget3]
        have h1 := res1.hfields
        have h2 := res2.hfields
        simp only [hK,or_true,ite_true] at h1 h2
        have hBLe : BL.isEmpty = true := by
          change (res2.env.boxes[res1.root]'hL_E2).isEmpty = true
          rw [hBL_eq]; exact h1
        have hBRe : BR.isEmpty = true := h2
        unfold Bpar ConeBox.union
        simp [hBLe,hBRe]
      · have hne0 : len' + 2 ≠ 0 := by omega
        simp only [hne0,hK,or_self,ite_false]
        rw [hget3]
        have h1 := res1.hfields
        have h2 := res2.hfields
        simp only [hhalfPos,hremPos,hK,or_self,ite_false] at h1 h2
        have hf1 : BankFields lo half BL := by
          change BankFields lo half (res2.env.boxes[res1.root]'hL_E2)
          rw [hBL_eq]; exact h1
        have hres := (bank_par_step hhalfPos hremPos hf1 h2).2
        rw [hsum] at hres
        exact hres⟩
termination_by _ len => len

/-- Total, guaranteed-succeeding computable compiler from ANY dimensions `(H, K)`
    into a causally admitted shared 1-leaf `AdmittedDAG` representing the ENTIRE
    $2^{HK}$-state `PlanarIndex.grid high H K` family! -/
def compileIndexBank (high : Bool) (H K : Nat) : AdmittedDAG high :=
  let b0 := DagBuilder.empty high
  let E0 : BoxEnv b0 := ⟨#[], rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  let b1 := b0.addEmpty.1
  let iE := b0.addEmpty.2
  let E1 := E0.pushBox .empty ConeBox.empty rfl
  let b2 := (b1.addCarrier (dataCarrier high)).1
  let iD := (b1.addCarrier (dataCarrier high)).2
  let E2 := E1.pushBox (.carrier (dataCarrier high)) (dataCarrier high).coneBox rfl
  have hD2 : iD < b2.nodes.size := by simp [b2,iD,b1,b0,DagBuilder.empty,DagBuilder.addEmpty,DagBuilder.addCarrier,DagBuilder.push]
  have hE2 : iE < b2.nodes.size := by simp [b2,iE,b1,b0,DagBuilder.empty,DagBuilder.addEmpty,DagBuilder.addCarrier,DagBuilder.push]
  have hBD2 : E2.boxes[iD]'(E2.hsz ▸ hD2) = (dataCarrier high).coneBox := rfl
  have hBE2 : (E2.boxes[iE]'(E2.hsz ▸ hE2)).isEmpty = true := rfl
  let res := buildBankRange_box b2 E2 iD iE K hD2 hE2 hBD2 hBE2 0 H
  res.env.toAdmitted res.root res.hroot

theorem compileIndexBank_dag (high : Bool) (H K : Nat) :
    (compileIndexBank high H K).dag = indexBankDag high H K := by
  unfold compileIndexBank indexBankDag BoxEnv.toAdmitted
  dsimp only
  let b0 := DagBuilder.empty high
  let E0 : BoxEnv b0 := ⟨#[], rfl, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩
  let b1 := b0.addEmpty.1
  let iE := b0.addEmpty.2
  let E1 := E0.pushBox .empty ConeBox.empty rfl
  let b2 := (b1.addCarrier (dataCarrier high)).1
  let iD := (b1.addCarrier (dataCarrier high)).2
  let E2 := E1.pushBox (.carrier (dataCarrier high)) (dataCarrier high).coneBox rfl
  have hD2 : iD < b2.nodes.size := by simp [b2,iD,b1,b0,DagBuilder.empty,DagBuilder.addEmpty,DagBuilder.addCarrier,DagBuilder.push]
  have hE2 : iE < b2.nodes.size := by simp [b2,iE,b1,b0,DagBuilder.empty,DagBuilder.addEmpty,DagBuilder.addCarrier,DagBuilder.push]
  let res := buildBankRange_box b2 E2 iD iE K hD2 hE2 rfl rfl 0 H
  exact congrArg (fun p : DagBuilder high × Nat => p.1.finish p.2) res.heq

/-- Exact all-state semantic identity: for EVERY `H, K : Nat` and EVERY
    $H \times K$ bit matrix `bits`, `compileIndexBank high H K` evaluates to
    `PlanarIndex.grid high H K bits`! -/
theorem compileIndexBank_eval (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool) :
    (compileIndexBank high H K).eval (packEnv bits) = PlanarIndex.grid high H K bits := by
  unfold AdmittedDAG.eval
  rw [compileIndexBank_dag]
  exact indexBankDag_eval high H K bits

/-- Exact all-time $O(\log H + \log K)$-depth point query on ANY compiled
    $H \times K$ `PlanarIndex` memory bank at arbitrary tick `t ∈ ℕ` (up to $10^{50}$)! -/
theorem compileIndexBank_query (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (t : Nat) (p : Point) :
    ((compileIndexBank high H K).queryPoint (packEnv bits) t p).1 =
      evolve (rasterRule high) t (PlanarIndex.grid high H K bits) p := by
  rw [AdmittedDAG.queryPoint_exact,compileIndexBank_eval]

/-! ### High-Level Typed Compositional Synthesis Compiler (`Spec`) -/

/-- High-level typed compositional specification language for 2D cellular
    automaton circuits, grids, buses, reactions, binary-doubled arrays,
    and parameterized `PlanarIndex` memory banks. -/
inductive Spec (high : Bool) where
  | empty : Spec high
  | carrier : DynPlaced (rasterRule high) → Spec high
  | reaction : Reaction high → Spec high
  | place : Point → Spec high → Spec high
  | orient : Frame → Spec high → Spec high
  | advance : Nat → Spec high → Spec high
  | bus : ConeAxis → Nat → Point → Nat → Spec high → Spec high
  | grid2D : ConeAxis → Nat → Point → Nat → ConeAxis → Nat → Point → Nat → Spec high → Spec high
  | gated : Nat → Spec high → Spec high
  | choose : Nat → Spec high → Spec high → Spec high
  | par : Spec high → Spec high → Spec high
  | binaryDouble : Point → Nat → Spec high → Spec high
  | indexBank : Nat → Nat → Spec high
  | probedLane : Bool → Nat → Spec high

namespace Spec

/-- Compose an arbitrary list of sub-specifications into a right-associated
    parallel `Spec` tree. -/
def compose {high : Bool} : List (Spec high) → Spec high
  | [] => .empty
  | [x] => x
  | x :: xs => .par x (compose xs)

private def evalBinDouble (step : Point) : Nat → Config → Config
  | 0, X => X
  | d + 1, X =>
    evalBinDouble (2 * step.1, 2 * step.2) d (merge X (shift step X))

/-- Denotational infinite-plane semantics of a `Spec`. -/
def eval {high : Bool} (env : Nat → Bool) : Spec high → Config
  | .empty => emptyConfig
  | .carrier c => c.eval
  | .reaction R => R.eval
  | .place d s => shift d (eval env s)
  | .orient f s => (eval env s) ∘ f.read
  | .advance dt s => evolve (rasterRule high) dt (eval env s)
  | .bus _ n step phaseStep s => arrayConfig (rasterRule high) n step phaseStep (eval env s)
  | .grid2D _ n1 s1 p1 _ n2 s2 p2 s =>
      arrayConfig (rasterRule high) n2 s2 p2 (arrayConfig (rasterRule high) n1 s1 p1 (eval env s))
  | .gated v s => if env v then eval env s else emptyConfig
  | .choose v sT sF => if env v then eval env sT else eval env sF
  | .par s1 s2 => merge (eval env s1) (eval env s2)
  | .binaryDouble step depth s => evalBinDouble step depth (eval env s)
  | .indexBank H K => (indexBankDag high H K).eval env
  | .probedLane on k => PlanarIndex.reader high on k

/-- Compile a `Spec` into a shared `PlanarDAG`. -/
def buildDag {high : Bool} (b : DagBuilder high) : Spec high → DagBuilder high × Nat
  | .empty => b.addEmpty
  | .carrier c => b.addCarrier c
  | .reaction R => b.addReaction R
  | .place d s =>
    let (b1, i) := buildDag b s
    b1.addTrans d i
  | .orient f s =>
    let (b1, i) := buildDag b s
    b1.addSym f i
  | .advance dt s =>
    let (b1, i) := buildDag b s
    b1.addAdvance dt i
  | .bus ax n step phaseStep s =>
    let (b1, i) := buildDag b s
    b1.addArray1D ax n step phaseStep i
  | .grid2D ax1 n1 s1 p1 ax2 n2 s2 p2 s =>
    let (b1, i) := buildDag b s
    let (b2, i1) := b1.addArray1D ax1 n1 s1 p1 i
    b2.addArray1D ax2 n2 s2 p2 i1
  | .gated v s =>
    let (b1, iS) := buildDag b s
    let (b2, iE) := b1.addEmpty
    b2.addCond v iS iE
  | .choose v sT sF =>
    let (b1, iT) := buildDag b sT
    let (b2, iF) := buildDag b1 sF
    b2.addCond v iT iF
  | .par s1 s2 =>
    let (b1, i1) := buildDag b s1
    let (b2, i2) := buildDag b1 s2
    b2.addPar i1 i2
  | .binaryDouble step depth s =>
    let (b1, i) := buildDag b s
    b1.addBinaryDouble step depth i
  | .indexBank H K =>
    let (b1, iE) := b.addEmpty
    let (b2, iD) := b1.addCarrier (dataCarrier high)
    buildBankRange b2 iD iE K 0 H
  | .probedLane on k => b.addReaction (readerReaction high on k)

def toDAG {high : Bool} (s : Spec high) : PlanarDAG high :=
  let (b, r) := buildDag (DagBuilder.empty high) s
  b.finish r

private theorem addBinaryDouble_spec {high : Bool} (step : Point) (depth : Nat)
    (b : DagBuilder high) (cur : Nat) (hcur : cur < b.nodes.size) (env : Nat → Bool) :
    let res := b.addBinaryDouble step depth cur
    DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
    (res.1.finish res.2).eval env = evalBinDouble step depth ((b.finish cur).eval env) := by
  induction depth generalizing b cur step with
  | zero =>
    unfold DagBuilder.addBinaryDouble evalBinDouble
    exact ⟨DagExt.refl b, hcur, rfl⟩
  | succ d ih =>
    unfold DagBuilder.addBinaryDouble evalBinDouble
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := evalAt_addTrans b step cur hcur env
    have hcur1 : cur < (b.addTrans step cur).1.nodes.size := Nat.lt_of_lt_of_le hcur hext1.1
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addPar _ cur _ hcur1 hsz1 env
    obtain ⟨hext3,hsz3,hev3⟩ := ih (2 * step.1, 2 * step.2) _ _ hsz2
    refine ⟨(hext1.trans hext2).trans hext3, hsz3, ?_⟩
    rw [hev3,hev2,hev1,eval_of_dagExt hext1 env cur hcur]

private theorem buildDag_spec {high : Bool} (env : Nat → Bool) :
    ∀ (s : Spec high) (b : DagBuilder high),
      let res := buildDag b s
      DagExt b res.1 ∧ res.2 < res.1.nodes.size ∧
      (res.1.finish res.2).eval env = s.eval env := by
  intro s
  induction s with
  | empty => intro b; exact evalAt_addEmpty b env
  | carrier c => intro b; exact evalAt_addCarrier b c env
  | reaction R => intro b; exact evalAt_addReaction b R env
  | place d s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addTrans _ d _ hsz1 env
    exact ⟨hext1.trans hext2, hsz2, by rw [hev2,hev1]⟩
  | orient f s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addSym _ f _ hsz1 env
    exact ⟨hext1.trans hext2, hsz2, by rw [hev2,hev1]⟩
  | advance dt s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addAdvance _ dt _ hsz1 env
    exact ⟨hext1.trans hext2, hsz2, by rw [hev2,hev1]⟩
  | bus ax n step phaseStep s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addArray1D _ ax n step phaseStep _ hsz1 env
    exact ⟨hext1.trans hext2, hsz2, by rw [hev2,hev1]⟩
  | grid2D ax1 n1 s1 p1 ax2 n2 s2 p2 s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addArray1D _ ax1 n1 s1 p1 _ hsz1 env
    obtain ⟨hext3,hsz3,hev3⟩ := evalAt_addArray1D _ ax2 n2 s2 p2 _ hsz2 env
    exact ⟨(hext1.trans hext2).trans hext3, hsz3, by rw [hev3,hev2,hev1]⟩
  | gated v s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := evalAt_addEmpty _ env
    have hS2 : (buildDag b s).2 < ((buildDag b s).1.addEmpty).1.nodes.size :=
      Nat.lt_of_lt_of_le hsz1 hext2.1
    obtain ⟨hext3,hsz3,hev3⟩ := evalAt_addCond _ v _ _ hS2 hsz2 env
    refine ⟨(hext1.trans hext2).trans hext3, hsz3, ?_⟩
    rw [hev3,hev2,eval_of_dagExt hext2 env _ hsz1,hev1]
  | choose v sT sF ihT ihF =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ihT b
    obtain ⟨hext2,hsz2,hev2⟩ := ihF _
    have hT2 : (buildDag b sT).2 < (buildDag (buildDag b sT).1 sF).1.nodes.size :=
      Nat.lt_of_lt_of_le hsz1 hext2.1
    obtain ⟨hext3,hsz3,hev3⟩ := evalAt_addCond _ v _ _ hT2 hsz2 env
    refine ⟨(hext1.trans hext2).trans hext3, hsz3, ?_⟩
    rw [hev3,hev2,eval_of_dagExt hext2 env _ hsz1,hev1]
  | par s1 s2 ih1 ih2 =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih1 b
    obtain ⟨hext2,hsz2,hev2⟩ := ih2 _
    have h12 : (buildDag b s1).2 < (buildDag (buildDag b s1).1 s2).1.nodes.size :=
      Nat.lt_of_lt_of_le hsz1 hext2.1
    obtain ⟨hext3,hsz3,hev3⟩ := evalAt_addPar _ _ _ h12 hsz2 env
    refine ⟨(hext1.trans hext2).trans hext3, hsz3, ?_⟩
    rw [hev3,hev2,eval_of_dagExt hext2 env _ hsz1,hev1]
  | binaryDouble step depth s ih =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hsz1,hev1⟩ := ih b
    obtain ⟨hext2,hsz2,hev2⟩ := addBinaryDouble_spec step depth _ _ hsz1 env
    exact ⟨hext1.trans hext2, hsz2, by rw [hev2,hev1]⟩
  | indexBank H K =>
    intro b
    unfold buildDag eval
    dsimp only
    obtain ⟨hext1,hE1,hevE1⟩ := evalAt_addEmpty b env
    obtain ⟨hext2,hD2,hevD2⟩ := evalAt_addCarrier _ (dataCarrier high) env
    have hE2 : b.addEmpty.2 < (b.addEmpty.1.addCarrier (dataCarrier high)).1.nodes.size :=
      Nat.lt_of_lt_of_le hE1 hext2.1
    have hevE2 : ((b.addEmpty.1.addCarrier (dataCarrier high)).1.finish b.addEmpty.2).eval env = emptyConfig := by
      rw [eval_of_dagExt hext2 env _ hE1]; exact hevE1
    have hevD2' : ((b.addEmpty.1.addCarrier (dataCarrier high)).1.finish
        (b.addEmpty.1.addCarrier (dataCarrier high)).2).eval env =
        finitePattern (PlanarIndex.data high) := by
      rw [hevD2,eval_dataCarrier]
    obtain ⟨hext3,hsz3,hspec3⟩ := buildBankRange_spec _ _ _ K hD2 hE2 env hevD2' hevE2 H 0
    obtain ⟨hext01,hE01,hevE01⟩ := evalAt_addEmpty (DagBuilder.empty high) env
    obtain ⟨hext02,hD02,hevD02⟩ := evalAt_addCarrier _ (dataCarrier high) env
    have hE02 : (DagBuilder.empty high).addEmpty.2 <
        ((DagBuilder.empty high).addEmpty.1.addCarrier (dataCarrier high)).1.nodes.size :=
      Nat.lt_of_lt_of_le hE01 hext02.1
    have hevE02 : (((DagBuilder.empty high).addEmpty.1.addCarrier (dataCarrier high)).1.finish
        (DagBuilder.empty high).addEmpty.2).eval env = emptyConfig := by
      rw [eval_of_dagExt hext02 env _ hE01]; exact hevE01
    have hevD02' : (((DagBuilder.empty high).addEmpty.1.addCarrier (dataCarrier high)).1.finish
        ((DagBuilder.empty high).addEmpty.1.addCarrier (dataCarrier high)).2).eval env =
        finitePattern (PlanarIndex.data high) := by
      rw [hevD02,eval_dataCarrier]
    obtain ⟨_,_,hspec03⟩ := buildBankRange_spec _ _ _ K hD02 hE02 env hevD02' hevE02 H 0
    refine ⟨(hext1.trans hext2).trans hext3, hsz3, ?_⟩
    funext p
    apply Bool.eq_iff_iff.mpr
    rw [hspec3 p]
    unfold indexBankDag
    exact (hspec03 p).symm
  | probedLane on k =>
    intro b
    unfold buildDag eval
    obtain ⟨hext,hsz,hev⟩ := evalAt_addReaction b (readerReaction high on k) env
    exact ⟨hext, hsz, by rw [hev,eval_readerReaction]⟩

private def opLabel {high : Bool} : DagOp high → String
  | .empty => "empty"
  | .carrier _ => "carrier"
  | .reaction _ => "reaction"
  | .trans _ _ => "trans"
  | .sym _ _ => "sym"
  | .advance _ _ => "advance"
  | .par _ _ => "par"
  | .array1D _ _ _ _ _ => "array1D"
  | .cond _ _ _ => "cond"

private def diagnoseFailure {high : Bool} (dag : PlanarDAG high) : String :=
  let rec go (i : Nat) (acc : Array ConeBox) : String :=
    if h : i < dag.nodes.size then
      match boxStep acc i dag.nodes[i] with
      | some B => go (i + 1) (acc.push B)
      | none => s!"Causal admission failed at node {i} ({opLabel dag.nodes[i]})"
    else
      if dag.root < dag.nodes.size then "Causal admission failed"
      else s!"Invalid root index {dag.root} (nodes={dag.nodes.size})"
  termination_by dag.nodes.size - i
  go 0 #[]

/-- Typed compositional synthesis compiler: lowers any `Spec high` into a
    shared `PlanarDAG` and runs linear-time symbolic causal admission, returning
    either a kernel-certified `AdmittedDAG` or a structured diagnostic error. -/
def compile {high : Bool} (s : Spec high) : Except String (AdmittedDAG high) :=
  let dag := s.toDAG
  match dag.admit with
  | some A => .ok A
  | none => .error (diagnoseFailure dag)

/-- End-to-end compiler soundness: whenever `s.compile = .ok A`, `A` decodes
    to `s.eval env` for EVERY external environment `env : Nat → Bool`, and
    `A.queryPoint env t p` matches exact infinite-plane evolution at EVERY
    tick `t ∈ ℕ` and coordinate `p ∈ ℤ²`! -/
theorem compile_sound {high : Bool} {s : Spec high} {A : AdmittedDAG high}
    (hok : s.compile = .ok A) (env : Nat → Bool) :
    A.eval env = s.eval env ∧
    ∀ (t : Nat) (p : Point),
      (A.queryPoint env t p).1 = evolve (rasterRule high) t (s.eval env) p := by
  unfold compile at hok
  dsimp only at hok
  cases hadm : s.toDAG.admit with
  | none => rw [hadm] at hok; contradiction
  | some A' =>
    rw [hadm] at hok
    injection hok with hEq
    subst hEq
    have hdag : A'.dag = s.toDAG := by
      unfold PlanarDAG.admit at hadm
      split at hadm
      · split at hadm
        · contradiction
        · injection hadm with hEq; subst hEq; rfl
      · contradiction
    have hev : A'.eval env = s.eval env := by
      unfold AdmittedDAG.eval
      rw [hdag]
      exact (buildDag_spec env s (DagBuilder.empty high)).2.2
    refine ⟨hev, fun t p => ?_⟩
    rw [AdmittedDAG.queryPoint_exact,hev]

end Spec

end CVLab.PlanarCompose

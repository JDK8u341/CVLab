import CVLab.Locality
import CVLab.Certificates.FiveRowOrbits
import CVLab.ThinArmPlane

namespace CVLab

private def tryInsertPoint (p : Point) (cells : List Point) : List Point :=
  if cells.contains p then cells else p :: cells

private theorem mem_tryInsertPoint (p q : Point) (cells : List Point) :
    p ∈ tryInsertPoint q cells ↔ p = q ∨ p ∈ cells := by
  by_cases seen : q ∈ cells
  · have hit : cells.contains q = true := List.contains_iff_mem.mpr seen
    simp only [tryInsertPoint, if_pos hit]
    constructor
    · exact Or.inr
    · rintro (rfl | old)
      · exact seen
      · exact old
  · have miss : cells.contains q = false := Bool.eq_false_iff.mpr fun inList =>
      seen (List.contains_iff_mem.mp inList)
    simp only [tryInsertPoint, miss, Bool.false_eq_true, if_false, List.mem_cons]

private def uniquePoints : List Point → List Point
  | [] => []
  | p :: cells => tryInsertPoint p (uniquePoints cells)

private theorem mem_uniquePoints (p : Point) (cells : List Point) :
    p ∈ uniquePoints cells ↔ p ∈ cells := by
  induction cells with
  | nil => rfl
  | cons q cells ih => simp [uniquePoints, mem_tryInsertPoint, ih]

private def sparseCandidates (cells : List Point) : List Point :=
  uniquePoints (cells.flatMap fun p => ((0,0) :: moore).map (add p))

def sparsePlaneStep (rule : Rule) (cells : List Point) : List Point :=
  (sparseCandidates cells).filter (step rule (finitePattern cells))

private theorem sparseCandidates_center {cells : List Point} {p : Point} (alive : p ∈ cells) :
    p ∈ sparseCandidates cells := by
  refine (mem_uniquePoints ..).2 (List.mem_flatMap.mpr ⟨p, alive, List.mem_map.mpr
    ⟨(0,0), List.mem_cons_self, ?_⟩⟩)
  simp [add]

private theorem sparseCandidates_neighbor {cells : List Point} {p d : Point} (offset : d ∈ moore)
    (alive : add p d ∈ cells) : p ∈ sparseCandidates cells := by
  have symmetric : ∀ a ∈ moore, (-a.1,-a.2) ∈ moore := by
    have check : moore.all (fun a => moore.contains (-a.1,-a.2)) = true := by decide
    intro a inside
    exact List.contains_iff_mem.mp (List.all_eq_true.mp check a inside)
  refine (mem_uniquePoints ..).2 (List.mem_flatMap.mpr ⟨add p d, alive, List.mem_map.mpr
    ⟨(-d.1,-d.2), List.mem_cons_of_mem _ (symmetric d offset), ?_⟩⟩)
  apply Prod.ext <;> simp only [add] <;> omega

/-- Sparse evaluation accounts for every planar birth. A point outside the candidate set is
    dead and has no live neighbor. -/
theorem sparsePlaneStep_exact (rule : Rule) (quiescent : rule false 0 = false) (cells : List Point) :
    finitePattern (sparsePlaneStep rule cells) = step rule (finitePattern cells) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [sparsePlaneStep, finitePattern, List.contains_iff_mem, List.mem_filter]
  refine ⟨And.right, fun alive => ⟨?_, alive⟩⟩
  by_cases candidate : p ∈ sparseCandidates cells
  · exact candidate
  exfalso
  have center : finitePattern cells p = false := by
    apply Bool.eq_false_iff.mpr
    intro current
    exact candidate (sparseCandidates_center (List.contains_iff_mem.mp current))
  have neighbors : (moore.filter fun d => finitePattern cells (add p d)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro d inside current
    exact candidate (sparseCandidates_neighbor inside (List.contains_iff_mem.mp current))
  have dead : step rule (finitePattern cells) p = false := by
    simp [step, neighborCount, center, neighbors, quiescent]
  rw [dead] at alive
  contradiction

def sparsePlaneRun (rule : Rule) (cells : List Point) : Nat → List Point
  | 0 => cells
  | time + 1 => sparsePlaneStep rule (sparsePlaneRun rule cells time)

theorem sparsePlaneRun_exact (rule : Rule) (quiescent : rule false 0 = false) (cells : List Point)
    (time : Nat) : finitePattern (sparsePlaneRun rule cells time) = evolve rule time (finitePattern cells) := by
  induction time with
  | zero => rfl
  | succ time ih => rw [sparsePlaneRun, evolve, sparsePlaneStep_exact rule quiescent, ih]

def freeRowCells (width mask : Nat) : List Point :=
  ((List.range width).filter mask.testBit).map fun x : Nat => ((x : Int),0)

def freeRowState (width mask : Nat) : Bool × List Bool :=
  (mask.testBit 0, (List.range (width - 1)).map fun i => mask.testBit (i+1))

def freeRowCode (width mask : Nat) : Bool × Nat := thinArmState (freeRowState width mask)

private theorem quiescent_of_thinRule (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    rule false 0 = false := by
  rcases supported with rfl | rfl <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 35000000 in
private theorem freeRow_witness (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 5 (finitePattern (freeRowCells 6 2)) (0,0) = false ∧
    evolve rule 5 (finitePattern (freeRowCells 6 62)) (0,0) = true := by
  rw [← sparsePlaneRun_exact rule (quiescent_of_thinRule rule supported),
    ← sparsePlaneRun_exact rule (quiescent_of_thinRule rule supported)]
  rcases supported with rfl | rfl <;> decide

/-- Equal clamped-arm summaries can diverge on the freely evolving plane. -/
theorem freeRow_clampedCode_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    freeRowCode 6 2 = freeRowCode 6 62 ∧
    evolve rule 5 (finitePattern (freeRowCells 6 2)) (0,0) ≠
      evolve rule 5 (finitePattern (freeRowCells 6 62)) (0,0) := by
  refine ⟨by decide, ?_⟩
  obtain ⟨left, right⟩ := freeRow_witness rule supported
  rw [left, right]
  decide

private def sparseSame (a b : List Point) : Bool := a.all b.contains && b.all a.contains

private theorem sparseSame_sound {a b : List Point} (same : sparseSame a b = true) :
    finitePattern a = finitePattern b := by
  have both := Bool.and_eq_true_iff.mp same
  funext p
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro live
    exact List.all_eq_true.mp both.1 p (List.contains_iff_mem.mp live)
  · intro live
    exact List.all_eq_true.mp both.2 p (List.contains_iff_mem.mp live)

private def fiveRowRepresentative (encoded : Bool × Nat) : Nat :=
  if encoded.1 then 2^(encoded.2+1)-1 else 2 * encoded.2

private structure FiveRowGraph where
  cells : Array (List Point)
  successors : Array Nat

private def FiveRowGraph.pattern (graph : FiveRowGraph) (index : Nat) : List Point :=
  graph.cells[index]?.getD []

private def FiveRowGraph.edge (graph : FiveRowGraph) (index : Nat) : Nat :=
  graph.successors[index]?.getD 0

private def fiveRowGraph (rule : Rule) : FiveRowGraph :=
  if rule false 6 then ⟨fiveRowHighLifeCells, fiveRowHighLifeSuccessors⟩
  else ⟨fiveRowLifeCells, fiveRowLifeSuccessors⟩

private def FiveRowGraph.walk (graph : FiveRowGraph) (seed : Nat) : Nat → Nat
  | 0 => seed
  | time + 1 => graph.edge (FiveRowGraph.walk graph seed time)

private def FiveRowGraph.checkEdges (graph : FiveRowGraph) (rule : Rule) : Bool :=
  (List.range graph.cells.size).all fun source =>
    let target := graph.edge source
    decide (target < graph.cells.size) &&
      sparseSame (sparsePlaneStep rule (graph.pattern source)) (graph.pattern target)

private def FiveRowGraph.checkSeed (graph : FiveRowGraph) (seed : Nat) : Bool :=
  let reference := fiveRowRepresentative (freeRowCode 5 seed)
  decide (seed < graph.cells.size) && sparseSame (graph.pattern seed) (freeRowCells 5 seed) &&
    (graph.walk seed 10 == graph.walk seed 12) &&
    (List.range 12).all fun time =>
      (graph.pattern (graph.walk seed time)).contains (0,0) ==
        (graph.pattern (graph.walk reference time)).contains (0,0)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 55000000 in
private theorem fiveRowGraph_verified (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (fiveRowGraph rule).checkEdges rule = true ∧
    (List.range 32).all (fiveRowGraph rule).checkSeed = true := by
  rcases supported with rfl | rfl <;> decide

private theorem FiveRowGraph.walk_sound (graph : FiveRowGraph) (rule : Rule) (quiet : rule false 0 = false)
    (valid : graph.checkEdges rule = true) {seed : Nat} (bounded : seed < graph.cells.size) (time : Nat) :
    graph.walk seed time < graph.cells.size ∧
    finitePattern (graph.pattern (graph.walk seed time)) = evolve rule time (finitePattern (graph.pattern seed)) := by
  induction time with
  | zero => exact ⟨bounded, rfl⟩
  | succ time ih =>
    have edge := List.all_eq_true.mp valid (graph.walk seed time) (List.mem_range.mpr ih.1)
    have checked := Bool.and_eq_true_iff.mp edge
    refine ⟨of_decide_eq_true checked.1, ?_⟩
    have stepCheck := sparseSame_sound checked.2
    rw [sparsePlaneStep_exact rule quiet, ih.2] at stepCheck
    exact stepCheck.symm

private theorem fiveRowWalk (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {mask : Nat} (valid : mask < 32) (time : Nat) :
    finitePattern ((fiveRowGraph rule).pattern ((fiveRowGraph rule).walk mask time)) =
      evolve rule time (finitePattern (freeRowCells 5 mask)) := by
  obtain ⟨edges, seeds⟩ := fiveRowGraph_verified rule supported
  have seed := List.all_eq_true.mp seeds mask (List.mem_range.mpr valid)
  simp only [FiveRowGraph.checkSeed, Bool.and_eq_true_iff] at seed
  have run := ((fiveRowGraph rule).walk_sound rule (quiescent_of_thinRule rule supported)
    edges (of_decide_eq_true seed.1.1.1) time).2
  rwa [sparseSame_sound seed.1.1.2] at run

private theorem fiveRowCandidate_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {mask : Nat} (valid : mask < 32) :
    evolve rule 10 (finitePattern (freeRowCells 5 mask)) = evolve rule 12 (finitePattern (freeRowCells 5 mask)) ∧
    ∀ time < 12, evolve rule time (finitePattern (freeRowCells 5 mask)) (0,0) =
      finitePattern ((fiveRowGraph rule).pattern
        ((fiveRowGraph rule).walk (fiveRowRepresentative (freeRowCode 5 mask)) time)) (0,0) := by
  have seed := List.all_eq_true.mp (fiveRowGraph_verified rule supported).2 mask (List.mem_range.mpr valid)
  simp only [FiveRowGraph.checkSeed, Bool.and_eq_true_iff, beq_iff_eq] at seed
  constructor
  · rw [← fiveRowWalk rule supported valid, ← fiveRowWalk rule supported valid, seed.1.2]
  · intro time inside
    rw [← fiveRowWalk rule supported valid]
    exact beq_iff_eq.mp (List.all_eq_true.mp seed.2 time (List.mem_range.mpr inside))

private theorem evolve_two_periodic (rule : Rule) (initial : Config)
    (cycle : evolve rule 10 initial = evolve rule 12 initial) (time : Nat) (after : 12 ≤ time) :
    evolve rule time initial = evolve rule (time-2) initial := by
  have later : 12 + (time-12) = time := by omega
  have earlier : 10 + (time-12) = time-2 := by omega
  calc
    evolve rule time initial = evolve rule (12 + (time-12)) initial := by rw [later]
    _ = evolve rule (time-12) (evolve rule 12 initial) := evolve_add rule 12 (time-12) initial
    _ = evolve rule (time-12) (evolve rule 10 initial) := by rw [cycle]
    _ = evolve rule (10 + (time-12)) initial := (evolve_add rule 10 (time-12) initial).symm
    _ = evolve rule (time-2) initial := by rw [earlier]

/-- For five available row sites, padded with dead sites as needed, the clamped summary also
    preserves the root at every time on the free plane. -/
theorem freeFiveRow_clampedCode_sound (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {a b : Nat} (validA : a < 32) (validB : b < 32) (same : freeRowCode 5 a = freeRowCode 5 b) (time : Nat) :
    evolve rule time (finitePattern (freeRowCells 5 a)) (0,0) =
      evolve rule time (finitePattern (freeRowCells 5 b)) (0,0) := by
  obtain ⟨cycleA, observeA⟩ := fiveRowCandidate_sound rule supported validA
  obtain ⟨cycleB, observeB⟩ := fiveRowCandidate_sound rule supported validB
  induction time using Nat.strongRecOn with
  | ind time ih =>
    by_cases early : time < 12
    · rw [observeA time early, observeB time early, same]
    · rw [evolve_two_periodic rule _ cycleA time (by omega), evolve_two_periodic rule _ cycleB time (by omega)]
      exact ih (time-2) (by omega)

private theorem freeRowCells_mem {width mask : Nat} {p : Point} :
    p ∈ freeRowCells width mask ↔ ∃ i < width, mask.testBit i = true ∧ ((i : Int),0) = p := by
  simp only [freeRowCells, List.mem_map, List.mem_filter, List.mem_range]
  exact exists_congr fun _ => and_assoc

private theorem thinPlaneConfig_noDrive (state : Bool × List Bool) (p : Point) :
    thinPlaneConfig 0 state p =
      if p.2 = 0 ∧ 0 ≤ p.1 then ((state.1 :: state.2)[p.1.toNat]?).getD false else false := by
  unfold thinPlaneConfig
  split
  · rename_i onDrive
    rw [onDrive]
    rfl
  · split
    · rename_i onDrive
      rw [onDrive]
      rfl
    · rfl

private theorem freeRowState_read {width mask : Nat} (nonempty : 0 < width) (i : Nat) :
    (((freeRowState width mask).1 :: (freeRowState width mask).2)[i]?).getD false =
      if i < width then mask.testBit i else false := by
  cases i with
  | zero => simp [freeRowState, nonempty]
  | succ i =>
    simp only [freeRowState, List.getElem?_cons_succ, List.getElem?_map]
    by_cases inside : i + 1 < width
    · rw [if_pos inside, List.getElem?_range (show i < width-1 by omega)]
      rfl
    · rw [if_neg inside, List.getElem?_eq_none (by rw [List.length_range]; omega)]
      rfl

/-- The open-plane seeds are precisely the inputs of the clamped arm with both drive sites off. -/
theorem freeRowState_planar {width mask : Nat} (nonempty : 0 < width) :
    thinPlaneConfig 0 (freeRowState width mask) = finitePattern (freeRowCells width mask) := by
  funext p
  rw [thinPlaneConfig_noDrive]
  by_cases onRow : p.2 = 0 ∧ 0 ≤ p.1
  · rw [if_pos onRow, freeRowState_read nonempty]
    have same : ((p.1.toNat : Int),0) = p :=
      Prod.ext (Int.toNat_of_nonneg onRow.2) onRow.1.symm
    rw [← same]
    simp only [Prod.fst, Int.toNat_ofNat]
    apply Bool.eq_iff_iff.mpr
    simp only [finitePattern, List.contains_iff_mem, freeRowCells_mem]
    by_cases inside : p.1.toNat < width
    · rw [if_pos inside]
      refine ⟨fun alive => ⟨_, inside, alive, rfl⟩, ?_⟩
      rintro ⟨i, _, alive, place⟩
      have index : i = p.1.toNat := Int.ofNat_inj.mp (congrArg Prod.fst place)
      rwa [index] at alive
    · rw [if_neg inside]
      refine ⟨Bool.noConfusion, ?_⟩
      rintro ⟨i, inWidth, _, place⟩
      have index : i = p.1.toNat := Int.ofNat_inj.mp (congrArg Prod.fst place)
      exact False.elim (inside (index ▸ inWidth))
  · rw [if_neg onRow]
    symm
    apply Bool.eq_false_iff.mpr
    intro active
    obtain ⟨i, _, _, rfl⟩ := freeRowCells_mem.mp (List.contains_iff_mem.mp active)
    exact onRow ⟨rfl, Int.ofNat_zero_le i⟩

private theorem freeRow_bit_false {width mask i : Nat} (valid : mask < 2^width) (past : width ≤ i) :
    mask.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide : 0 < 2) past))

private theorem freeRowCells_pad {width mask : Nat} (short : width ≤ 5) (valid : mask < 2^width) :
    finitePattern (freeRowCells width mask) = finitePattern (freeRowCells 5 mask) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern, List.contains_iff_mem, freeRowCells_mem]
  constructor
  · rintro ⟨i, inside, live, point⟩
    exact ⟨i, by omega, live, point⟩
  · rintro ⟨i, _, live, point⟩
    refine ⟨i, ?_, live, point⟩
    by_cases inside : i < width
    · exact inside
    · rw [freeRow_bit_false valid (by omega)] at live
      contradiction

set_option maxRecDepth 12000 in
private theorem freeRow_shortCode_data :
    ∀ w : Fin 6, ∀ m : Fin 32, m.val < 2^w.val → freeRowCode 5 m.val = freeRowCode w.val m.val ∧
      (freeRowCode w.val m.val).2 ≤ 4 := by decide

private theorem freeRow_shortCode {width mask : Nat} (short : width ≤ 5) (valid : mask < 2^width) :
    freeRowCode 5 mask = freeRowCode width mask ∧ (freeRowCode width mask).2 ≤ 4 := by
  have maskBound : mask < 32 := Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide : 0 < 2) short)
  exact freeRow_shortCode_data ⟨width, by omega⟩ ⟨mask, maskBound⟩ valid

/-- A row shorter than six sites cannot yield a counterexample at any time. -/
theorem freeRow_clampedCode_sound_of_short (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {wa wb a b : Nat} (shortA : wa ≤ 5) (shortB : wb ≤ 5) (validA : a < 2^wa) (validB : b < 2^wb)
    (same : freeRowCode wa a = freeRowCode wb b) (time : Nat) :
    evolve rule time (finitePattern (freeRowCells wa a)) (0,0) =
      evolve rule time (finitePattern (freeRowCells wb b)) (0,0) := by
  rw [freeRowCells_pad shortA validA, freeRowCells_pad shortB validB]
  apply freeFiveRow_clampedCode_sound rule supported
  · exact Nat.lt_of_lt_of_le validA (Nat.pow_le_pow_right (by decide : 0 < 2) shortA)
  · exact Nat.lt_of_lt_of_le validB (Nat.pow_le_pow_right (by decide : 0 < 2) shortB)
  · rw [(freeRow_shortCode shortA validA).1, (freeRow_shortCode shortB validB).1, same]

private theorem livePrefixLength_take (bits : List Bool) (count : Nat) :
    livePrefixLength (bits.take count) = min (livePrefixLength bits) count := by
  induction bits generalizing count with
  | nil => simp [livePrefixLength]
  | cons b bits ih =>
    cases count with
    | zero => simp [livePrefixLength]
    | succ count =>
      cases b with
      | false => simp [livePrefixLength]
      | true =>
        simp only [List.take_succ_cons, livePrefixLength, ih]
        omega

private theorem freeRow_projectCode {width mask : Nat} (valid : mask < 2^width) :
    freeRowCode 5 (mask % 32) = ((freeRowCode width mask).1, min (freeRowCode width mask).2 4) := by
  by_cases short : width ≤ 5
  · have maskBound : mask < 32 := Nat.lt_of_lt_of_le valid (Nat.pow_le_pow_right (by decide : 0 < 2) short)
    have status := freeRow_shortCode short valid
    rw [Nat.mod_eq_of_lt maskBound, status.1, Nat.min_eq_left status.2]
  · let tail := (List.range (width-1)).map fun i => mask.testBit (i+1)
    have root : (mask % 32).testBit 0 = mask.testBit 0 := by
      change Nat.testBit (mask % 2^5) 0 = _
      rw [Nat.testBit_mod_two_pow]
      rfl
    have bits : (List.range 4).map (fun i => (mask % 32).testBit (i+1)) = tail.take 4 := by
      rw [← List.map_take, List.take_range, Nat.min_eq_left (show 4 ≤ width-1 by omega)]
      apply List.map_congr_left
      intro i included
      change Nat.testBit (mask % 2^5) (i+1) = _
      have index := List.mem_range.mp included
      rw [Nat.testBit_mod_two_pow]
      simp [show i + 1 < 5 by omega]
    change thinArmState ((mask % 32).testBit 0, (List.range 4).map fun i => (mask % 32).testBit (i+1)) =
      ((thinArmState (mask.testBit 0,tail)).1, min (thinArmState (mask.testBit 0,tail)).2 4)
    rw [root, bits]
    change (mask.testBit 0, if mask.testBit 0 then livePrefixLength (tail.take 4)
      else min (livePrefixLength (tail.take 4)) 1) =
      (mask.testBit 0, min (if mask.testBit 0 then livePrefixLength tail else min (livePrefixLength tail) 1) 4)
    rw [livePrefixLength_take]
    cases mask.testBit 0 <;> simp <;> omega

private theorem freeRow_agree_prefix {width mask time keep : Nat} (valid : mask < 2^width) (early : time < keep) :
    agreeWithin time (0,0) (finitePattern (freeRowCells width mask)) (finitePattern (freeRowCells keep (mask % 2^keep))) := by
  intro p near
  apply Bool.eq_iff_iff.mpr
  simp only [finitePattern, List.contains_iff_mem, freeRowCells_mem]
  have retained (i : Nat) (inside : i < keep) : (mask % 2^keep).testBit i = mask.testBit i := by
    rw [Nat.testBit_mod_two_pow]
    simp [inside]
  constructor
  · rintro ⟨i, _, live, rfl⟩
    have inside : i < keep := by omega
    exact ⟨i, inside, (retained i inside).trans live, rfl⟩
  · rintro ⟨i, inside, live, point⟩
    rw [retained i inside] at live
    refine ⟨i, ?_, live, point⟩
    by_cases inWidth : i < width
    · exact inWidth
    · rw [freeRow_bit_false valid (by omega)] at live
      contradiction

def freeRowTrace (rule : Rule) (horizon width mask : Nat) : Fin (horizon+1) → Bool :=
  fun time => evolve rule time.val (finitePattern (freeRowCells width mask)) (0,0)

/-- At any fixed horizon, the causal prefix gives the same complete root trace. -/
theorem freeRowTrace_prefix (rule : Rule) {horizon width mask : Nat} (valid : mask < 2^width) :
    freeRowTrace rule horizon width mask =
      freeRowTrace rule horizon (horizon+1) (mask % 2^(horizon+1)) := by
  funext time
  exact evolve_local rule time.val (freeRow_agree_prefix valid time.isLt)

/-- Arbitrary-width row trace synthesis is completely decided by a finite box at each horizon. -/
theorem freeRowTrace_exists_iff (rule : Rule) (horizon : Nat) (trace : Fin (horizon+1) → Bool) :
    (∃ width mask, mask < 2^width ∧ freeRowTrace rule horizon width mask = trace) ↔
      (∃ mask : Fin (2^(horizon+1)), freeRowTrace rule horizon (horizon+1) mask.val = trace) := by
  constructor
  · rintro ⟨width, mask, valid, gives⟩
    exact ⟨⟨mask % 2^(horizon+1), Nat.mod_lt _ (Nat.two_pow_pos _)⟩,
      (freeRowTrace_prefix rule valid).symm.trans gives⟩
  · rintro ⟨mask, gives⟩
    exact ⟨horizon+1, mask.val, mask.isLt, gives⟩

private def FiveRowGraph.observe (graph : FiveRowGraph) (seed time : Nat) : Bool :=
  (graph.pattern (graph.walk seed time)).contains (0,0)

set_option maxRecDepth 10000 in
private theorem fiveRowGraph_temporalRelations (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (List.range 32).all (fun seed =>
      ((fiveRowGraph rule).observe seed 1 == false) &&
        ((fiveRowGraph rule).observe seed 2 == (fiveRowGraph rule).observe seed 4)) = true := by
  rcases supported with rfl | rfl <;> decide

/-- Two linear relations hold for the free-plane root trajectory of every finite horizontal row,
    regardless of the width. -/
theorem freeRow_temporalRelations (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width mask : Nat} (valid : mask < 2^width) :
    evolve rule 1 (finitePattern (freeRowCells width mask)) (0,0) = false ∧
    evolve rule 2 (finitePattern (freeRowCells width mask)) (0,0) =
      evolve rule 4 (finitePattern (freeRowCells width mask)) (0,0) := by
  let seed := mask % 32
  have bound : seed < 32 := Nat.mod_lt _ (by decide)
  have checked := List.all_eq_true.mp (fiveRowGraph_temporalRelations rule supported) seed (List.mem_range.mpr bound)
  have atTime (time : Nat) (inside : time < 5) :
      (fiveRowGraph rule).observe seed time = evolve rule time (finitePattern (freeRowCells width mask)) (0,0) :=
    (congrFun (fiveRowWalk rule supported bound time) (0,0)).trans
      (evolve_local rule time (freeRow_agree_prefix (keep := 5) valid inside)).symm
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at checked
  rw [atTime 1 (by decide), atTime 2 (by decide), atTime 4 (by decide)] at checked
  exact checked

/-- No arbitrarily wide horizontal row with an initially dead exterior can distinguish
    equal clamped-arm summaries at the left endpoint in fewer than five free steps. -/
theorem freeRow_clampedCode_sound_before_five (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {wa wb a b time : Nat} (validA : a < 2^wa) (validB : b < 2^wb) (early : time < 5)
    (same : freeRowCode wa a = freeRowCode wb b) :
    evolve rule time (finitePattern (freeRowCells wa a)) (0,0) =
      evolve rule time (finitePattern (freeRowCells wb b)) (0,0) := by
  rw [evolve_local rule time (freeRow_agree_prefix (keep := 5) validA early),
    evolve_local rule time (freeRow_agree_prefix (keep := 5) validB early)]
  apply freeFiveRow_clampedCode_sound rule supported (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  rw [freeRow_projectCode validA, freeRow_projectCode validB, same]

end CVLab

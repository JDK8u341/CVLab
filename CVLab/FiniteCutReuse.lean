import CVLab.FiniteSparseFlow

namespace CVLab.FiniteCapacityFlow.CutReuse

open Std

def SourceSide (source sink : Nat) (side : Nat → Bool) : Prop := side source = true ∧ side sink = false

/-- Read a previous search through a persistent index of edited cut bits. -/
structure StoredCut where
  search : Search
  adjusted : TreeMap Nat Bool

def StoredCut.ofSearch (search : Search) : StoredCut := ⟨search,∅⟩

def StoredCut.reached (cut : StoredCut) (vertex : Nat) : Bool :=
  cut.adjusted.getD vertex (cut.search.reached vertex)

@[simp] theorem StoredCut.ofSearch_reached (search : Search) : (ofSearch search).reached = search.reached := rfl

def StoredCut.set (cut : StoredCut) (vertex : Nat) (value : Bool) : StoredCut :=
  ⟨cut.search,cut.adjusted.insert vertex value⟩

theorem StoredCut.set_reached (cut : StoredCut) (vertex i : Nat) (value : Bool) :
    (cut.set vertex value).reached i = if vertex = i then value else cut.reached i := by
  simp only [set,reached,TreeMap.getD_insert,compare_eq_iff_eq]

theorem StoredCut.set_size_le (cut : StoredCut) (vertex : Nat) (value : Bool) :
    (cut.set vertex value).adjusted.size ≤ cut.adjusted.size+1 := TreeMap.size_insert_le

structure CheckpointRun where
  residual : SparseNetwork
  cut : StoredCut
  augmentations : Nat

@[inline] def CheckpointRun.ofSparse (result : SparseResult) : CheckpointRun :=
  ⟨result.residual,StoredCut.ofSearch result.cut,result.augmentations⟩

/-- Dense reference data for the stored search. Subsequent cut overrides live in `StoredCut.adjusted`. -/
def CheckpointRun.searchResult (run : CheckpointRun) : Result :=
  ⟨run.residual.dense,run.cut.search,run.augmentations⟩

/-- A terminal sparse residual, tied to its input arcs and distinguished endpoints. -/
structure Session (n : Nat) (arcs : List WeightedArc) (source sink : Nat) where
  bounded : ∀ a ∈ arcs, a.bounded n
  sourceBound : source < n
  sinkBound : sink < n
  distinct : source ≠ sink
  rows : PersistentNeighbors arcs
  run : CheckpointRun
  conserved : Conserved (Network.ofArcs n arcs) run.residual.dense source sink
  symmetric : run.residual.Symmetric
  keysBounded : run.residual.KeysBounded
  terminal : SourceSide source sink run.cut.reached
  closed : run.residual.dense.cutCost run.cut.reached = 0
  slots_le : run.residual.slotCount ≤ 2*arcs.length
  minimum : Nat
  minimum_eq : minimum = (arcs.map (fun a => a.crossing run.cut.reached)).sum

private theorem terminal_of_run {net : Network} (square : net.Square) {source sink : Nat}
    (fromBound : source < net.size) {run : SparseResult} (found : net.saturate source sink = some run.dense) :
    SourceSide source sink run.cut.reached ∧ run.residual.dense.cutCost run.cut.reached = 0 := by
  obtain ⟨root,last,closed⟩ := net.saturate_closed square fromBound found
  refine ⟨⟨root,last⟩,?_⟩
  apply Network.cutCost_zero
  intro i j left right
  by_cases hit : 0 < run.residual.dense.capacity i j
  · have yes : run.cut.reached j = true := closed left hit
    simp [right] at yes
  · omega

def Session.ofColdRun {n : Nat} {arcs : List WeightedArc} {source sink : Nat}
    (bounded : ∀ a ∈ arcs, a.bounded n) (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink)
    (rows : PersistentNeighbors arcs) (run : SparseResult)
    (found : (Network.ofArcs n arcs).saturate source sink = some run.dense)
    (symmetric : run.residual.Symmetric) (keys : run.residual.KeysBounded)
    (count : run.residual.slotCount ≤ 2*arcs.length) (minimum : Nat)
    (cost : minimum = (arcs.map (fun a => a.crossing run.cut.reached)).sum) : Session n arcs source sink := by
  let net := Network.ofArcs n arcs
  have size : net.size = n := Network.size_ofArcs ..
  have square : net.Square := @Network.square_ofArcs n arcs
  have valid := net.saturate_conserved square (size.symm ▸ sourceBound) (size.symm ▸ sinkBound) distinct found
  have terminal := terminal_of_run square (size.symm ▸ sourceBound) found
  exact ⟨bounded,sourceBound,sinkBound,distinct,rows,.ofSparse run,valid,symmetric,keys,terminal.1,terminal.2,count,minimum,cost⟩

def start (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) : Session n arcs source sink := by
  let prepared := SparseNetwork.runIndexedArcs n arcs source sink
  let out := prepared.2
  let run := out.get (SparseNetwork.saturateArcs_total n arcs bounded sourceBound sinkBound distinct)
  have exactRun : SparseNetwork.saturateArcs n arcs bounded source sink = some run := by
    change out = some run
    simp [run]
  have found : (Network.ofArcs n arcs).saturate source sink = some run.dense := by
    rw [← SparseNetwork.saturateArcs_exact n arcs bounded sourceBound sinkBound distinct,exactRun]
    rfl
  have symmetric := SparseNetwork.saturateArcs_symmetric n arcs bounded source sink exactRun
  have keys := SparseNetwork.saturateArcs_bounded n arcs bounded source sink exactRun
  have count : run.residual.slotCount ≤ 2*arcs.length := by
    rw [SparseNetwork.saturateArcs_slots n arcs bounded source sink exactRun]
    exact SparseNetwork.slots_ofArcs_le n arcs
  exact Session.ofColdRun bounded sourceBound sinkBound distinct prepared.1 run found symmetric keys count
    (arcs.map (fun a => a.crossing run.cut.reached)).sum rfl

theorem start_run_exact (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    (Network.ofArcs n arcs).saturate source sink =
      some (start n arcs bounded sourceBound sinkBound distinct).run.searchResult := by
  rw [← SparseNetwork.saturateArcs_exact n arcs bounded sourceBound sinkBound distinct]
  let out := SparseNetwork.saturateArcs n arcs bounded source sink
  let run := out.get (SparseNetwork.saturateArcs_total n arcs bounded sourceBound sinkBound distinct)
  change out.map SparseResult.dense = some run.dense
  have found : out = some run := by simp [run]
  rw [found]
  rfl

variable {n source sink : Nat} {base : List WeightedArc}

theorem Session.minimum_exact (session : Session n base source sink) :
    session.minimum = (Network.ofArcs n base).cutCost session.run.cut.reached :=
  session.minimum_eq.trans (Network.cutCost_ofArcs _ _ session.bounded _).symm

theorem Session.optimal (session : Session n base source sink) (side : Nat → Bool) (legal : SourceSide source sink side) :
    session.minimum ≤ (Network.ofArcs n base).cutCost side := by
  rw [session.minimum_exact,session.conserved.cut_excess (by simpa [Network.size_ofArcs] using session.sourceBound)
    session.terminal.1 session.terminal.2 session.closed legal.1 legal.2]
  exact Nat.le_add_right _ _

theorem Session.residualSize (session : Session n base source sink) : session.run.residual.size = n := by
  simpa [Network.size_ofArcs] using session.conserved.size

/-- Discard an empty residual pair while preserving the original capacities and the terminal cut. -/
@[inline] def Session.releaseEmptyPair (session : Session n base source sink) (u v : Nat) :
    { next : Session n base source sink // next.minimum = session.minimum ∧
      next.run.cut = session.run.cut ∧ next.run.augmentations = session.run.augmentations } := by
  let net := session.run.residual
  if empty : net.capacity u v = 0 ∧ net.capacity v u = 0 then
    let next := net.erasePair u v
    have same : next.dense = net.dense := net.erasePair_dense empty.1 empty.2
    have conserved : Conserved (Network.ofArcs n base) next.dense source sink := by
      rw [same]
      exact session.conserved
    have closed : next.dense.cutCost session.run.cut.reached = 0 := by
      rw [same]
      exact session.closed
    exact ⟨⟨session.bounded,session.sourceBound,session.sinkBound,session.distinct,session.rows,
      ⟨next,session.run.cut,session.run.augmentations⟩,conserved,
      net.erasePair_symmetric u v session.symmetric,net.erasePair_bounded u v session.keysBounded,
      session.terminal,closed,
      Nat.le_trans (net.erasePair_slots u v) session.slots_le,session.minimum,session.minimum_eq⟩,rfl,rfl,rfl⟩
  else exact ⟨session,rfl,rfl,rfl⟩

@[inline] def Session.neighbors (session : Session n base source sink) :
    Neighbors (Network.ofArcs n base) := session.rows.index n session.bounded

private theorem boundAppend (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (a : WeightedArc) (used : a ∈ base++added) : a.bounded n :=
  (List.mem_append.mp used).elim (session.bounded a) (bounded a)

/-- Compute only the reachability query, using the supplied residual and old neighbor rows. -/
def probeAdded (n : Nat) (net : SparseNetwork) (neighbors : Nat → List Nat)
    (added : List WeightedArc) (bounded : ∀ a ∈ added, a.bounded n) (source sink : Nat) : Search :=
  let extra := SparseNetwork.ofArcs n added
  let addedRows := Network.prepareArcNeighbors n added bounded
  searchWithCapacity n (fun i j => net.capacity i j+extra.capacity i j) source sink
    (fun i => joinNeighborRows (neighbors i) (addedRows.vertices i))

private def Session.reference (session : Session n base source sink) (added : List WeightedArc) : Network :=
  Network.ofFn n (fun i j => session.run.residual.dense.capacity i j+(Network.ofArcs n added).capacity i j)

private theorem Session.reference_size (session : Session n base source sink) (added : List WeightedArc) :
    (session.reference added).size = n := Network.size_ofFn ..

private theorem Session.reference_square (session : Session n base source sink) (added : List WeightedArc) :
    (session.reference added).Square := @Network.square_ofFn n _

private theorem Session.reference_capacity (session : Session n base source sink) (added : List WeightedArc)
    {i j : Nat} (hi : i < n) (hj : j < n) :
    (session.reference added).capacity i j = session.run.residual.dense.capacity i j+(Network.ofArcs n added).capacity i j :=
  Network.capacity_ofFn _ _ hi hj

private def Session.seed (session : Session n base source sink) (added : List WeightedArc) : SparseNetwork :=
  session.run.residual.grow added

private theorem Session.seed_capacity (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (i j : Nat) :
    (session.seed added).dense.capacity i j = session.run.residual.dense.capacity i j+(Network.ofArcs n added).capacity i j := by
  simpa [seed,session.residualSize] using session.run.residual.grow_dense added
    (fun a used => session.residualSize.symm ▸ bounded a used) i j

/-- One residual reachability query tests whether adding arcs changes the previous optimum. -/
@[inline] def Session.afterAdding (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : Search :=
  let seed := session.seed added
  let rows := session.rows.grow added
  let index := rows.index n (boundAppend session added bounded)
  searchWithCapacity seed.size seed.capacity source sink index.vertices

private theorem Session.afterAdding_search (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : session.afterAdding added bounded = (session.reference added).search source sink := by
  let net := session.reference added
  let seed := session.seed added
  let index := (session.rows.grow added).index n (boundAppend session added bounded)
  have size : seed.size = n := by simp [seed,Session.seed,session.residualSize]
  change searchWithCapacity seed.size seed.capacity source sink index.vertices = net.search source sink
  rw [size]
  have readers : searchWithCapacity n seed.capacity source sink index.vertices =
      searchWithCapacity n net.capacity source sink index.vertices := by
    apply searchWithCapacity_congr
    intro i j hi hj
    have value := seed.dense_capacity (size.symm ▸ hi) (size.symm ▸ hj)
    rw [session.seed_capacity added bounded] at value
    rw [← value,session.reference_capacity added hi hj]
  rw [readers]
  refine (congrArg (fun k => searchWithCapacity k net.capacity source sink index.vertices)
    (session.reference_size added).symm).trans ?_
  apply Network.searchWith_supported index ((session.reference_size added).trans (Network.size_ofArcs ..).symm)
  intro i j hi hj live
  have left : i < n := session.reference_size added ▸ hi
  have right : j < n := session.reference_size added ▸ hj
  change 0 < net.capacity i j at live
  rw [session.reference_capacity added left right] at live
  have pair := session.conserved.pairs i j
  have baseOrAdded : 0 < (Network.ofArcs n base).capacity i j+(Network.ofArcs n base).capacity j i ∨
      0 < (Network.ofArcs n added).capacity i j+(Network.ofArcs n added).capacity j i := by
    omega
  have inAny : ∃ a ∈ base++added, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity := by
    rcases baseOrAdded with old | fresh
    · obtain ⟨a,used,ports,positive⟩ := (Network.pairActive_ofArcs n base session.bounded i j).mp (decide_eq_true old)
      exact ⟨a,List.mem_append.mpr (.inl used),ports,positive⟩
    · obtain ⟨a,used,ports,positive⟩ := (Network.pairActive_ofArcs n added bounded i j).mp (decide_eq_true fresh)
      exact ⟨a,List.mem_append.mpr (.inr used),ports,positive⟩
  exact of_decide_eq_true ((Network.pairActive_ofArcs n (base++added) (boundAppend session added bounded) i j).mpr inAny)

private theorem Session.new_cost (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) {side : Nat → Bool} (legal : SourceSide source sink side) :
    (Network.ofArcs n (base++added)).cutCost side = session.minimum +
      session.run.residual.dense.cutCost side + (Network.ofArcs n added).cutCost side := by
  rw [Network.cutCost_append n base added session.bounded bounded,session.minimum_exact]
  have excess := session.conserved.cut_excess (by simpa [Network.size_ofArcs] using session.sourceBound)
    session.terminal.1 session.terminal.2 session.closed legal.1 legal.2
  exact congrArg (· + (Network.ofArcs n added).cutCost side) excess

private theorem Session.closed_cost (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) {side : Nat → Bool} (legal : SourceSide source sink side) :
    (Network.ofArcs n (base++added)).cutCost side = session.minimum ↔
      ∀ i j, side i = true → 0 < (session.reference added).capacity i j → side j = true := by
  rw [session.new_cost added bounded legal]
  have extraSquare : (Network.ofArcs n added).Square := @Network.square_ofArcs n added
  have residualSquare : session.run.residual.dense.Square := session.run.residual.dense_square
  constructor
  · intro exactMinimum i j fromOn hit
    have a : session.run.residual.dense.cutCost side = 0 := by omega
    have b : (Network.ofArcs n added).cutCost side = 0 := by omega
    obtain ⟨hi,hj⟩ := Network.capacity_bounds (session.reference_square added) hit
    rw [session.reference_capacity added (session.reference_size added ▸ hi) (session.reference_size added ▸ hj)] at hit
    have positive : 0 < session.run.residual.dense.capacity i j ∨ 0 < (Network.ofArcs n added).capacity i j := by omega
    exact positive.elim ((Network.cutCost_zero_iff residualSquare side).mp a i j fromOn)
      ((Network.cutCost_zero_iff extraSquare side).mp b i j fromOn)
  · intro closed
    have a : session.run.residual.dense.cutCost side = 0 := by
      apply (Network.cutCost_zero_iff residualSquare side).mpr
      intro i j one hit
      obtain ⟨hi,hj⟩ := Network.capacity_bounds residualSquare hit
      have size : session.run.residual.dense.size = n := by simp [session.residualSize]
      apply closed i j one
      rw [session.reference_capacity added (size ▸ hi) (size ▸ hj)]
      omega
    have b : (Network.ofArcs n added).cutCost side = 0 := by
      apply (Network.cutCost_zero_iff extraSquare side).mpr
      intro i j one hit
      obtain ⟨hi,hj⟩ := Network.capacity_bounds extraSquare hit
      have size : (Network.ofArcs n added).size = n := Network.size_ofArcs ..
      apply closed i j one
      rw [session.reference_capacity added (size ▸ hi) (size ▸ hj)]
      omega
    omega


/-- If the probe misses the sink, its reachable source side is a minimum cut at the old cost. -/
theorem Session.afterAdding_witness (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (missed : (session.afterAdding added bounded).reached sink = false) :
    let side := (session.afterAdding added bounded).reached
    SourceSide source sink side ∧ (Network.ofArcs n (base++added)).cutCost side = session.minimum := by
  let net := session.reference added
  have miss : (net.search source sink).reached sink = false := by
    rw [← session.afterAdding_search added bounded]; exact missed
  have fromBound : source < net.size := (session.reference_size added).symm ▸ session.sourceBound
  have start := net.search_source fromBound (sink := sink)
  have side : SourceSide source sink (net.search source sink).reached := ⟨start,miss⟩
  have exactCost := (session.closed_cost added bounded side).mpr (fun i j left positive => by
    obtain ⟨hi,hj⟩ := Network.capacity_bounds (session.reference_square added) positive
    exact net.search_closed fromBound miss left hi hj positive)
  simpa only [session.afterAdding_search added bounded] using And.intro side exactCost

/-- Reaching the sink proves every cut after the additions costs strictly more. -/
theorem Session.afterAdding_excess (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (hit : (session.afterAdding added bounded).reached sink = true)
    (side : Nat → Bool) (valid : SourceSide source sink side) :
    session.minimum < (Network.ofArcs n (base++added)).cutCost side := by
  let net := session.reference added
  have reached : (net.search source sink).reached sink = true := by
    rw [← session.afterAdding_search added bounded]; exact hit
  have lower := session.new_cost added bounded valid
  by_cases same : (Network.ofArcs n (base++added)).cutCost side = session.minimum
  · have closed := (session.closed_cost added bounded valid).mp same
    have fromBound : source < net.size := (session.reference_size added).symm ▸ session.sourceBound
    have toBound : sink < net.size := (session.reference_size added).symm ▸ session.sinkBound
    have inside := net.search_preserves fromBound toBound valid.1 closed reached
    rw [valid.2] at inside
    contradiction
  · omega

/-- The test is complete over all cuts, including new ties among previously optimal values. -/
theorem Session.afterAdding_exact (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) :
    (session.afterAdding added bounded).reached sink = false ↔
      ∃ side : Nat → Bool, SourceSide source sink side ∧
        (Network.ofArcs n (base++added)).cutCost side = session.minimum := by
  constructor
  · intro missed
    exact ⟨(session.afterAdding added bounded).reached,session.afterAdding_witness added bounded missed⟩
  · rintro ⟨side,valid,same⟩
    apply Bool.eq_false_iff.mpr
    intro hit
    have larger := session.afterAdding_excess added bounded hit side valid
    omega

theorem Session.minimum_le (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (side : Nat → Bool) (valid : SourceSide source sink side) :
    session.minimum ≤ (Network.ofArcs n (base++added)).cutCost side := by
  have cost := session.new_cost added bounded valid
  omega

/-- Compare directly with a newly optimized cut, with no chosen cut required from the caller. -/
theorem Session.afterAdding_minimum (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) :
    (session.afterAdding added bounded).reached sink = false ↔
      (start n (base++added) (boundAppend session added bounded) session.sourceBound session.sinkBound session.distinct).minimum =
        session.minimum := by
  let fresh := start n (base++added) (boundAppend session added bounded) session.sourceBound session.sinkBound session.distinct
  have side := fresh.terminal
  constructor
  · intro miss
    obtain ⟨oldSide,valid,eq⟩ := (session.afterAdding_exact added bounded).mp miss
    have upper := fresh.optimal oldSide valid
    have lower := session.minimum_le added bounded _ side
    rw [eq] at upper
    rw [← fresh.minimum_exact] at lower
    exact Nat.le_antisymm upper lower
  · intro equal
    apply (session.afterAdding_exact added bounded).mpr
    exact ⟨fresh.run.cut.reached,side,fresh.minimum_exact.symm.trans equal⟩


private theorem Session.seed_conserved (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : Conserved (Network.ofArcs n (base++added)) (session.seed added).dense source sink := by
  apply session.conserved.add_capacity (delta := Network.ofArcs n added)
  · simp [Network.size_ofArcs]
  · simp [seed]
  · simp [Network.size_ofArcs]
  · exact Network.capacity_ofArcs_append n base added session.bounded
  · exact session.seed_capacity added bounded

private theorem Session.seed_reference (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : (session.seed added).dense = session.reference added := by
  apply SparseNetwork.dense_ext (x := (session.seed added).dense) (y := session.reference added)
    (by simp [seed,session.residualSize,session.reference_size]) (SparseNetwork.dense_square _) (session.reference_square added)
  intro i j hi hj
  have size : (session.seed added).dense.size = n := by simp [seed,session.residualSize]
  rw [session.seed_capacity added bounded,session.reference_capacity added (size ▸ hi) (size ▸ hj)]

/-- Reuse a terminal cut on the same residual. Any closed source-side cut has the same minimum. -/
@[inline] def Session.withCut (session : Session n base source sink) (cut : StoredCut)
    (valid : SourceSide source sink cut.reached) (closed : session.run.residual.dense.cutCost cut.reached = 0) :
    Session n base source sink := by
  have equal := session.conserved.cut_excess (by simpa [Network.size_ofArcs] using session.sourceBound)
    session.terminal.1 session.terminal.2 session.closed valid.1 valid.2
  rw [closed,Nat.add_zero,← session.minimum_exact,Network.cutCost_ofArcs _ _ session.bounded] at equal
  exact ⟨session.bounded,session.sourceBound,session.sinkBound,session.distinct,session.rows,
    ⟨session.run.residual,cut,0⟩,session.conserved,session.symmetric,session.keysBounded,valid,closed,
    session.slots_le,session.minimum,equal.symm⟩

private theorem cutCost_of_uncut (n : Nat) (arcs : List WeightedArc) (side : Nat → Bool)
    (bounded : ∀ a ∈ arcs, a.bounded n) (uncut : ∀ a ∈ arcs, a.crossing side = 0) :
    (Network.ofArcs n arcs).cutCost side = 0 := by
  rw [Network.cutCost_ofArcs _ _ bounded,List.map_congr_left uncut]
  have zero (xs : List WeightedArc) : (xs.map (fun _ => (0 : Nat))).sum = 0 := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simpa using ih
  exact zero arcs

/-- Add capacities that do not cross the stored optimal cut. Only the added arcs are applied to the residual and rows. -/
@[inline] def Session.appendClosed (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (uncut : ∀ a ∈ added, a.crossing session.run.cut.reached = 0) :
    Session n (base++added) source sink := by
  let net := session.seed added
  let side := session.run.cut.reached
  have cost := session.new_cost added bounded session.terminal
  simp only [cutCost_of_uncut n added session.run.cut.reached bounded uncut,session.closed,Nat.add_zero] at cost
  have closed : net.dense.cutCost side = 0 := by
    change (session.seed added).dense.cutCost side = 0
    rw [session.seed_reference added bounded]
    have obey := (session.closed_cost added bounded session.terminal).mp cost
    apply Network.cutCost_zero
    intro i j left right
    change session.run.cut.reached j = false at right
    exact Nat.eq_zero_of_not_pos (fun live => by simpa [right] using obey i j left live)
  have count : net.slotCount ≤ 2*(base++added).length := by
    have old := session.slots_le
    have grow := session.run.residual.grow_slots added
    change net.slotCount ≤ _ at grow
    simp only [List.length_append]
    omega
  exact ⟨boundAppend session added bounded,session.sourceBound,session.sinkBound,session.distinct,session.rows.grow added,
    ⟨net,session.run.cut,0⟩,session.seed_conserved added bounded,session.run.residual.grow_symmetric added session.symmetric,
    session.run.residual.grow_bounded added session.keysBounded (fun a used => session.residualSize.symm ▸ bounded a used),
    session.terminal,closed,count,session.minimum,
    cost.symm.trans (Network.cutCost_ofArcs _ _ (boundAppend session added bounded) side)⟩

theorem Session.appendClosed_slots (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (uncut : ∀ a ∈ added, a.crossing session.run.cut.reached = 0) :
    (session.appendClosed added bounded uncut).run.residual.slotCount ≤ session.run.residual.slotCount+2*added.length :=
  session.run.residual.grow_slots added

private def rowAt {original : Network} (net : SparseNetwork) (index : Neighbors original) (i : Nat) : Nat :=
  ((index.vertices i).map (net.capacity i)).sum

private theorem rowAt_exact {original : Network} {source sink : Nat} (net : SparseNetwork) (index : Neighbors original)
    (valid : Conserved original net.dense source sink) {i : Nat} (hi : i < net.size) : rowAt net index i = net.dense.rowTotal i := by
  rw [Network.rowTotal_neighbors index valid.size (by simpa using hi) (valid.pairs i)]
  unfold rowAt
  apply congrArg List.sum
  apply List.map_congr_left
  intro j present
  have boundI : i < original.size := valid.size ▸ (net.dense_size.symm ▸ hi)
  rw [index.exact i boundI] at present
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp present
  have hj : k.val < net.size := net.dense_size ▸ (valid.size.symm ▸ k.isLt)
  exact (net.dense_capacity hi hj).symm

structure Addition (session : Session n base source sink) (added : List WeightedArc) where
  next : Session n (base++added) source sink
  /-- Additional flow carried after inserting the capacities. -/
  gain : Nat
  minimum_eq : next.minimum = session.minimum+gain
  rounds_le : next.run.augmentations ≤ gain
  slots_le : next.run.residual.slotCount ≤ session.run.residual.slotCount+2*added.length
  zero_iff : ∀ bounded : ∀ a ∈ added, a.bounded n,
    next.run.augmentations = 0 ↔ (session.afterAdding added bounded).reached sink = false

/-- Keep the old feasible flow, insert the new capacities, and return a new terminal checkpoint. -/
@[inline] def Session.appendSolve (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : Addition session added := by
  let seed := session.seed added
  let original := Network.ofArcs n (base++added)
  let extra := Network.ofArcs n added
  let rows := session.rows.grow added
  let index := rows.index n (boundAppend session added bounded)
  have size : seed.size = n := by simp [seed,Session.seed,session.residualSize]
  have symmetric := session.run.residual.grow_symmetric added session.symmetric
  have seeded := session.seed_conserved added bounded
  let finished := seed.resume index seeded symmetric (size.symm ▸ session.sourceBound)
    (size.symm ▸ session.sinkBound) session.distinct
  let run := finished.run
  have sourceBound : source < seed.dense.size := by simpa [size] using session.sourceBound
  have sinkBound : sink < seed.dense.size := by simpa [size] using session.sinkBound
  have flowed := seed.dense.saturate_conserved seed.dense_square sourceBound sinkBound session.distinct finished.exact
  have terminal := terminal_of_run seed.dense_square sourceBound finished.exact
  have checked := seeded.trans flowed
  have slots : run.residual.slotCount ≤ session.run.residual.slotCount+2*added.length := by
    rw [finished.sameSlots]
    exact session.run.residual.grow_slots added
  have totalSlots : run.residual.slotCount ≤ 2*(base++added).length := by
    have old := session.slots_le
    simp only [List.length_append]
    omega
  let gain := rowAt seed index source-rowAt run.residual index source
  have drain := seed.dense.saturate_source_drop seed.dense_square sourceBound sinkBound session.distinct finished.exact
  have ready : source < run.residual.size := by
    have length := flowed.size
    change run.residual.dense.size = seed.dense.size at length
    simp only [SparseNetwork.dense_size] at length
    exact length.symm ▸ (size.symm ▸ session.sourceBound)
  have gainExact : gain = seed.dense.rowTotal source-run.residual.dense.rowTotal source := by
    unfold gain
    rw [rowAt_exact seed index seeded (size.symm ▸ session.sourceBound),rowAt_exact run.residual index checked ready]
  have first := session.conserved.cut_balance (by simpa [Network.size_ofArcs] using session.sourceBound)
    session.terminal.1 session.terminal.2
  rw [session.closed,Nat.zero_add,← session.minimum_exact] at first
  have last := checked.cut_balance (by simpa [Network.size_ofArcs] using session.sourceBound) terminal.1.1 terminal.1.2
  change original.cutCost run.cut.reached+run.residual.dense.rowTotal source =
    run.residual.dense.cutCost run.cut.reached+original.rowTotal source at last
  rw [terminal.2,Nat.zero_add] at last
  have initialSource : original.rowTotal source = (Network.ofArcs n base).rowTotal source+extra.rowTotal source :=
    Network.rowTotal_add_capacity (by simp [original,Network.size_ofArcs]) (by simp [extra,Network.size_ofArcs])
      (Network.capacity_ofArcs_append n base added session.bounded) source
  have seededSource : seed.dense.rowTotal source = session.run.residual.dense.rowTotal source+extra.rowTotal source :=
    Network.rowTotal_add_capacity (by simp [seed,Session.seed]) (by simp [extra,Network.size_ofArcs,session.residualSize])
      (session.seed_capacity added bounded) source
  change run.residual.dense.rowTotal source+run.augmentations ≤ seed.dense.rowTotal source at drain
  change original.cutCost run.cut.reached+run.residual.dense.rowTotal source = original.rowTotal source at last
  have exactCost : original.cutCost run.cut.reached = session.minimum+gain := by omega
  let next : Session n (base++added) source sink :=
    ⟨boundAppend session added bounded,session.sourceBound,session.sinkBound,session.distinct,rows,.ofSparse run,checked,
      finished.symmetric,finished.keysBounded (session.run.residual.grow_bounded added session.keysBounded
        (fun a used => session.residualSize.symm ▸ bounded a used)),terminal.1,terminal.2,totalSlots,session.minimum+gain,
      exactCost.symm.trans (Network.cutCost_ofArcs _ _ (boundAppend session added bounded) _)⟩
  refine ⟨next,gain,rfl,by change run.augmentations ≤ gain; omega,slots,?_⟩
  intro typedAgain
  change run.augmentations = 0 ↔ _
  rw [session.afterAdding_search added typedAgain,← session.seed_reference added bounded]
  exact Network.saturate_zero_iff finished.exact

/-- Test only the added arcs against the stored cut. -/
def Session.extendKeepsCut (session : Session n base source sink) (added : List WeightedArc) : Bool :=
  added.all (fun a => a.crossing session.run.cut.reached == 0)

theorem Session.extendKeepsCut_exact (session : Session n base source sink) (added : List WeightedArc) :
    session.extendKeepsCut added = true ↔ ∀ a ∈ added, a.crossing session.run.cut.reached = 0 := by
  simp [Session.extendKeepsCut,List.all_eq_true]

/-- Use the stored cut when it survives the new arcs, and resume the solver otherwise. -/
@[inline] def Session.append (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : Session n (base++added) source sink :=
  if keep : session.extendKeepsCut added = true then
    session.appendClosed added bounded ((session.extendKeepsCut_exact added).mp keep)
  else (session.appendSolve added bounded).next

theorem Session.append_keeps (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) (keep : session.extendKeepsCut added = true) :
    (session.append added bounded).run.cut = session.run.cut ∧
      (session.append added bounded).minimum = session.minimum ∧ (session.append added bounded).run.augmentations = 0 := by
  rw [Session.append,dif_pos keep]
  exact ⟨rfl,rfl,rfl⟩

/-- A reusable branch agrees with a fresh solve, whichever optimal cut each search selected. -/
theorem Addition.minimum_exact {session : Session n base source sink} {added : List WeightedArc}
    (update : Addition session added) (bounded : ∀ a ∈ added, a.bounded n) :
    update.next.minimum = (start n (base++added) (boundAppend session added bounded)
      session.sourceBound session.sinkBound session.distinct).minimum := by
  let fresh := start n (base++added) (boundAppend session added bounded) session.sourceBound session.sinkBound session.distinct
  have one := update.next.optimal fresh.run.cut.reached fresh.terminal
  have other := fresh.optimal update.next.run.cut.reached update.next.terminal
  rw [← fresh.minimum_exact] at one
  rw [← update.next.minimum_exact] at other
  exact Nat.le_antisymm one other

/-- The added capacity crossing the previous cut bounds both the gain and the warm work. -/
theorem Addition.gain_le {session : Session n base source sink} {added : List WeightedArc}
    (update : Addition session added) : update.gain ≤ (added.map (fun a => a.crossing session.run.cut.reached)).sum := by
  have bounded (a : WeightedArc) (used : a ∈ added) : a.bounded n := update.next.bounded a (List.mem_append.mpr (.inr used))
  have candidate := session.new_cost added bounded session.terminal
  have best := update.next.optimal session.run.cut.reached session.terminal
  rw [session.closed,Nat.add_zero,Network.cutCost_ofArcs n added bounded] at candidate
  rw [update.minimum_eq,candidate] at best
  omega


/-- A history along one branch, recording real augmentations and capacity across the starting cut. -/
inductive AppendTrace (initial : Session n base source sink) :
    {arcs : List WeightedArc} → Session n arcs source sink → Nat → Nat → Prop where
  | empty : AppendTrace initial initial 0 0
  | snoc {arcs added : List WeightedArc} {mid : Session n arcs source sink} {rounds capacity : Nat}
      (trace : AppendTrace initial mid rounds capacity) (update : Addition mid added) :
      AppendTrace initial update.next (rounds+update.next.run.augmentations)
        (capacity+(added.map (fun a => a.crossing initial.run.cut.reached)).sum)

private theorem AppendTrace.progress {initial : Session n base source sink} {arcs : List WeightedArc}
    {current : Session n arcs source sink} {rounds capacity : Nat}
    (trace : AppendTrace initial current rounds capacity) : initial.minimum+rounds ≤ current.minimum := by
  induction trace with
  | empty => simp
  | snoc _ update ih =>
    rw [update.minimum_eq]
    have step := update.rounds_le
    omega

private theorem AppendTrace.oldCut {initial : Session n base source sink} {arcs : List WeightedArc}
    {current : Session n arcs source sink} {rounds capacity : Nat}
    (trace : AppendTrace initial current rounds capacity) :
    (Network.ofArcs n arcs).cutCost initial.run.cut.reached = initial.minimum+capacity := by
  induction trace with
  | empty => simpa using initial.minimum_exact.symm
  | snoc trace update ih =>
    rename_i old added mid _ _
    have bounded (a : WeightedArc) (used : a ∈ added) : a.bounded n :=
      update.next.bounded a (List.mem_append.mpr (.inr used))
    rw [Network.cutCost_append n old added mid.bounded bounded,Network.cutCost_ofArcs n added bounded,ih,Nat.add_assoc]

/-- The work over a branch is bounded by the total gain, and by additions crossing its initial cut. -/
theorem AppendTrace.bounds {initial : Session n base source sink} {arcs : List WeightedArc}
    {current : Session n arcs source sink} {rounds capacity : Nat}
    (trace : AppendTrace initial current rounds capacity) :
    rounds ≤ current.minimum-initial.minimum ∧ current.minimum-initial.minimum ≤ capacity := by
  have lower := trace.progress
  have upper := current.optimal initial.run.cut.reached initial.terminal
  rw [trace.oldCut] at upper
  omega

end CVLab.FiniteCapacityFlow.CutReuse

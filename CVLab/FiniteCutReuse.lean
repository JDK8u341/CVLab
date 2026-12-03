import CVLab.FiniteSparseFlow

namespace CVLab.FiniteCapacityFlow.CutReuse

/-- A terminal sparse residual, tied to its input arcs and distinguished endpoints. -/
structure Session (n : Nat) (arcs : List WeightedArc) (source sink : Nat) where
  bounded : ∀ a ∈ arcs, a.bounded n
  sourceBound : source < n
  sinkBound : sink < n
  distinct : source ≠ sink
  neighbors : Neighbors (Network.ofArcs n arcs)
  run : SparseResult
  exact : SparseNetwork.saturateArcs n arcs bounded source sink = some run
  minimum : Nat
  minimum_eq : minimum = (arcs.map (fun a => a.crossing run.cut.reached)).sum

def start (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) : Session n arcs source sink :=
  let prepared := SparseNetwork.runArcs n arcs bounded source sink
  let out := prepared.2
  let run := out.get (SparseNetwork.saturateArcs_total n arcs bounded sourceBound sinkBound distinct)
  ⟨bounded,sourceBound,sinkBound,distinct,prepared.1,run,by
    change out = some run
    simp [run],(arcs.map (fun a => a.crossing run.cut.reached)).sum,rfl⟩

variable {n source sink : Nat} {base : List WeightedArc}

theorem Session.found (session : Session n base source sink) :
    (Network.ofArcs n base).saturate source sink = some session.run.dense := by
  have same := SparseNetwork.saturateArcs_exact n base session.bounded session.sourceBound session.sinkBound session.distinct
  rw [session.exact] at same
  exact same.symm

def SourceSide (source sink : Nat) (side : Nat → Bool) : Prop := side source = true ∧ side sink = false

theorem Session.minimum_exact (session : Session n base source sink) :
    session.minimum = (Network.ofArcs n base).cutCost session.run.cut.reached :=
  session.minimum_eq.trans (Network.cutCost_ofArcs _ _ session.bounded _).symm

private theorem Session.conserved (session : Session n base source sink) :
    Conserved (Network.ofArcs n base) session.run.residual.dense source sink := by
  exact Network.saturate_conserved (Network.square_ofArcs n base)
    (by simpa [Network.size_ofArcs] using session.sourceBound)
    (by simpa [Network.size_ofArcs] using session.sinkBound) session.distinct session.found

theorem Session.residualSize (session : Session n base source sink) : session.run.residual.size = n := by
  simpa [Network.size_ofArcs] using session.conserved.size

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

/-- One residual reachability query tests whether adding arcs changes the previous optimum. -/
def Session.afterAdding (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : Search :=
  probeAdded session.run.residual.size session.run.residual session.neighbors.vertices added
    (fun a used => session.residualSize.symm ▸ bounded a used) source sink

private theorem probeSize {a b : Nat} (same : a = b) (net : SparseNetwork) (neighbors : Nat → List Nat)
    (added : List WeightedArc) (left : ∀ e ∈ added, e.bounded a) (right : ∀ e ∈ added, e.bounded b)
    (source sink : Nat) : probeAdded a net neighbors added left source sink = probeAdded b net neighbors added right source sink := by
  cases same
  rfl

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

private theorem Session.afterAdding_search (session : Session n base source sink) (added : List WeightedArc)
    (bounded : ∀ a ∈ added, a.bounded n) : session.afterAdding added bounded = (session.reference added).search source sink := by
  let net := session.reference added
  let index := Network.appendArcNeighbors n base added session.bounded bounded session.neighbors
    (Network.prepareArcNeighbors n added bounded)
  unfold Session.afterAdding
  rw [probeSize session.residualSize _ _ added _ bounded source sink]
  change searchWithCapacity n (fun i j => session.run.residual.capacity i j+(SparseNetwork.ofArcs n added).capacity i j)
    source sink index.vertices = net.search source sink
  have readers : searchWithCapacity n (fun i j => session.run.residual.capacity i j+(SparseNetwork.ofArcs n added).capacity i j)
      source sink index.vertices = searchWithCapacity n net.capacity source sink index.vertices := by
    apply searchWithCapacity_congr
    intro i j hi hj
    have res := session.run.residual.dense_capacity (session.residualSize.symm ▸ hi) (session.residualSize.symm ▸ hj)
    have extra := (SparseNetwork.ofArcs n added).dense_capacity (i := i) (j := j) (by simpa) (by simpa)
    rw [SparseNetwork.dense_ofArcs n added bounded] at extra
    rw [session.reference_capacity added hi hj,res,extra]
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
  have excess := Network.saturate_cut_excess (Network.square_ofArcs n base)
    (by simpa [Network.size_ofArcs] using session.sourceBound)
    (by simpa [Network.size_ofArcs] using session.sinkBound) session.distinct session.found legal.1 legal.2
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
  have best := Network.saturate_minCut (Network.square_ofArcs n (base++added))
    (by simpa [Network.size_ofArcs] using session.sourceBound)
    (by simpa [Network.size_ofArcs] using session.sinkBound) session.distinct fresh.found
  have side : SourceSide source sink fresh.run.cut.reached := ⟨best.1,best.2.1⟩
  constructor
  · intro miss
    obtain ⟨oldSide,valid,eq⟩ := (session.afterAdding_exact added bounded).mp miss
    have upper := best.2.2 oldSide valid.1 valid.2
    have lower := session.minimum_le added bounded _ side
    change (Network.ofArcs n (base++added)).cutCost fresh.run.cut.reached ≤ _ at upper
    rw [eq,← fresh.minimum_exact] at upper
    rw [← fresh.minimum_exact] at lower
    exact Nat.le_antisymm upper lower
  · intro equal
    apply (session.afterAdding_exact added bounded).mpr
    exact ⟨fresh.run.cut.reached,side,fresh.minimum_exact.symm.trans equal⟩

end CVLab.FiniteCapacityFlow.CutReuse

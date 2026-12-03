import CVLab.FinitePosetMatchingUpdate
import CVLab.HighLifeCertifiedProbeWidth

namespace CVLab.HighLifeRowBlocks.Clause

open BipartiteAugmentation

variable {k : Nat}

theorem Summary.viaOuter_cons (s : Summary k) (outer : List (Fin k)) (p a b : Fin k) :
    s.viaOuter (p::outer) a b = ((s.reaches a p && s.reaches p b) || s.viaOuter outer a b) := rfl

theorem Summary.residual_cons (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) (p i : Fin k) :
    i ∈ s.residualCandidates (p::outer) ↔ i ∈ s.residualCandidates outer ∧ i ≠ s.representative p := by
  rw [s.mem_residualCandidates,s.mem_residualCandidates,s.viaOuter_cons]
  simp only [Bool.or_eq_false_iff]
  constructor
  · rintro ⟨free,avoid,rest⟩
    refine ⟨⟨free,rest⟩,?_⟩
    intro same
    have twins := s.representative_twin closed p
    rw [← same] at twins
    exact Bool.noConfusion (avoid.symm.trans (Bool.and_eq_true_iff.mpr ⟨twins.2,twins.1⟩))
  · rintro ⟨⟨free,rest⟩,away⟩
    refine ⟨free, Bool.eq_false_iff.mpr ?_,rest⟩
    intro through
    have twin : s.Twin i p := Bool.and_eq_true_iff.mp through
    have same := (s.representative_eq closed i p).mpr twin
    rw [((s.mem_freeRepresentatives i).mp free).2] at same
    exact away same

private def extendGraph (s : Summary k) (p d : Fin k) (g : Graph k) : Graph k :=
  ⟨g.vertices.filter (fun i => i != d),g.distinct.filter _, fun a b =>
    (s.reaches a p && s.reaches p b) || g.edge a b⟩

private theorem extendGraph_exact (s : Summary k) (closed : s.Closed) (p : Fin k) (outer : List (Fin k)) :
    extendGraph s p (s.representative p) (s.residualGraph outer) = s.residualGraph (p::outer) := by
  have vertices : (extendGraph s p (s.representative p) (s.residualGraph outer)).vertices =
      (s.residualGraph (p::outer)).vertices := by
    change ((s.freeRepresentatives.filter fun i => !s.viaOuter outer i i).filter
      fun i => i != s.representative p) = s.freeRepresentatives.filter (fun i => !s.viaOuter (p::outer) i i)
    rw [List.filter_filter]
    apply List.filter_congr
    intro i canonical
    apply Bool.eq_iff_iff.mpr
    have here := s.residual_cons closed outer p i
    simpa [s.mem_residualCandidates,Bool.and_eq_true_iff,canonical,and_comm,beq_iff_eq] using here.symm
  have edges : (extendGraph s p (s.representative p) (s.residualGraph outer)).edge =
      (s.residualGraph (p::outer)).edge := rfl
  revert vertices edges
  generalize extendGraph s p (s.representative p) (s.residualGraph outer) = a
  generalize s.residualGraph (p::outer) = b
  cases a
  cases b
  intro vertices edges
  congr

private theorem extendGraph_update (s : Summary k) (p d : Fin k) (g : Graph k) :
    VertexUpdate g (extendGraph s p d g) d :=
  ⟨fun i => by simp [extendGraph, bne_iff_ne],fun {a b} _ _ edge => by simp [extendGraph,edge]⟩

private theorem extendGraph_count (s : Summary k) (p d : Fin k) (g : Graph k) :
    (extendGraph s p d g).vertices.length + (g.vertices.contains d).toNat = g.vertices.length := by
  let removed := g.vertices.filter (fun i => i == d)
  have split := length_partition g.vertices (fun i => i == d)
  change removed.length + (extendGraph s p d g).vertices.length = g.vertices.length at split
  have count : removed.length = (g.vertices.contains d).toNat := by
    by_cases has : d ∈ g.vertices
    · have exactSize := lengths_equal (a := removed) (b := [d]) (g.distinct.filter _) (by simp) (by
        intro i
        change i ∈ g.vertices.filter (fun i => i == d) ↔ i ∈ [d]
        simp only [List.mem_filter,beq_iff_eq,List.mem_singleton]
        exact ⟨fun found => found.2,fun eq => ⟨eq.symm ▸ has,eq⟩⟩)
      simp [exactSize,List.contains_iff_mem,has]
    · have empty : removed = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro i listed
        have ⟨inGraph,same⟩ := List.mem_filter.mp listed
        exact has ((beq_iff_eq.mp same) ▸ inGraph)
      simp [empty,List.contains_iff_mem,has]
  omega

/-- A reusable optimum for the graph induced by a fixed first-batch key. -/
structure Summary.WidthState (s : Summary k) (outer : List (Fin k)) where
  graph : Graph k
  graph_exact : graph = s.residualGraph outer
  matching : Matching graph
  saturation : Saturated matching

def Summary.WidthState.prepare (s : Summary k) (outer : List (Fin k)) : s.WidthState outer :=
  let graph := s.residualGraph outer
  let m := maximum graph
  ⟨graph,rfl,m.1,m.2⟩

def Summary.WidthState.width {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer) : Nat :=
  state.graph.vertices.length-state.matching.used

theorem Summary.WidthState.budget_exact {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) {seed : Fin k → Bool} (legal : s.Accepts seed) (budget : Nat) :
    s.HasSecondBatchBudget outer budget ↔ state.width ≤ budget := by
  obtain ⟨graph,same,m,saturated⟩ := state
  subst graph
  let cert := s.certificateFromMatching closed outer m saturated
  change s.HasSecondBatchBudget outer budget ↔ (s.residualGraph outer).vertices.length-m.used ≤ budget
  have cost : cert.val.chains.length = (s.residualGraph outer).vertices.length-m.used := m.chains_count
  rw [← cost]
  exact cert.val.budget_exact s closed legal outer cert.property budget

structure Summary.WidthState.Step (s : Summary k) (outer : List (Fin k)) where
  state : s.WidthState outer
  startEdges : Nat
  rounds : Nat

/-- Add one first-batch port and preserve the old matching, splicing at its deleted representative. -/
def Summary.WidthState.add {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) (p : Fin k) : Step s (p::outer) :=
  let d := s.representative p
  let graph := extendGraph s p d state.graph
  have strict : StrictOrder state.graph := state.graph_exact.symm ▸ s.residualOrder closed outer
  let start := state.matching.splice strict d (extendGraph_update s p d state.graph)
  let result := start.complete
  have exactGraph : graph = s.residualGraph (p::outer) := by
    simp only [graph,d,state.graph_exact,extendGraph_exact s closed]
  ⟨⟨graph,exactGraph,result.matching,result.saturation⟩,start.used,result.rounds⟩

theorem Summary.WidthState.add_cost {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) (p : Fin k) :
    let next := state.add closed p
    next.startEdges ≤ state.matching.used ∧ state.matching.used ≤ next.startEdges+1 ∧
      next.startEdges + next.rounds = next.state.matching.used := by
  let d := s.representative p
  have strict : StrictOrder state.graph := state.graph_exact.symm ▸ s.residualOrder closed outer
  let m := state.matching.splice strict d (extendGraph_update s p d state.graph)
  have retained := state.matching.splice_loses_at_most_one strict d (extendGraph_update s p d state.graph)
  exact ⟨retained.1,retained.2,m.complete.count_exact⟩

/-- Read the change in width from the deleted class, the splice loss, and successful augmentations. -/
theorem Summary.WidthState.add_width_balance {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) (p : Fin k) :
    let step := state.add closed p
    step.state.width + step.rounds + (state.graph.vertices.contains (s.representative p)).toNat =
      state.width + (state.matching.used-step.startEdges) := by
  let step := state.add closed p
  have edgeCount := (state.add_cost closed p).2.2
  have retained := (state.add_cost closed p).1
  have vertexCount : step.state.graph.vertices.length + (state.graph.vertices.contains (s.representative p)).toNat =
      state.graph.vertices.length := extendGraph_count s p (s.representative p) state.graph
  have oldFits := state.matching.used_le
  have newFits := step.state.matching.used_le
  change step.state.graph.vertices.length - step.state.matching.used + step.rounds +
    (state.graph.vertices.contains (s.representative p)).toNat =
      state.graph.vertices.length-state.matching.used + (state.matching.used-step.startEdges)
  change step.startEdges + step.rounds = step.state.matching.used at edgeCount
  change step.startEdges ≤ state.matching.used at retained
  omega

theorem Summary.WidthState.add_rounds_le {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) (p : Fin k) :
    (state.add closed p).rounds ≤ state.width+1 := by
  let step := state.add closed p
  have balance := state.add_width_balance closed p
  have lost := (state.add_cost closed p).2.1
  change step.state.width + step.rounds + (state.graph.vertices.contains (s.representative p)).toNat =
    state.width + (state.matching.used-step.startEdges) at balance
  change state.matching.used ≤ step.startEdges+1 at lost
  change step.rounds ≤ state.width+1
  omega

theorem Summary.WidthState.add_width_eq {s : Summary k} {outer : List (Fin k)} (state : s.WidthState outer)
    (closed : s.Closed) (p : Fin k) :
    (state.add closed p).state.width = (WidthState.prepare s (p::outer)).width := by
  let left := (state.add closed p).state
  let right := WidthState.prepare s (p::outer)
  have size (a b : s.WidthState (p::outer)) : a.width = b.width := by
    obtain ⟨ga,ea,ma,sa⟩ := a
    obtain ⟨gb,eb,mb,sb⟩ := b
    subst ga gb
    have eq := Nat.le_antisymm (sb.isMaximum mb ma) (sa.isMaximum ma mb)
    change (s.residualGraph (p::outer)).vertices.length-ma.used = (s.residualGraph (p::outer)).vertices.length-mb.used
    rw [eq]
  exact size left right

end CVLab.HighLifeRowBlocks.Clause

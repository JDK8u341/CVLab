import CVLab.FiniteCutReuse

namespace CVLab.FiniteCapacityFlow

/-- Reserve fresh isolated addresses while sharing the old capacity tree. -/
def SparseNetwork.extend (net : SparseNetwork) (extra : Nat) : SparseNetwork :=
  ⟨net.size+extra,net.slots⟩

theorem SparseNetwork.extend_capacity (net : SparseNetwork) (extra i j : Nat) :
    (net.extend extra).capacity i j = net.capacity i j := rfl

theorem SparseNetwork.extend_dense_capacity (net : SparseNetwork) (old : net.KeysBounded) (extra i j : Nat) :
    (net.extend extra).dense.capacity i j = net.dense.capacity i j := by
  by_cases inside : i < net.size ∧ j < net.size
  · rw [net.dense_capacity inside.1 inside.2,
      (net.extend extra).dense_capacity (Nat.lt_of_lt_of_le inside.1 (Nat.le_add_right _ _))
        (Nat.lt_of_lt_of_le inside.2 (Nat.le_add_right _ _)),extend_capacity]
  · rw [Network.capacity_outside net.dense_square (by simpa using inside)]
    by_cases wider : i < (net.extend extra).size ∧ j < (net.extend extra).size
    · rw [(net.extend extra).dense_capacity wider.1 wider.2,extend_capacity,net.capacity_outside old inside]
    · exact Network.capacity_outside (net.extend extra).dense_square (by simpa using wider)

namespace CutReuse

variable {n source sink : Nat} {arcs : List WeightedArc}

/-- Increase the vertex count without rebuilding adjacency, changing old addresses, or searching. -/
@[inline] def Session.extendIsolated (session : Session n arcs source sink) (extra : Nat) :
    Session (n+extra) arcs source sink := by
  let net := session.run.residual
  let wider := net.extend extra
  have size : wider.dense.size = n+extra := by simp [wider,SparseNetwork.extend,net,session.residualSize]
  have bounded : ∀ a ∈ arcs, a.bounded (n+extra) := fun a used =>
    ⟨Nat.lt_of_lt_of_le (session.bounded a used).1 (Nat.le_add_right _ _),
      Nat.lt_of_lt_of_le (session.bounded a used).2 (Nat.le_add_right _ _)⟩
  have oldCap := net.extend_dense_capacity session.keysBounded extra
  have refCap := Network.capacity_ofArcs_extend (k := extra) arcs session.bounded
  have conserved : Conserved (Network.ofArcs (n+extra) arcs) wider.dense source sink := by
    refine ⟨size.trans (Network.size_ofArcs ..).symm,?_ ,?_⟩
    · intro i j
      change (net.extend extra).dense.capacity i j + (net.extend extra).dense.capacity j i = _
      rw [oldCap,oldCap,refCap,refCap]
      exact session.conserved.pairs i j
    · intro i hs ht
      rw [Network.rowTotal_extend (net := net.dense) (k := extra) net.dense_square
        (by simp [wider,SparseNetwork.extend]) oldCap,
        Network.rowTotal_extend (net := Network.ofArcs n arcs) (k := extra) (@Network.square_ofArcs n arcs)
          (by simp [Network.size_ofArcs]) refCap]
      exact session.conserved.rows i hs ht
  have closed : wider.dense.cutCost session.run.cut.reached = 0 := by
    apply Network.cutCost_zero
    intro i j left right
    change (net.extend extra).dense.capacity i j = 0
    rw [oldCap]
    have oldClosed := (Network.cutCost_zero_iff net.dense_square _).mp session.closed
    exact Nat.eq_zero_of_not_pos (fun h => by simpa [right] using oldClosed i j left h)
  refine ⟨bounded,Nat.lt_of_lt_of_le session.sourceBound (Nat.le_add_right _ _),
    Nat.lt_of_lt_of_le session.sinkBound (Nat.le_add_right _ _),session.distinct,
    session.rows,⟨wider,session.run.cut,0⟩,conserved,session.symmetric,?_,session.terminal,closed,
    session.slots_le,session.minimum,session.minimum_eq⟩
  intro p used
  have was := session.keysBounded p used
  exact ⟨Nat.lt_of_lt_of_le was.1 (Nat.le_add_right _ _),Nat.lt_of_lt_of_le was.2 (Nat.le_add_right _ _)⟩

theorem Session.extendIsolated_minimum (session : Session n arcs source sink) (extra : Nat) :
    (session.extendIsolated extra).minimum = session.minimum := rfl

theorem Session.extendIsolated_slots (session : Session n arcs source sink) (extra : Nat) :
    (session.extendIsolated extra).run.residual.slots = session.run.residual.slots := rfl

/-- Add a new address on a two-edge implication path, while retaining the original shortcut. -/
def bridgeArcs (fresh first last weight : Nat) : List WeightedArc :=
  [⟨first,fresh,weight⟩,⟨fresh,last,weight⟩]

private theorem bridgeArcs_bounded {first last n weight : Nat} (lo : first < n) (hi : last < n) :
    ∀ a ∈ bridgeArcs n first last weight, a.bounded (n+1) := by
  intro a used
  simp only [bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] at used
  rcases used with rfl | rfl
  · exact ⟨Nat.lt.step lo,Nat.lt_succ_self _⟩
  · exact ⟨Nat.lt_succ_self _,Nat.lt.step hi⟩

@[inline] def Session.bridge (session : Session n arcs source sink) (first last weight : Nat)
    (lo : first < n) (hi : last < n) : Session (n+1) (arcs++bridgeArcs n first last weight) source sink :=
  ((session.extendIsolated 1).appendSolve _ (bridgeArcs_bounded lo hi)).next

/-- A two-edge bridge introduces at most four directed residual slots. -/
theorem Session.bridge_slots (session : Session n arcs source sink) {first last : Nat} (weight : Nat)
    (lo : first < n) (hi : last < n) :
    (session.bridge first last weight lo hi).run.residual.slotCount ≤ session.run.residual.slotCount+4 := by
  exact ((session.extendIsolated 1).appendSolve _ (bridgeArcs_bounded lo hi)).slots_le

/-- If the old chosen cut respects the shortcut, inserting the path needs no augmentation. -/
theorem Session.bridge_keeps (session : Session n arcs source sink) {first last weight : Nat}
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) :
    (session.bridge first last weight lo hi).minimum = session.minimum ∧
      (session.bridge first last weight lo hi).run.augmentations = 0 := by
  let old := session.extendIsolated 1
  let added := bridgeArcs n first last weight
  let next := old.appendSolve added (bridgeArcs_bounded lo hi)
  let side := fun i => if i = n then session.run.cut.reached first else session.run.cut.reached i
  have legal : SourceSide source sink side := by
    have sourceNe := Nat.ne_of_lt session.sourceBound
    have sinkNe := Nat.ne_of_lt session.sinkBound
    exact ⟨by simpa [side,sourceNe] using session.terminal.1,by simpa [side,sinkNe] using session.terminal.2⟩
  have uncut : (Network.ofArcs (n+1) added).cutCost side = 0 := by
    rw [Network.cutCost_ofArcs _ _ (bridgeArcs_bounded lo hi)]
    cases atFirst : session.run.cut.reached first <;>
      simp [added,bridgeArcs,WeightedArc.crossing,side,Nat.ne_of_lt lo,Nat.ne_of_lt hi,atFirst,obey]
  have cost : (Network.ofArcs (n+1) arcs).cutCost side = session.minimum := by
    rw [Network.cutCost_ofArcs _ _ old.bounded,session.minimum_eq]
    apply congrArg List.sum
    apply List.map_congr_left
    intro a used
    have ports := session.bounded a used
    simp [WeightedArc.crossing,side,Nat.ne_of_lt ports.1,Nat.ne_of_lt ports.2]
  have best := next.next.optimal side legal
  rw [Network.cutCost_append _ _ _ old.bounded (bridgeArcs_bounded lo hi),cost,uncut] at best
  have update := next.minimum_eq
  have same : old.minimum = session.minimum := rfl
  have gain : next.gain = 0 := by omega
  change next.next.minimum = session.minimum ∧ next.next.run.augmentations = 0
  exact ⟨by omega,Nat.eq_zero_of_le_zero (gain ▸ next.rounds_le)⟩

end CutReuse
end CVLab.FiniteCapacityFlow

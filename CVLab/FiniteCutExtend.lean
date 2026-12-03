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

/-- Once a two-edge bridge is present, its shortcut does not affect cuts below the common arc weight. -/
theorem bridgeArcs_shortcut_truncated (arcs : List WeightedArc) (weight : Nat) (side : Nat → Bool) {first last : Nat}
    (lo : first < n) (hi : last < n) (bounded : ∀ a ∈ arcs, a.bounded (n+1)) :
    min ((Network.ofArcs (n+1) (⟨first,last,weight⟩::(arcs++bridgeArcs n first last weight))).cutCost side) weight =
    min ((Network.ofArcs (n+1) (arcs++bridgeArcs n first last weight)).cutCost side) weight := by
  let short : WeightedArc := ⟨first,last,weight⟩
  let links := bridgeArcs n first last weight
  have bounds : ∀ a ∈ arcs++links, a.bounded (n+1) := fun a used =>
    (List.mem_append.mp used).elim (bounded a) (bridgeArcs_bounded lo hi a)
  have also : ∀ a ∈ short::(arcs++links), a.bounded (n+1) := fun a used =>
    (List.mem_cons.mp used).elim (fun h => h.symm ▸ ⟨Nat.lt.step lo,Nat.lt.step hi⟩) (bounds a)
  change min ((Network.ofArcs _ (short::(arcs++links))).cutCost side) weight = _
  rw [Network.cutCost_ofArcs _ _ also,Network.cutCost_ofArcs _ _ bounds,List.map_cons,List.sum_cons]
  by_cases crosses : short.crossing side = 0
  · simp [crosses]
  · have heavy : weight ≤ ((arcs++links).map (·.crossing side)).sum := by
      rw [← Network.cutCost_ofArcs _ _ bounds,Network.cutCost_append _ _ _ bounded (bridgeArcs_bounded lo hi),
        Network.cutCost_ofArcs _ _ (bridgeArcs_bounded lo hi)]
      cases hfirst : side first <;> cases hlast : side last <;> cases hnew : side n <;>
        simp [short,links,bridgeArcs,WeightedArc.crossing,hfirst,hlast,hnew] at crosses ⊢ <;> omega
    rw [Nat.min_eq_right heavy,Nat.min_eq_right (Nat.le_trans heavy (Nat.le_add_left ..))]

/-- Removing the shortcut preserves the optimum whenever the bridge weight bounds the original minimum. -/
theorem bridgeArcs_shortcut_minimum (arcs : List WeightedArc) (weight : Nat) {first last : Nat}
    (lo : first < n) (hi : last < n) (bounded : ∀ a ∈ arcs, a.bounded (n+1))
    (full : Session (n+1) (⟨first,last,weight⟩::(arcs++bridgeArcs n first last weight)) source sink)
    (reduced : Session (n+1) (arcs++bridgeArcs n first last weight) source sink)
    (small : full.minimum ≤ weight) : full.minimum = reduced.minimum := by
  have low := reduced.optimal full.run.cut.reached full.terminal
  have cost := full.minimum_exact
  rw [Network.cutCost_ofArcs _ _ reduced.bounded] at low
  rw [Network.cutCost_ofArcs _ _ full.bounded,List.map_cons,List.sum_cons] at cost
  have reducedSmall : reduced.minimum ≤ weight := by omega
  have same (side : Nat → Bool) := bridgeArcs_shortcut_truncated arcs weight side lo hi bounded
  have upper := full.optimal reduced.run.cut.reached reduced.terminal
  have clipped := Nat.le_min.mpr ⟨upper,small⟩
  rw [same,← reduced.minimum_exact,Nat.min_eq_left reducedSmall] at clipped
  exact Nat.le_antisymm clipped (by omega)

/-- Extend a closed cut by copying the first endpoint's bit. No reachability search or row total is needed. -/
@[inline] def Session.bridgeClosed (session : Session n arcs source sink) (first last weight : Nat)
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) :
    Session (n+1) (arcs++bridgeArcs n first last weight) source sink := by
  let wide := session.extendIsolated 1
  let cut := session.run.cut.set n (session.run.cut.reached first)
  have keep {i : Nat} (old : i < n) : cut.reached i = session.run.cut.reached i := by
    simp [cut,StoredCut.set_reached,Nat.ne_of_gt old]
  have fresh : cut.reached n = session.run.cut.reached first := by simp [cut,StoredCut.set_reached]
  have legal : SourceSide source sink cut.reached := ⟨(keep session.sourceBound).trans session.terminal.1,
    (keep session.sinkBound).trans session.terminal.2⟩
  have shut : wide.run.residual.dense.cutCost cut.reached = 0 := by
    apply Network.cutCost_zero
    intro i j fromOn toOff
    have cap := session.run.residual.extend_dense_capacity session.keysBounded 1 i j
    change wide.run.residual.dense.capacity i j = session.run.residual.dense.capacity i j at cap
    rw [cap]
    apply Nat.eq_zero_of_not_pos
    intro live
    obtain ⟨left,right⟩ := Network.capacity_bounds session.run.residual.dense_square live
    rw [session.run.residual.dense_size,session.residualSize] at left right
    rw [keep left] at fromOn
    rw [keep right] at toOff
    have forces := (Network.cutCost_zero_iff session.run.residual.dense_square _).mp session.closed i j fromOn live
    simp [toOff] at forces
  let prepared := wide.withCut cut legal shut
  let added := bridgeArcs n first last weight
  have uncut : ∀ a ∈ added, a.crossing prepared.run.cut.reached = 0 := by
    intro a used
    change a.crossing cut.reached = 0
    simp only [added,bridgeArcs,List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl
    · simp [WeightedArc.crossing,keep lo,fresh]
    · cases bit : session.run.cut.reached first <;> simp [WeightedArc.crossing,fresh,keep hi,bit,obey]
  exact prepared.appendClosed added (bridgeArcs_bounded lo hi) uncut

theorem Session.bridgeClosed_minimum (session : Session n arcs source sink) {first last weight : Nat}
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) :
    (session.bridgeClosed first last weight lo hi obey).minimum = session.minimum ∧
      (session.bridgeClosed first last weight lo hi obey).run.augmentations = 0 := ⟨rfl,rfl⟩

theorem Session.bridgeClosed_reached (session : Session n arcs source sink) {first last weight : Nat}
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) (i : Nat) :
    (session.bridgeClosed first last weight lo hi obey).run.cut.reached i =
      if n = i then session.run.cut.reached first else session.run.cut.reached i :=
  session.run.cut.set_reached n i (session.run.cut.reached first)

theorem Session.bridgeClosed_cut_storage (session : Session n arcs source sink) {first last weight : Nat}
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) :
    (session.bridgeClosed first last weight lo hi obey).run.cut.search = session.run.cut.search ∧
      (session.bridgeClosed first last weight lo hi obey).run.cut.adjusted.size ≤ session.run.cut.adjusted.size+1 :=
  ⟨rfl,session.run.cut.set_size_le n (session.run.cut.reached first)⟩

theorem Session.bridgeClosed_slots (session : Session n arcs source sink) (weight : Nat) {first last : Nat}
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) :
    (session.bridgeClosed first last weight lo hi obey).run.residual.slotCount ≤ session.run.residual.slotCount+4 :=
  (session.extendIsolated 1).run.residual.grow_slots (bridgeArcs n first last weight)

theorem Session.bridgeClosed_capacity (session : Session n arcs source sink) (weight : Nat) {first last : Nat}
    (lo : first < n) (hi : last < n)
    (obey : session.run.cut.reached first = true → session.run.cut.reached last = true) :
    let net := (session.bridgeClosed first last weight lo hi obey).run.residual
    weight ≤ net.capacity first n ∧ weight ≤ net.capacity n last := by
  let wide := (session.extendIsolated 1).run.residual
  let links := bridgeArcs n first last weight
  let net := wide.grow links
  have size : wide.size = n+1 := (session.extendIsolated 1).residualSize
  have bound : ∀ a ∈ links, a.bounded wide.size := fun a used => size.symm ▸ bridgeArcs_bounded lo hi a used
  have amount (i j : Nat) (insideI : i < n+1) (insideJ : j < n+1) :
      net.capacity i j = wide.dense.capacity i j + (Network.ofArcs (n+1) links).capacity i j := by
    have widened : net.size = n+1 := by simp [net,size]
    rw [← net.dense_capacity (widened.symm ▸ insideI) (widened.symm ▸ insideJ)]
    simpa only [size] using wide.grow_dense links bound i j
  let a : WeightedArc := ⟨first,n,weight⟩
  let b : WeightedArc := ⟨n,last,weight⟩
  have aBound : a.bounded (n+1) := ⟨Nat.lt.step lo,Nat.lt_succ_self _⟩
  have bBound : b.bounded (n+1) := ⟨Nat.lt_succ_self _,Nat.lt.step hi⟩
  change weight ≤ net.capacity first n ∧ weight ≤ net.capacity n last
  constructor
  · rw [amount _ _ (Nat.lt.step lo) (Nat.lt_succ_self _)]
    change weight ≤ wide.dense.capacity first n + (Network.ofArcs (n+1) [a,b]).capacity first n
    rw [Network.capacity_ofArcs_cons _ _ _ aBound,if_pos ⟨rfl,rfl⟩]
    dsimp only [a]
    omega
  · rw [amount _ _ (Nat.lt_succ_self _) (Nat.lt.step hi)]
    change weight ≤ wide.dense.capacity n last + (Network.ofArcs (n+1) [a,b]).capacity n last
    rw [Network.capacity_ofArcs_cons _ _ _ aBound,Network.capacity_singleArc _ _ bBound,if_pos ⟨rfl,rfl⟩]
    dsimp only [b]
    omega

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

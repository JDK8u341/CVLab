import CVLab.FiniteCutReuse

namespace CVLab.FiniteCapacityFlow

open Std

private def toArc (entry : Arc × Nat) : WeightedArc := ⟨entry.1.1,entry.1.2,entry.2⟩

private def SparseNetwork.positiveEntries (net : SparseNetwork) : List (Arc × Nat) :=
  net.slots.toList.filter fun entry => 0 < entry.2

/-- A single positive capacity per ordered endpoint pair. The reverse zero slots stay in the seed. -/
def SparseNetwork.positiveArcs (net : SparseNetwork) : List WeightedArc := net.positiveEntries.map toArc

private theorem SparseNetwork.positiveEntry (net : SparseNetwork) (p : Arc) (c : Nat) :
    (p,c) ∈ net.positiveEntries ↔ net.slots[p]? = some c ∧ 0 < c := by
  simp [positiveEntries]

theorem SparseNetwork.positiveArcs_exact (net : SparseNetwork) (i j c : Nat) :
    (⟨i,j,c⟩ : WeightedArc) ∈ net.positiveArcs ↔ c = net.capacity i j ∧ 0 < c := by
  have entries : (⟨i,j,c⟩ : WeightedArc) ∈ net.positiveArcs ↔ ((i,j),c) ∈ net.positiveEntries := by
    rw [positiveArcs,List.mem_map]
    constructor
    · rintro ⟨⟨⟨u,v⟩,w⟩,used,same⟩
      obtain ⟨rfl,rfl,rfl⟩ := WeightedArc.mk.inj same
      exact used
    · exact fun used => ⟨((i,j),c),used,rfl⟩
  rw [entries,net.positiveEntry]
  unfold SparseNetwork.capacity
  rw [TreeMap.getD_eq_getD_getElem?]
  cases value : net.slots[(i,j)]? <;> simp [eq_comm]

theorem SparseNetwork.positiveArcs_bounded (net : SparseNetwork) (bounded : net.KeysBounded) :
    ∀ a ∈ net.positiveArcs, a.bounded net.size := by
  intro a used
  obtain ⟨⟨⟨i,j⟩,c⟩,here,rfl⟩ := List.mem_map.mp used
  have entry := ((net.positiveEntry (i,j) c).mp here).1
  apply bounded (i,j)
  rw [TreeMap.mem_iff_isSome_getElem?,entry]
  rfl

theorem SparseNetwork.positiveArcs_length_le (net : SparseNetwork) : net.positiveArcs.length ≤ net.slotCount := by
  simpa [positiveArcs,positiveEntries,slotCount] using
    (List.length_filter_le (p := fun entry : Arc × Nat => decide (0 < entry.2)) (l := net.slots.toList))

private theorem lookup_exact (entries : List (Arc × Nat)) (unique : entries.Pairwise (fun a b => a.1 ≠ b.1))
    (p : Arc) (c : Nat) : entries.lookup p = some c ↔ (p,c) ∈ entries := by
  induction entries with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨different,tail⟩ := List.pairwise_cons.mp unique
    obtain ⟨q,w⟩ := head
    by_cases same : q = p
    · subst q
      have missing : (p,c) ∉ rest := fun used => different _ used rfl
      simp [missing,eq_comm]
    · have misses : (p == q) = false := beq_eq_false_iff_ne.mpr (Ne.symm same)
      simp [List.lookup_cons,misses,Ne.symm same,ih tail,Prod.mk.injEq]

private theorem SparseNetwork.positiveEntries_distinct (net : SparseNetwork) :
    net.positiveEntries.Pairwise (fun a b => a.1 ≠ b.1) :=
  ((TreeMap.distinct_keys_toList (t := net.slots)).imp
    (fun h same => h (compare_eq_iff_eq.mpr same))).sublist List.filter_sublist

private theorem SparseNetwork.positiveEntries_lookup (net : SparseNetwork) (p : Arc) :
    (net.positiveEntries.lookup p).getD 0 = net.slots.getD p 0 := by
  have unique := net.positiveEntries_distinct
  rw [TreeMap.getD_eq_getD_getElem?]
  cases read : net.slots[p]? with
  | none =>
    cases found : net.positiveEntries.lookup p with
    | none => rfl
    | some c =>
      have hit := (net.positiveEntry p c).mp ((lookup_exact _ unique p c).mp found)
      simp [read] at hit
  | some w =>
    by_cases positive : 0 < w
    · have used := (net.positiveEntry p w).mpr ⟨read,positive⟩
      rw [(lookup_exact _ unique p w).mpr used]
    · cases found : net.positiveEntries.lookup p with
      | none => simpa using (Nat.eq_zero_of_not_pos positive).symm
      | some c =>
        obtain ⟨eq,live⟩ := (net.positiveEntry p c).mp ((lookup_exact _ unique p c).mp found)
        rw [read,Option.some.injEq] at eq
        exact (positive (eq ▸ live)).elim

private theorem capacity_entries (n : Nat) (entries : List (Arc × Nat))
    (unique : entries.Pairwise (fun a b => a.1 ≠ b.1))
    (bounded : ∀ a ∈ entries.map toArc, a.bounded n) (i j : Nat) :
    (Network.ofArcs n (entries.map toArc)).capacity i j = (entries.lookup (i,j)).getD 0 := by
  induction entries with
  | nil => simp
  | cons head rest ih =>
    obtain ⟨different,tail⟩ := List.pairwise_cons.mp unique
    obtain ⟨⟨u,v⟩,w⟩ := head
    simp only [List.map_cons] at bounded ⊢
    rw [Network.capacity_ofArcs_cons n _ _ (bounded _ List.mem_cons_self),
      ih tail (fun a used => bounded a (List.mem_cons_of_mem _ used))]
    by_cases eq : (u,v) = (i,j)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have missing : rest.lookup (u,v) = none := by
        rw [List.lookup_eq_none_iff]
        intro x used
        simpa [Ne.symm] using different x used
      simp [missing,toArc]
    · have differentPorts : ¬(u = i ∧ v = j) := by simpa using eq
      have misses : ((i,j) == (u,v)) = false := beq_eq_false_iff_ne.mpr (Ne.symm eq)
      simp [List.lookup_cons,misses,toArc,differentPorts]

theorem SparseNetwork.positiveArcs_dense (net : SparseNetwork) (bounded : net.KeysBounded) :
    Network.ofArcs net.size net.positiveArcs = net.dense := by
  apply SparseNetwork.dense_ext (by simp [Network.size_ofArcs]) (Network.square_ofArcs _ _) net.dense_square
  intro i j hi hj
  have unique := net.positiveEntries_distinct
  rw [positiveArcs,capacity_entries _ _ unique (net.positiveArcs_bounded bounded),net.positiveEntries_lookup,
    net.dense_capacity (by simpa [Network.size_ofArcs] using hi) (by simpa [Network.size_ofArcs] using hj)]
  rfl

/-- Exactly one compact arc is emitted for a positive directed capacity. -/
theorem SparseNetwork.positiveArcs_distinct (net : SparseNetwork) :
    net.positiveArcs.Pairwise (fun a b => (a.tail,a.head) ≠ (b.tail,b.head)) := by
  rw [positiveArcs,List.pairwise_map]
  exact net.positiveEntries_distinct.imp (by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩ h; exact h)

/-- Every inventory for the same capacities must represent each positive directed pair. -/
theorem SparseNetwork.positiveArcs_length_le_of_dense (net : SparseNetwork) (valid : net.KeysBounded)
    (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded net.size)
    (same : Network.ofArcs net.size arcs = net.dense) : net.positiveArcs.length ≤ arcs.length := by
  let pair := fun a : WeightedArc => (a.tail,a.head)
  have unique : (net.positiveArcs.map pair).Nodup := List.pairwise_map.mpr net.positiveArcs_distinct
  have included : ∀ p ∈ net.positiveArcs.map pair, p ∈ arcs.map pair := by
    intro p used
    obtain ⟨⟨i,j,w⟩,present,rfl⟩ := List.mem_map.mp used
    obtain ⟨weight,positive⟩ := (net.positiveArcs_exact i j w).mp present
    have portBound := net.positiveArcs_bounded valid _ present
    have capacity : (Network.ofArcs net.size arcs).capacity i j = net.capacity i j := by
      rw [same]
      exact net.dense_capacity portBound.1 portBound.2
    have live : 0 < (Network.ofArcs net.size arcs).capacity i j := by rwa [capacity,← weight]
    obtain ⟨a,here,tail,head,_⟩ := (Network.capacity_ofArcs_positive net.size arcs bounded i j).mp live
    exact List.mem_map.mpr ⟨a,here,Prod.ext tail head⟩
  simpa only [List.length_map] using nodup_length_of_subset _ _ unique included

theorem SparseNetwork.positiveArcs_ofArcs_length_le (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) : (SparseNetwork.ofArcs n arcs).positiveArcs.length ≤ arcs.length := by
  have size : (SparseNetwork.ofArcs n arcs).size = n := by simp
  exact (SparseNetwork.ofArcs n arcs).positiveArcs_length_le_of_dense (SparseNetwork.ofArcs_bounded n arcs bounded)
    arcs (by simpa only [size] using bounded) (by rw [size,SparseNetwork.dense_ofArcs n arcs bounded])

theorem SparseNetwork.positiveArcs_cost (net : SparseNetwork) (bounded : net.KeysBounded) (side : Nat → Bool) :
    (net.positiveArcs.map (fun a => a.crossing side)).sum = net.dense.cutCost side := by
  rw [← net.positiveArcs_dense bounded,Network.cutCost_ofArcs _ _ (net.positiveArcs_bounded bounded)]

theorem SparseNetwork.positiveArcs_ofArcs_cost (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (side : Nat → Bool) :
    ((SparseNetwork.ofArcs n arcs).positiveArcs.map (fun a => a.crossing side)).sum =
      (arcs.map (fun a => a.crossing side)).sum := by
  rw [SparseNetwork.positiveArcs_cost _ (SparseNetwork.ofArcs_bounded n arcs bounded),
    SparseNetwork.dense_ofArcs n arcs bounded,Network.cutCost_ofArcs n arcs bounded]

namespace CutReuse

private structure CompactRun (n : Nat) (arcs : List WeightedArc) (source sink : Nat) where
  rows : PersistentNeighbors arcs
  compact : {xs : List WeightedArc // xs = (SparseNetwork.ofArcs n arcs).positiveArcs}
  result : SparseNetwork.Continuation (SparseNetwork.ofArcs n arcs) source sink

private def compactRun (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) : CompactRun n arcs source sink := by
  let seed := SparseNetwork.ofArcs n arcs
  let compact := seed.positiveArcs
  have seedBounded := SparseNetwork.ofArcs_bounded n arcs bounded
  have compactBounded : ∀ a ∈ compact, a.bounded n := by
    simpa [seed] using seed.positiveArcs_bounded seedBounded
  have same := (seed.positiveArcs_dense seedBounded).trans (SparseNetwork.dense_ofArcs n arcs bounded)
  let rows := (PersistentNeighbors.ofArcs compact).rebaseNetwork n compactBounded bounded
    (by simpa [seed,compact] using same)
  have flow : Conserved (Network.ofArcs n arcs) seed.dense source sink := by
    rw [SparseNetwork.dense_ofArcs n arcs bounded]
    exact ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨rows,⟨compact,rfl⟩,seed.resume (rows.index n bounded) flow (SparseNetwork.ofArcs_symmetric n arcs)
    (by simpa [seed] using sourceBound) (by simpa [seed] using sinkBound) distinct⟩

private theorem compactRun_exact (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    (Network.ofArcs n arcs).saturate source sink =
      some (compactRun n arcs bounded sourceBound sinkBound distinct).result.run.dense := by
  rw [← SparseNetwork.dense_ofArcs n arcs bounded]
  exact (compactRun n arcs bounded sourceBound sinkBound distinct).result.exact

/-- Build search rows and compute the initial cut price using positive aggregate capacities. The
returned checkpoint still accepts edits against the original ordered occurrence list. -/
def startCompact (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) : Session n arcs source sink := by
  let prepared := compactRun n arcs bounded sourceBound sinkBound distinct
  let run := prepared.result.run
  let minimum := (prepared.compact.val.map (fun a => a.crossing run.cut.reached)).sum
  have boundedSeed := SparseNetwork.ofArcs_bounded n arcs bounded
  have cost : minimum = (arcs.map (fun a => a.crossing run.cut.reached)).sum := by
    unfold minimum
    rw [prepared.compact.property,SparseNetwork.positiveArcs_ofArcs_cost n arcs bounded]
  have count : run.residual.slotCount ≤ 2*arcs.length :=
    prepared.result.sameSlots.symm ▸ SparseNetwork.slots_ofArcs_le n arcs
  exact Session.ofColdRun bounded sourceBound sinkBound distinct prepared.rows run
    (compactRun_exact n arcs bounded sourceBound sinkBound distinct) prepared.result.symmetric
    (prepared.result.keysBounded boundedSeed) count minimum cost

theorem startCompact_run_eq (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    (startCompact n arcs bounded sourceBound sinkBound distinct).run.searchResult =
      (start n arcs bounded sourceBound sinkBound distinct).run.searchResult :=
  Option.some.inj ((compactRun_exact n arcs bounded sourceBound sinkBound distinct).symm.trans
    (start_run_exact n arcs bounded sourceBound sinkBound distinct))

theorem startCompact_slots (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    (startCompact n arcs bounded sourceBound sinkBound distinct).run.residual.slotCount =
      (SparseNetwork.ofArcs n arcs).slotCount := (compactRun n arcs bounded sourceBound sinkBound distinct).result.sameSlots

theorem startCompact_reads (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) {source sink : Nat}
    (sourceBound : source < n) (sinkBound : sink < n) (distinct : source ≠ sink) :
    let compact := startCompact n arcs bounded sourceBound sinkBound distinct
    let original := start n arcs bounded sourceBound sinkBound distinct
    compact.minimum = original.minimum ∧ compact.run.cut.reached = original.run.cut.reached := by
  dsimp only
  have same := startCompact_run_eq n arcs bounded sourceBound sinkBound distinct
  have reached : (startCompact n arcs bounded sourceBound sinkBound distinct).run.cut.reached =
      (start n arcs bounded sourceBound sinkBound distinct).run.cut.reached :=
    congrArg (fun result : Result => result.cut.reached) same
  constructor
  · rw [(startCompact n arcs bounded sourceBound sinkBound distinct).minimum_eq,
      (start n arcs bounded sourceBound sinkBound distinct).minimum_eq,reached]
  · exact reached

end CutReuse

end CVLab.FiniteCapacityFlow

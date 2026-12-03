import CVLab.WeightedChainDecomposition

namespace CVLab.WeightedMatchingResidual

open FiniteCapacityFlow (Network)
open WeightedPosetCut (Matrix total outgoing incoming selected)
open WeightedChainDecomposition (Order MatchingValid)

variable {n : Nat}

def source (n : Nat) : Nat := 2*n

def sink (n : Nat) : Nat := source n+1

def right (i : Fin n) : Nat := n+i.val

/-- Reverse comparison arcs store the current matching. -/
def matching (net : Network) (n : Nat) : Matrix n :=
  fun i j => net.capacity (right j) i.val

structure Consistent (net : Network) (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) : Prop where
  valid : MatchingValid before weight (matching net n)
  sourceCapacity : ∀ i : Fin n,
    net.capacity (source n) i.val + outgoing (matching net n) i = weight i
  sinkCapacity : ∀ j : Fin n,
    net.capacity (right j) (sink n) + incoming (matching net n) j = weight j
  comparisonOpen : ∀ {i j : Fin n}, before i j = true → 0 < net.capacity i.val (right j)

private def initialCapacity (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (large i j : Nat) : Nat :=
  if start : i = source n ∧ j < n then weight ⟨j,start.2⟩
  else if stop : n ≤ i ∧ i < source n ∧ j = sink n then weight ⟨i-n,by unfold source at stop; omega⟩
  else if compare : i < n ∧ n ≤ j ∧ j < source n then
    if before ⟨i,compare.1⟩ ⟨j-n,by unfold source at compare; omega⟩ then large else 0
  else 0

def initial (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) : Network :=
  Network.ofFn (sink n+1) (initialCapacity before weight (1+total weight))

private theorem initial_reverse (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (i j : Fin n) : matching (initial before weight) n i j = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [matching,initial,Network.capacity_ofFn _ _ (by unfold right sink source; omega)
    (by unfold sink source; omega)]
  have noStart : right j ≠ source n := by unfold right source; omega
  have noEnd : i.val ≠ sink n := by unfold sink source; omega
  have notLeft : ¬ right j < n := by unfold right; omega
  simp [initialCapacity,noStart,noEnd,notLeft]

private theorem initial_source (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (i : Fin n) : (initial before weight).capacity (source n) i.val = weight i := by
  have hi := i.isLt
  rw [initial,Network.capacity_ofFn _ _ (by unfold sink; omega) (by unfold sink source; omega)]
  simp [initialCapacity,hi]

private theorem initial_sink (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (j : Fin n) : (initial before weight).capacity (right j) (sink n) = weight j := by
  have hj := j.isLt
  rw [initial,Network.capacity_ofFn _ _ (by unfold right sink source; omega) (by omega)]
  have noStart : right j ≠ source n := by unfold right source; omega
  have endGe : n ≤ right j := by unfold right; omega
  have endLt : right j < source n := by unfold right source; omega
  have same : right j - n = j.val := by unfold right; omega
  simp [initialCapacity,noStart,endGe,endLt,same]

private theorem initial_comparison (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    {i j : Fin n} (related : before i j = true) :
    0 < (initial before weight).capacity i.val (right j) := by
  have hi := i.isLt
  have hj := j.isLt
  rw [initial,Network.capacity_ofFn _ _ (by unfold sink source; omega) (by unfold right sink source; omega)]
  have noStart : i.val ≠ source n := by unfold source; omega
  have notRight : ¬ n ≤ i.val := Nat.not_le_of_lt hi
  have dstGe : n ≤ right j := by unfold right; omega
  have dstLt : right j < source n := by unfold right source; omega
  have same : right j - n = j.val := by unfold right; omega
  simp [initialCapacity,noStart,notRight,hi,dstGe,dstLt,same,related,Nat.add_comm]
  omega

theorem initial_consistent (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) :
    Consistent (initial before weight) before weight := by
  have zero (f : Fin n → Nat) (vanish : ∀ i, f i = 0) : total f = 0 := by
    unfold total
    generalize List.finRange n = xs
    induction xs with
    | nil => rfl
    | cons i rest ih => simp [vanish,ih]
  have out (i : Fin n) : outgoing (matching (initial before weight) n) i = 0 :=
    zero _ (initial_reverse before weight i)
  have inc (j : Fin n) : incoming (matching (initial before weight) n) j = 0 :=
    zero _ (fun i => initial_reverse before weight i j)
  exact ⟨⟨fun i => by simp [out,inc],fun i j positive => by
    rw [initial_reverse] at positive
    exact False.elim (Nat.lt_irrefl _ positive)⟩,
    fun i => by simp [initial_source,out],
    fun j => by simp [initial_sink,inc],
    initial_comparison before weight⟩

/-- A terminal search labels the source side and closes it under every positive residual arc. -/
structure ClosedCut (size : Nat) (net : Network) (reached : Nat → Bool) : Prop where
  sourceIn : reached (source size) = true
  sinkOut : reached (sink size) = false
  closed : ∀ {i j}, reached i = true → 0 < net.capacity i j → reached j = true

def picked (reached : Nat → Bool) (i : Fin n) : Bool :=
  selected (fun j : Fin n => reached j.val) (fun j : Fin n => reached (right j)) i

theorem Consistent.toCut {net : Network} {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    (coherent : Consistent net before weight) (trans : Order before) (positive : ∀ i, 0 < weight i)
    {reached : Nat → Bool} (closed : ClosedCut n net reached) :
    WeightedPosetCut.Valid before weight (matching net n) (fun i => reached i.val) (fun j => reached (right j)) := by
  refine ⟨positive,trans.trans,fun {i j} => coherent.valid.2 i j,?_,?_,?_,?_⟩
  · intro i missed
    have exhausted : net.capacity (source n) i.val = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.le_of_not_lt (fun excess => Bool.noConfusion (missed.symm.trans (closed.closed closed.sourceIn excess)))
    simpa only [exhausted,Nat.zero_add] using coherent.sourceCapacity i
  · intro j seen
    have exhausted : net.capacity (right j) (sink n) = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact Nat.le_of_not_lt (fun excess => Bool.noConfusion (closed.sinkOut.symm.trans (closed.closed seen excess)))
    simpa only [exhausted,Nat.zero_add] using coherent.sinkCapacity j
  · exact fun seen related => closed.closed seen (coherent.comparisonOpen related)
  · exact fun seen positive => closed.closed seen positive

/-- A coherent terminal residual matrix yields both sides of an exact weighted width witness. -/
theorem Consistent.cutWitness {net : Network} {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    (coherent : Consistent net before weight) (order : Order before) (positive : ∀ i, 0 < weight i)
    {reached : Nat → Bool} (closed : ClosedCut n net reached) :
    let decomposition := WeightedChainDecomposition.decompose order
      (WeightedChainDecomposition.Flow.ofMatching weight (matching net n)) coherent.valid.flow_valid
    (∀ i j, picked reached i = true → picked reached j = true → before i j = false) ∧
      (∀ i, (decomposition.chains.map (fun chain => chain.coverage i)).sum = weight i) ∧
      (decomposition.chains.map WeightedChainDecomposition.WeightedPath.copies).sum =
        total (fun i => WeightedPosetCut.mask (picked reached i) (weight i)) := by
  let cut := coherent.toCut order positive closed
  exact ⟨fun _ _ => cut.antichain,coherent.valid.cover_exact order,coherent.valid.cover_matches_cut order cut⟩

end CVLab.WeightedMatchingResidual

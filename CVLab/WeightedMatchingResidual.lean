import CVLab.WeightedChainDecomposition
import CVLab.FlowSeed

namespace CVLab.WeightedMatchingResidual

open FiniteCapacityFlow (Network)
open WeightedPosetCut (Matrix total outgoing incoming selected total_zero term_le_total)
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

theorem initial_size (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) :
    (initial before weight).size = sink n+1 := Network.size_ofFn _ _

theorem initial_square (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) :
    (initial before weight).Square := Network.square_ofFn _ _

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

private theorem vertices_sum (n : Nat) (f : Nat → Nat) :
    ((List.range (sink n+1)).map f).sum =
      total (fun i : Fin n => f i.val) + total (fun i : Fin n => f (right i)) + f (source n) + f (sink n) := by
  have indexes : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem
    · simp
    · intro i a b
      simp
  have sumAppend (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
    induction a <;> simp_all [Nat.add_assoc]
  unfold total
  rw [List.range_succ,sink,List.range_succ,source,show 2*n = n+n by omega,List.range_add]
  simp only [List.map_append,List.map_singleton]
  rw [← indexes]
  simp [List.map_map,Function.comp_def,right,sumAppend,Nat.add_assoc]

private theorem row_partition (net : Network) (size : net.size = sink n+1) (v : Nat) :
    net.rowTotal v = total (fun i : Fin n => net.capacity v i.val) +
      total (fun i : Fin n => net.capacity v (right i)) +
      net.capacity v (source n) + net.capacity v (sink n) := by
  unfold Network.rowTotal
  rw [size,vertices_sum]

private theorem initialShape (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    {i j : Nat} (boundedI : i < sink n+1) (boundedJ : j < sink n+1) :
    (initial before weight).capacity i j = initialCapacity before weight (1+total weight) i j :=
  Network.capacity_ofFn _ _ boundedI boundedJ

private theorem leftRow (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i j : Fin n) :
    (initial before weight).capacity i.val j.val + (initial before weight).capacity j.val i.val = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [initialShape _ _ (by unfold sink source; omega) (by unfold sink source; omega),
    initialShape _ _ (by unfold sink source; omega) (by unfold sink source; omega)]
  have a : i.val ≠ source n := by unfold source; omega
  have b : j.val ≠ source n := by unfold source; omega
  simp [initialCapacity,a,b,Nat.not_le_of_lt hi,Nat.not_le_of_lt hj]

private theorem rightRow (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i j : Fin n) :
    (initial before weight).capacity (right i) (right j) + (initial before weight).capacity (right j) (right i) = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [initialShape _ _ (by unfold right sink source; omega) (by unfold right sink source; omega),
    initialShape _ _ (by unfold right sink source; omega) (by unfold right sink source; omega)]
  have a : right i ≠ source n := by unfold right source; omega
  have b : right j ≠ source n := by unfold right source; omega
  have c : right i ≠ sink n := by unfold right sink source; omega
  have d : right j ≠ sink n := by unfold right sink source; omega
  have e : ¬ right i < n := by unfold right; omega
  have f : ¬ right j < n := by unfold right; omega
  simp [initialCapacity,a,b,c,d,e,f]

private theorem leftToSource (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i : Fin n) :
    (initial before weight).capacity i.val (source n) = 0 := by
  have hi := i.isLt
  rw [initialShape _ _ (by unfold sink source; omega) (by unfold sink; omega)]
  have a : i.val ≠ source n := by unfold source; omega
  simp [initialCapacity,a,Nat.not_le_of_lt hi]

private theorem leftSink (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i : Fin n) :
    (initial before weight).capacity i.val (sink n) + (initial before weight).capacity (sink n) i.val = 0 := by
  have hi := i.isLt
  rw [initialShape _ _ (by unfold sink source; omega) (by omega),
    initialShape _ _ (by omega) (by unfold sink source; omega)]
  have a : i.val ≠ source n := by unfold source; omega
  have b : sink n ≠ source n := by unfold sink; omega
  have c : ¬ sink n < source n := by unfold sink; omega
  have d : ¬ sink n < n := by unfold sink source; omega
  simp [initialCapacity,a,b,c,d,Nat.not_le_of_lt hi]

private theorem rightSource (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i : Fin n) :
    (initial before weight).capacity (right i) (source n) + (initial before weight).capacity (source n) (right i) = 0 := by
  have hi := i.isLt
  rw [initialShape _ _ (by unfold right sink source; omega) (by unfold sink; omega),
    initialShape _ _ (by unfold sink; omega) (by unfold right sink source; omega)]
  have a : right i ≠ source n := by unfold right source; omega
  have b : source n ≠ sink n := by unfold sink; omega
  have c : ¬ right i < n := by unfold right; omega
  have d : ¬ source n < n := by unfold source; omega
  simp [initialCapacity,a,b,c,d]

private theorem sinkToRight (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i : Fin n) :
    (initial before weight).capacity (sink n) (right i) = 0 := by
  have hi := i.isLt
  rw [initialShape _ _ (by omega) (by unfold right sink source; omega)]
  have b : sink n ≠ source n := by unfold sink; omega
  have c : ¬ sink n < source n := by unfold sink; omega
  have d : ¬ sink n < n := by unfold sink source; omega
  simp [initialCapacity,b,c,d]

private theorem comparisonPair (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (i j : Fin n) :
    (initial before weight).capacity i.val (right j) + matching (initial before weight) n i j =
      if before i j then 1+total weight else 0 := by
  have hi := i.isLt
  have hj := j.isLt
  rw [initial_reverse,initialShape _ _ (by unfold sink source; omega) (by unfold right sink source; omega)]
  have a : i.val ≠ source n := by unfold source; omega
  have b : n ≤ right j := by unfold right; omega
  have c : right j < source n := by unfold right source; omega
  have d : right j - n = j.val := by unfold right; omega
  simp [initialCapacity,a,Nat.not_le_of_lt hi,hi,b,c,d]

/-- Pair capacities and internal row totals imply the matching-specific residual invariants. -/
theorem consistent_of_conserved {before : Fin n → Fin n → Bool} {weight : Fin n → Nat} {net : Network}
    (conserved : FiniteCapacityFlow.Conserved (initial before weight) net (source n) (sink n)) :
    Consistent net before weight := by
  let start := initial before weight
  have size : net.size = sink n+1 := conserved.size.trans (initial_size before weight)
  have internalLeft (i : Fin n) : net.rowTotal i.val = start.rowTotal i.val := by
    have bound := i.isLt
    exact conserved.rows _ (by unfold source; omega) (by unfold sink source; omega)
  have internalRight (j : Fin n) : net.rowTotal (right j) = start.rowTotal (right j) := by
    have bound := j.isLt
    exact conserved.rows _ (by unfold right source; omega) (by unfold right sink source; omega)
  have noLeft (i j : Fin n) : net.capacity i.val j.val = 0 :=
    (Nat.eq_zero_of_add_eq_zero ((conserved.pairs i.val j.val).trans (leftRow before weight i j))).1
  have noRight (i j : Fin n) : net.capacity (right i) (right j) = 0 :=
    (Nat.eq_zero_of_add_eq_zero ((conserved.pairs (right i) (right j)).trans (rightRow before weight i j))).1
  have noLeftSink (i : Fin n) : net.capacity i.val (sink n) = 0 :=
    (Nat.eq_zero_of_add_eq_zero ((conserved.pairs i.val (sink n)).trans (leftSink before weight i))).1
  have noRightSource (i : Fin n) : net.capacity (right i) (source n) = 0 :=
    (Nat.eq_zero_of_add_eq_zero ((conserved.pairs (right i) (source n)).trans (rightSource before weight i))).1
  have originalsLeft (i j : Fin n) : start.capacity i.val j.val = 0 :=
    (Nat.eq_zero_of_add_eq_zero (leftRow before weight i j)).1
  have originalsRight (i j : Fin n) : start.capacity (right i) (right j) = 0 :=
    (Nat.eq_zero_of_add_eq_zero (rightRow before weight i j)).1
  have originalsSink (i : Fin n) : start.capacity i.val (sink n) = 0 :=
    (Nat.eq_zero_of_add_eq_zero (leftSink before weight i)).1
  have originalsSource (i : Fin n) : start.capacity (right i) (source n) = 0 :=
    (Nat.eq_zero_of_add_eq_zero (rightSource before weight i)).1
  have comparison (i j : Fin n) : net.capacity i.val (right j) + matching net n i j = start.capacity i.val (right j) := by
    have pair := conserved.pairs i.val (right j)
    change _ = start.capacity i.val (right j) + matching start n i j at pair
    simpa only [start,initial_reverse,Nat.add_zero] using pair
  have sourceBalance (i : Fin n) :
      net.capacity (source n) i.val + outgoing (matching net n) i = weight i := by
    have balance := internalLeft i
    rw [row_partition net size,row_partition start (initial_size before weight)] at balance
    simp only [total_zero (noLeft i),total_zero (originalsLeft i),Nat.zero_add,noLeftSink,
      originalsSink,Nat.add_zero] at balance
    have transfer := congrArg total (funext (comparison i))
    rw [WeightedPosetCut.totalAdd] at transfer
    change total (fun j => net.capacity i.val (right j)) + outgoing (matching net n) i =
      total (fun j => start.capacity i.val (right j)) at transfer
    have pair := conserved.pairs (source n) i.val
    change _ = start.capacity (source n) i.val + start.capacity i.val (source n) at pair
    have initialSource : start.capacity (source n) i.val = weight i := initial_source before weight i
    have vacant : start.capacity i.val (source n) = 0 := leftToSource before weight i
    rw [vacant,Nat.add_zero] at balance
    rw [vacant,initialSource,Nat.add_zero] at pair
    omega
  have sinkBalance (j : Fin n) :
      net.capacity (right j) (sink n) + incoming (matching net n) j = weight j := by
    have balance := internalRight j
    rw [row_partition net size,row_partition start (initial_size before weight)] at balance
    have startLeft : total (fun i : Fin n => start.capacity (right j) i.val) = 0 :=
      total_zero (fun i => initial_reverse before weight i j)
    have halt : start.capacity (right j) (sink n) = weight j := initial_sink before weight j
    simp only [total_zero (noRight j),total_zero (originalsRight j),noRightSource,originalsSource,
      startLeft,halt,Nat.zero_add,Nat.add_zero] at balance
    exact (Nat.add_comm _ _).trans balance
  refine ⟨⟨fun i => ⟨?_,?_⟩,?_⟩,sourceBalance,sinkBalance,?_⟩
  · have equal := sinkBalance i
    omega
  · have equal := sourceBalance i
    omega
  · intro i j live
    have pair := conserved.pairs i.val (right j)
    change net.capacity i.val (right j) + matching net n i j =
      start.capacity i.val (right j) + matching start n i j at pair
    rw [comparisonPair before weight] at pair
    cases related : before i j with
    | true => rfl
    | false => simp [related] at pair; omega
  · intro i j related
    have pair := conserved.pairs i.val (right j)
    change net.capacity i.val (right j) + matching net n i j =
      start.capacity i.val (right j) + matching start n i j at pair
    rw [comparisonPair before weight,if_pos related] at pair
    have term := term_le_total (matching net n i) j
    change matching net n i j ≤ outgoing (matching net n) i at term
    have sum := term_le_total weight i
    have outlet := sourceBalance i
    omega

theorem initial_consistent (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) :
    Consistent (initial before weight) before weight :=
  consistent_of_conserved ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

/-- A terminal search labels the source side and closes it under every positive residual arc. -/
structure ClosedCut (size : Nat) (net : Network) (reached : Nat → Bool) : Prop where
  sourceIn : reached (source size) = true
  sinkOut : reached (sink size) = false
  closed : ∀ {i j}, reached i = true → 0 < net.capacity i j → reached j = true

theorem initial_saturate_closed (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    {result : FiniteCapacityFlow.Result}
    (success : (initial before weight).saturate (source n) (sink n) = some result) :
    ClosedCut n result.residual result.cut.reached := by
  have bounded : source n < (initial before weight).size := by
    rw [initial_size,sink]
    omega
  obtain ⟨sourceIn,sinkOut,closed⟩ := Network.saturate_closed (initial_square before weight) bounded success
  exact ⟨sourceIn,sinkOut,closed⟩

theorem initial_saturate_consistent (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    {result : FiniteCapacityFlow.Result}
    (success : (initial before weight).saturate (source n) (sink n) = some result) :
    Consistent result.residual before weight := by
  apply consistent_of_conserved
  apply Network.saturate_conserved (initial_square before weight) _ _ _ success
  · rw [initial_size,sink]
    omega
  · rw [initial_size]
    omega
  · unfold sink
    omega

theorem initial_source_total (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) :
    (initial before weight).rowTotal (source n) = total weight := by
  let net := initial before weight
  have inLeft (i : Fin n) : net.capacity (source n) i.val = weight i := initial_source before weight i
  have inRight (i : Fin n) : net.capacity (source n) (right i) = 0 :=
    (Nat.eq_zero_of_add_eq_zero (rightSource before weight i)).2
  have noSource : net.capacity (source n) (source n) = 0 := by
    rw [show net = initial before weight from rfl,initialShape _ _ (by unfold sink; omega) (by unfold sink; omega)]
    have outside : ¬ source n < n := by unfold source; omega
    simp [initialCapacity,outside]
  have noSink : net.capacity (source n) (sink n) = 0 := by
    rw [show net = initial before weight from rfl,initialShape _ _ (by unfold sink; omega) (by omega)]
    have outside : ¬ source n < n := by unfold source; omega
    have beyond : ¬ sink n < n := by unfold sink source; omega
    simp [initialCapacity,outside,beyond]
  change net.rowTotal (source n) = _
  rw [row_partition net (initial_size before weight),show (fun i : Fin n => net.capacity (source n) i.val) = weight from funext inLeft,
    total_zero inRight,noSource,noSink]
  simp

theorem initial_saturates_of_small_weight (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (enough : total weight ≤ (sink n+1)^3) :
    ∃ result, (initial before weight).saturate (source n) (sink n) = some result := by
  apply Network.saturate_of_source_le (initial_square before weight)
  · rw [initial_size,sink]
    omega
  · rw [initial_size]
    omega
  · unfold sink
    omega
  · rw [initial_source_total,initial_size]
    exact enough

theorem initial_saturates (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) :
    ∃ result, (initial before weight).saturate (source n) (sink n) = some result := by
  apply Network.saturate_total (initial_square before weight)
  · rw [initial_size,sink]
    omega
  · rw [initial_size]
    omega
  · unfold sink
    omega

private def sent (flow : Matrix n) (outs ins : Vector Nat n) (i j : Nat) : Nat :=
  if a : i = source n ∧ j < n then outs.get ⟨j,a.2⟩
  else if b : n ≤ i ∧ i < source n ∧ j = sink n then ins.get ⟨i-n,by unfold source at b; omega⟩
  else if c : i < n ∧ n ≤ j ∧ j < source n then flow ⟨i,c.1⟩ ⟨j-n,by unfold source at c; omega⟩
  else 0

private theorem sent_fits (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n)
    (valid : MatchingValid before weight flow) (i j : Nat) :
    sent flow (Vector.ofFn (outgoing flow)) (Vector.ofFn (incoming flow)) i j ≤ (initial before weight).capacity i j := by
  unfold sent
  split
  · rename_i start
    let p : Fin n := ⟨j,start.2⟩
    change (Vector.ofFn (outgoing flow)).get p ≤ (initial before weight).capacity i p.val
    calc
      _ = outgoing flow p := by simp [Vector.get]
      _ ≤ weight p := (valid.1 p).2
      _ = (initial before weight).capacity i p.val := by rw [start.1,initial_source before weight p]
  · split
    · rename_i stop
      let p : Fin n := ⟨i-n,by unfold source at stop; omega⟩
      have equal : right p = i := by unfold right; dsimp [p]; omega
      change (Vector.ofFn (incoming flow)).get p ≤ (initial before weight).capacity i j
      calc
        _ = incoming flow p := by simp [Vector.get]
        _ ≤ weight p := (valid.1 p).1
        _ = (initial before weight).capacity i j := by rw [← equal,stop.2.2,initial_sink before weight p]
    · split
      · rename_i compare
        let a : Fin n := ⟨i,compare.1⟩
        let b : Fin n := ⟨j-n,by unfold source at compare; omega⟩
        have rightB : right b = j := by unfold right; dsimp [b]; omega
        change flow a b ≤ (initial before weight).capacity a.val j
        rw [← rightB]
        have pair := comparisonPair before weight a b
        rw [initial_reverse,Nat.add_zero] at pair
        rw [pair]
        by_cases positive : 0 < flow a b
        · rw [if_pos (valid.2 a b positive)]
          exact Nat.le_trans (term_le_total (flow a) b)
            (Nat.le_trans (valid.1 a).2 (Nat.le_trans (term_le_total weight a) (Nat.le_add_left ..)))
        · exact (Nat.eq_zero_of_le_zero (Nat.le_of_not_lt positive)).symm ▸ Nat.zero_le _
      · exact Nat.zero_le _

private theorem sent_balanced (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n)
    (valid : MatchingValid before weight flow) (i : Nat) (notSource : i ≠ source n) (notSink : i ≠ sink n) :
    let f := sent flow (Vector.ofFn (outgoing flow)) (Vector.ofFn (incoming flow))
    ((List.range (sink n+1)).map (f i)).sum = ((List.range (sink n+1)).map (fun j => f j i)).sum := by
  let f := sent flow (Vector.ofFn (outgoing flow)) (Vector.ofFn (incoming flow))
  change ((List.range (sink n+1)).map (f i)).sum = ((List.range (sink n+1)).map (fun j => f j i)).sum
  have left (a b : Fin n) : f a.val b.val = 0 := by
    have ha := a.isLt; have hb := b.isLt
    simp [f,sent,source,sink,show a.val ≠ 2*n by omega,show ¬ n ≤ a.val by omega,show ¬ n ≤ b.val by omega]
  have rightSide (a b : Fin n) : f (right a) (right b) = 0 := by
    have ha := a.isLt; have hb := b.isLt
    simp [f,sent,source,sink,right,show n+a.val ≠ 2*n by omega,show n+b.val ≠ 2*n+1 by omega,
      show ¬ n+a.val < n by omega]
  have backwards (a b : Fin n) : f (right b) a.val = 0 := by
    have ha := a.isLt; have hb := b.isLt
    simp [f,sent,source,sink,right,show n+b.val ≠ 2*n by omega,show a.val ≠ 2*n+1 by omega,
      show ¬ n+b.val < n by omega]
  have forward (a b : Fin n) : f a.val (right b) = flow a b := by
    have ha := a.isLt; have hb := b.isLt
    simp [f,sent,source,right,ha,show a.val ≠ 2*n by omega,show ¬ n ≤ a.val by omega,
      show n+b.val < 2*n by omega,show n+b.val-n = b.val by omega]
  have enters (a : Fin n) : f (source n) a.val = outgoing flow a := by
    simp [f,sent,a.isLt,Vector.get]
  have exits (b : Fin n) : f (right b) (sink n) = incoming flow b := by
    have hb := b.isLt
    simp [f,sent,source,sink,right,show n+b.val ≠ 2*n by omega,show n+b.val < 2*n by omega,
      show n+b.val-n = b.val by omega,Vector.get]
  have fromSink (j : Nat) : f (sink n) j = 0 := by
    simp [f,sent,sink,source,show ¬ 2*n+1 < 2*n by omega,show ¬ 2*n+1 < n by omega]
  have intoSource (j : Nat) : f j (source n) = 0 := by
    simp [f,sent,sink,source,show ¬ 2*n < n by omega]
  by_cases low : i < n
  · let a : Fin n := ⟨i,low⟩
    have toSink : f a.val (sink n) = 0 := by
      have ha := a.isLt
      simp [f,sent,sink,source,ha,show a.val ≠ 2*n by omega,show ¬ n ≤ a.val by omega,
        show ¬ 2*n+1 < 2*n by omega]
    change ((List.range (sink n+1)).map (f a.val)).sum =
      ((List.range (sink n+1)).map (fun j => f j a.val)).sum
    rw [vertices_sum,vertices_sum]
    simp only [total_zero (left a),total_zero (left · a),total_zero (backwards a),
      fromSink,intoSource,toSink,enters,Nat.add_zero,Nat.zero_add]
    exact congrArg total (funext (forward a))
  · by_cases mid : i < source n
    · let b : Fin n := ⟨i-n,by unfold source at mid; omega⟩
      have equals : i = right b := by unfold right; dsimp [b]; omega
      have fromSource : f (source n) (right b) = 0 := by
        have hb := b.isLt
        simp [f,sent,sink,source,right,show ¬ n+b.val < n by omega,show ¬ 2*n < n by omega]
      rw [equals,vertices_sum,vertices_sum]
      simp only [total_zero (backwards · b),total_zero (rightSide b),total_zero (rightSide · b),
        fromSink,intoSource,exits,fromSource,Nat.add_zero,Nat.zero_add]
      exact congrArg total (funext (fun j => (forward j b).symm))
    · have outside : ¬ i < (initial before weight).size := by rw [initial_size]; unfold sink at *; omega
      have zero (j : Nat) : f i j = 0 ∧ f j i = 0 := by
        refine ⟨?_,?_⟩ <;> apply Nat.eq_zero_of_le_zero (Nat.le_of_not_lt ?_) <;> intro h
        · exact outside (((initial before weight).capacity_bounds (initial_square before weight)
            (Nat.lt_of_lt_of_le h (sent_fits before weight flow valid i j))).1)
        · exact outside (((initial before weight).capacity_bounds (initial_square before weight)
            (Nat.lt_of_lt_of_le h (sent_fits before weight flow valid j i))).2)
      have same : f i = (fun j => f j i) := funext fun j => (zero j).1.trans (zero j).2.symm
      rw [same]

/-- Form the residual network for the new weights while retaining a feasible matching. -/
def seed (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n) : Network :=
  let used := sent flow (Vector.ofFn (outgoing flow)) (Vector.ofFn (incoming flow))
  let capacity := initialCapacity before weight (1+total weight)
  Network.ofFn (sink n+1) (fun i j => capacity i j-used i j+used j i)

theorem seed_square (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n) :
    (seed before weight flow).Square :=
  @Network.square_ofFn _ _

theorem seed_conserved (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n)
    (valid : MatchingValid before weight flow) :
    FiniteCapacityFlow.Conserved (initial before weight) (seed before weight flow) (source n) (sink n) := by
  have same : (initial before weight).seed (sent flow (Vector.ofFn (outgoing flow)) (Vector.ofFn (incoming flow))) =
      seed before weight flow := Network.seed_ofFn ..
  rw [← same]
  apply Network.seed_conserved _ (initial_square before weight) _ (sent_fits before weight flow valid)
  intro i hs ht
  rw [initial_size]
  exact sent_balanced before weight flow valid i hs ht

theorem seed_matching (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n) :
    matching (seed before weight flow) n = flow := by
  funext a b
  have ha := a.isLt
  have hb := b.isLt
  let used := sent flow (Vector.ofFn (outgoing flow)) (Vector.ofFn (incoming flow))
  change (Network.ofFn (sink n+1) (fun i j =>
    initialCapacity before weight (1+total weight) i j-used i j+used j i)).capacity (right b) a.val = flow a b
  rw [Network.capacity_ofFn _ _ (by unfold right sink source; omega) (by unfold sink source; omega)]
  have reverse := initial_reverse before weight a b
  change (initial before weight).capacity (right b) a.val = 0 at reverse
  rw [initialShape before weight (by unfold right sink source; omega) (by unfold sink source; omega)] at reverse
  rw [reverse,Nat.zero_sub,Nat.zero_add]
  simp [used,sent,source,right,ha,show a.val ≠ 2*n by omega,show ¬ n ≤ a.val by omega,
    show n+b.val < 2*n by omega,show n+b.val-n = b.val by omega]

/-- The unused source capacity and the matching volume partition the original weight. -/
theorem source_balance {before : Fin n → Fin n → Bool} {weight : Fin n → Nat} {net : Network}
    (conserved : FiniteCapacityFlow.Conserved (initial before weight) net (source n) (sink n)) :
    net.rowTotal (source n) + total (outgoing (matching net n)) = total weight := by
  let start := initial before weight
  let s := source n
  let t := sink n
  have size : net.size = t+1 := conserved.size.trans (initial_size before weight)
  have other (j : Nat) (inside : j < net.size) (notLeft : ¬ j < n) : net.capacity s j = 0 := by
    have js : j < sink n+1 := by simpa only [size,t] using inside
    have inSource : s < sink n+1 := by unfold s sink; omega
    have forward : start.capacity s j = 0 := by
      rw [initialShape before weight inSource js]
      have notSmall : ¬ source n < n := by unfold source; omega
      simp [initialCapacity,s,notLeft,notSmall]
    have reverse : start.capacity j s = 0 := by
      rw [initialShape before weight js inSource]
      have bad : ¬ source n < n := by unfold source; omega
      have notSink : source n ≠ sink n := by unfold sink; omega
      simp [initialCapacity,s,bad,notSink]
    have sum := conserved.pairs s j
    change net.capacity s j + net.capacity j s = start.capacity s j+start.capacity j s at sum
    rw [forward,reverse] at sum
    omega
  have rightZero (i : Fin n) : net.capacity s (right i) = 0 := by
    apply other
    · have := i.isLt
      rw [size]
      unfold t sink source right
      omega
    · unfold right
      omega
  have selfZero : net.capacity s s = 0 := by
    apply other
    · rw [size]
      unfold s t sink
      omega
    · unfold s source
      omega
  have sinkZero : net.capacity s t = 0 := by
    apply other
    · rw [size]
      omega
    · unfold t sink source
      omega
  have balance := (consistent_of_conserved conserved).sourceCapacity
  change net.capacity s (source n) = 0 at selfZero
  change net.capacity s (sink n) = 0 at sinkZero
  rw [row_partition net size s]
  simp only [rightZero,total_zero (fun i => rightZero i),selfZero,sinkZero,Nat.add_zero,← WeightedPosetCut.totalAdd]
  exact congrArg total (funext balance)

/-- Keep every comparison entry whose two incident vertices still have room for their old totals. -/
def trim (flow : Matrix n) (weight : Fin n → Nat) : Matrix n :=
  let rows := Vector.ofFn (fun i => decide (outgoing flow i ≤ weight i))
  let cols := Vector.ofFn (fun j => decide (incoming flow j ≤ weight j))
  fun i j => if rows.get i && cols.get j then flow i j else 0

theorem trim_entry (flow : Matrix n) (weight : Fin n → Nat) (i j : Fin n) :
    trim flow weight i j =
      if outgoing flow i ≤ weight i ∧ incoming flow j ≤ weight j then flow i j else 0 := by
  simp [trim,Vector.get,Bool.and_eq_true]

private theorem total_mono (a b : Fin n → Nat) (le : ∀ i, a i ≤ b i) : total a ≤ total b := by
  unfold total
  induction List.finRange n with
  | nil => exact Nat.le_refl 0
  | cons i rest ih => exact Nat.add_le_add (le i) ih

theorem trim_valid (before : Fin n → Fin n → Bool) {oldWeight : Fin n → Nat}
    (weight : Fin n → Nat) {flow : Matrix n} (old : MatchingValid before oldWeight flow) :
    MatchingValid before weight (trim flow weight) := by
  have shrinks (i j : Fin n) : trim flow weight i j ≤ flow i j := by
    rw [trim_entry]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  refine ⟨fun i => ⟨?_,?_⟩,fun i j live => old.2 i j (Nat.lt_of_lt_of_le live (shrinks i j))⟩
  · by_cases fits : incoming flow i ≤ weight i
    · exact Nat.le_trans (total_mono _ _ (fun j => shrinks j i)) fits
    · have zero (j : Fin n) : trim flow weight j i = 0 := by simp [trim_entry,fits]
      unfold incoming
      rw [total_zero zero]
      exact Nat.zero_le _
  · by_cases fits : outgoing flow i ≤ weight i
    · exact Nat.le_trans (total_mono _ _ (shrinks i)) fits
    · have zero (j : Fin n) : trim flow weight i j = 0 := by simp [trim_entry,fits]
      unfold outgoing
      rw [total_zero zero]
      exact Nat.zero_le _

theorem trim_exact (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (flow : Matrix n) (feasible : MatchingValid before weight flow) :
    trim flow weight = flow := by
  funext i j
  simp [trim_entry,(feasible.1 i).2,(feasible.1 j).1]

def picked (reached : Nat → Bool) (i : Fin n) : Bool :=
  selected (fun j : Fin n => reached j.val) (fun j : Fin n => reached (right j)) i

theorem Consistent.toCut {net : Network} {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    (coherent : Consistent net before weight) (trans : Order before)
    {reached : Nat → Bool} (closed : ClosedCut n net reached) :
    WeightedPosetCut.Valid before weight (matching net n) (fun i => reached i.val) (fun j => reached (right j)) := by
  refine ⟨trans.trans,fun {i j} => coherent.valid.2 i j,?_,?_,?_,?_⟩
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
    (coherent : Consistent net before weight) (order : Order before)
    {reached : Nat → Bool} (closed : ClosedCut n net reached) :
    let decomposition := WeightedChainDecomposition.decompose order
      (WeightedChainDecomposition.Flow.ofMatching weight (matching net n)) coherent.valid.flow_valid
    (∀ i j, picked reached i = true → picked reached j = true → before i j = false) ∧
      (∀ i, (decomposition.chains.map (fun chain => chain.coverage i)).sum = weight i) ∧
      (decomposition.chains.map WeightedChainDecomposition.WeightedPath.copies).sum =
        total (fun i => WeightedPosetCut.mask (picked reached i) (weight i)) := by
  let cut := coherent.toCut order closed
  exact ⟨fun _ _ => cut.antichain,coherent.valid.cover_exact order,coherent.valid.cover_matches_cut order cut⟩

end CVLab.WeightedMatchingResidual

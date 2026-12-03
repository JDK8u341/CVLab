import CVLab.WeightedMatchingResidual

namespace CVLab.WeightedMatchingRepair

open WeightedPosetCut (Matrix total incoming outgoing totalAdd total_outgoing_eq_incoming)
open WeightedChainDecomposition (MatchingValid)

variable {n : Nat}

private def capLine : Nat → List Nat → List Nat
  | _, [] => []
  | cap, x::rest => min cap x :: capLine (cap-x) rest

private theorem capLine_length (cap : Nat) (xs : List Nat) : (capLine cap xs).length = xs.length := by
  induction xs generalizing cap with
  | nil => rfl
  | cons x rest ih => simp [capLine,ih]

private theorem capLine_get_le (cap : Nat) (xs : List Nat) (k : Nat) (bound : k < xs.length) :
    (capLine cap xs)[k]'(by rwa [capLine_length]) ≤ xs[k] := by
  induction xs generalizing cap k with
  | nil => contradiction
  | cons x rest ih =>
    cases k with
    | zero => exact Nat.min_le_right ..
    | succ k => exact ih (cap-x) k (Nat.lt_of_succ_lt_succ bound)

private theorem capLine_sum (cap : Nat) (xs : List Nat) : (capLine cap xs).sum = min cap xs.sum := by
  induction xs generalizing cap with
  | nil => simp [capLine]
  | cons x rest ih =>
    simp only [capLine,List.sum_cons,ih]
    by_cases fits : x ≤ cap
    · rw [Nat.min_eq_right fits]
      omega
    · have small := Nat.le_of_lt (Nat.lt_of_not_ge fits)
      rw [Nat.min_eq_left small,Nat.sub_eq_zero_of_le small,Nat.zero_min,Nat.add_zero]
      exact (Nat.min_eq_left (Nat.le_trans small (Nat.le_add_right ..))).symm

private theorem capLine_eq (cap : Nat) (xs : List Nat) (fits : xs.sum ≤ cap) :
    capLine cap xs = xs := by
  induction xs generalizing cap with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.sum_cons] at fits
    rw [capLine,Nat.min_eq_right (by omega : x ≤ cap),ih (cap-x) (by omega)]

private theorem total_mono (a b : Fin n → Nat) (le : ∀ i, a i ≤ b i) : total a ≤ total b := by
  unfold total
  induction List.finRange n with
  | nil => exact Nat.le_refl 0
  | cons i rest ih => exact Nat.add_le_add (le i) ih

private theorem ofFn_sum (f : Fin n → Nat) : (List.ofFn f).sum = total f := by
  unfold total
  congr 1
  apply List.ext_getElem
  · simp
  · intro i left right
    simp [List.getElem_ofFn]

private def capRow (flow : Matrix n) (weight : Fin n → Nat) (i : Fin n) : Vector Nat n :=
  let values := capLine (weight i) (List.ofFn (flow i))
  ⟨values.toArray,by simp [values,capLine_length]⟩

private def capRows (flow : Matrix n) (weight : Fin n → Nat) : Matrix n :=
  let rows := Vector.ofFn (capRow flow weight)
  fun i j => (rows.get i).get j

private theorem capRows_entry (flow : Matrix n) (weight : Fin n → Nat) (i j : Fin n) :
    capRows flow weight i j ≤ flow i j := by
  have old : j.val < (List.ofFn (flow i)).length := by simp
  simpa [capRows,capRow,Vector.get,List.getElem_ofFn] using
    capLine_get_le (weight i) (List.ofFn (flow i)) j.val old

private theorem capRows_list (flow : Matrix n) (weight : Fin n → Nat) (i : Fin n) :
    List.ofFn (capRows flow weight i) = capLine (weight i) (List.ofFn (flow i)) := by
  apply List.ext_getElem
  · simp [capLine_length]
  · intro j _ _
    simp [capRows,capRow,Vector.get,List.getElem_ofFn]

private theorem capRows_sum (flow : Matrix n) (weight : Fin n → Nat) (i : Fin n) :
    outgoing (capRows flow weight) i = min (weight i) (outgoing flow i) := by
  unfold outgoing
  rw [← ofFn_sum,capRows_list,capLine_sum,ofFn_sum]

private theorem capRows_eq (flow : Matrix n) (weight : Fin n → Nat) (i : Fin n)
    (fits : outgoing flow i ≤ weight i) (j : Fin n) :
    capRows flow weight i j = flow i j := by
  have shape := capRows_list flow weight i
  have fit : (List.ofFn (flow i)).sum ≤ weight i := by rwa [ofFn_sum]
  rw [capLine_eq _ _ fit] at shape
  have equal := congrArg (fun xs : List Nat => xs[j.val]?) shape
  simpa [getElem?_def,j.isLt,List.getElem_ofFn] using equal

/-- Limit each row and then each column. The original ordinal order makes the choice deterministic. -/
def repair (flow : Matrix n) (weight : Fin n → Nat) : Matrix n :=
  let rows := capRows flow weight
  let cols := capRows (fun j i => rows i j) weight
  fun i j => cols j i

theorem repair_entry (flow : Matrix n) (weight : Fin n → Nat) (i j : Fin n) :
    repair flow weight i j ≤ flow i j :=
  Nat.le_trans (capRows_entry _ weight j i) (capRows_entry flow weight i j)

theorem repair_entry_eq (flow : Matrix n) (weight : Fin n → Nat) (i j : Fin n)
    (sourceFits : outgoing flow i ≤ weight i) (targetFits : incoming flow j ≤ weight j) :
    repair flow weight i j = flow i j := by
  let mid := capRows flow weight
  have reduced : outgoing (fun j i => mid i j) j ≤ weight j :=
    Nat.le_trans (total_mono _ _ (fun k => capRows_entry flow weight k j)) targetFits
  change capRows (fun j i => mid i j) weight j i = flow i j
  rw [capRows_eq _ _ j reduced]
  exact capRows_eq flow weight i sourceFits j

theorem trim_le_repair (flow : Matrix n) (weight : Fin n → Nat) (i j : Fin n) :
    WeightedMatchingResidual.trim flow weight i j ≤ repair flow weight i j := by
  rw [WeightedMatchingResidual.trim_entry]
  split
  · rename_i fit
    exact Nat.le_of_eq (repair_entry_eq flow weight i j fit.1 fit.2).symm
  · exact Nat.zero_le _

theorem repair_valid (before : Fin n → Fin n → Bool) {oldWeight : Fin n → Nat}
    (weight : Fin n → Nat) {flow : Matrix n} (old : MatchingValid before oldWeight flow) :
    MatchingValid before weight (repair flow weight) := by
  refine ⟨fun i => ⟨?_,?_⟩,fun i j positive => old.2 i j (Nat.lt_of_lt_of_le positive (repair_entry _ _ _ _))⟩
  · change outgoing (capRows (fun j i => capRows flow weight i j) weight) i ≤ weight i
    rw [capRows_sum]
    exact Nat.min_le_left ..
  · have smaller : outgoing (repair flow weight) i ≤ outgoing (capRows flow weight) i :=
      total_mono _ _ (fun j => capRows_entry (fun j i => capRows flow weight i j) weight j i)
    rw [capRows_sum] at smaller
    exact Nat.le_trans smaller (Nat.min_le_left ..)

def volume (flow : Matrix n) : Nat := total (outgoing flow)

private theorem capRows_volume (flow : Matrix n) (weight : Fin n → Nat) :
    volume (capRows flow weight) + total (fun i => outgoing flow i-weight i) = volume flow := by
  unfold volume
  rw [← totalAdd]
  apply congrArg total
  funext i
  rw [capRows_sum]
  omega

private theorem repair_balance (flow : Matrix n) (weight : Fin n → Nat) :
    volume (repair flow weight) + total (fun i => outgoing flow i-weight i) +
      total (fun j => incoming (capRows flow weight) j-weight j) = volume flow := by
  let mid := capRows flow weight
  have first := capRows_volume flow weight
  have last := capRows_volume (fun j i => mid i j) weight
  change total (incoming (repair flow weight)) + total (fun j => incoming mid j-weight j) = total (incoming mid) at last
  rw [← total_outgoing_eq_incoming,← total_outgoing_eq_incoming] at last
  change volume mid + _ = _ at first
  change volume (repair flow weight) + _ = volume mid at last
  dsimp only [mid] at first last
  omega

theorem repair_loss (flow : Matrix n) (weight : Fin n → Nat) :
    volume flow ≤ volume (repair flow weight) +
      total (fun i => outgoing flow i-weight i) + total (fun j => incoming flow j-weight j) := by
  let mid := capRows flow weight
  have balance := repair_balance flow weight
  have smaller : total (fun j => incoming mid j-weight j) ≤ total (fun j => incoming flow j-weight j) := by
    apply total_mono
    intro j
    exact Nat.sub_le_sub_right (total_mono _ _ (fun i => capRows_entry flow weight i j)) _
  change volume (repair flow weight) + _ + total (fun j => incoming mid j-weight j) = volume flow at balance
  dsimp only [mid] at smaller balance
  omega

/-- One unit of vertex capacity can affect both its left and its right copy. -/
theorem repair_loss_of_change (before : Fin n → Fin n → Bool) (oldWeight weight : Fin n → Nat)
    (flow : Matrix n) (valid : MatchingValid before oldWeight flow) :
    volume flow ≤ volume (repair flow weight) + 2*total (fun i => oldWeight i-weight i) := by
  have rows := total_mono _ _ (fun i => Nat.sub_le_sub_right (valid.1 i).2 (weight i))
  have cols := total_mono _ _ (fun i => Nat.sub_le_sub_right (valid.1 i).1 (weight i))
  have loss := repair_loss flow weight
  omega

theorem repair_exact (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (flow : Matrix n) (fits : MatchingValid before weight flow) : repair flow weight = flow := by
  funext i j
  exact repair_entry_eq flow weight i j (fits.1 i).2 (fits.1 j).1

private theorem total_single (k : Fin n) (value : Nat) :
    total (fun i => if i = k then value else 0) = value := by
  have sumOnly (xs : List (Fin n)) (unique : xs.Nodup) :
      (xs.map (fun i => if i = k then value else 0)).sum = if k ∈ xs then value else 0 := by
    induction xs with
    | nil => simp
    | cons i rest ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
      by_cases same : i = k
      · subst i
        simp [ih tail,fresh]
      · simp [ih tail,same,Ne.symm same]
  have unique : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j _ _ order same
    have values := congrArg Fin.val same
    simp at values
    omega
  unfold total
  rw [sumOnly _ unique,if_pos (by simp [List.finRange,List.mem_ofFn] : k ∈ List.finRange n)]

private theorem total_at (f : Fin n → Nat) (k : Fin n) (elsewhere : ∀ i, i ≠ k → f i = 0) :
    total f = f k := by
  have same : f = fun i => if i = k then f k else 0 := by
    funext i
    by_cases eq : i = k
    · simp [eq]
    · simp [eq,elsewhere i eq]
  exact (congrArg total same).trans (total_single k (f k))

private theorem two_margins (removed : Matrix n) (k : Fin n) (noLoop : removed k k = 0) :
    outgoing removed k+incoming removed k ≤ volume removed := by
  let part := fun i => (if i = k then outgoing removed k else 0)+removed i k
  have fits (i : Fin n) : part i ≤ outgoing removed i := by
    by_cases same : i = k
    · subst i
      simp [part,noLoop]
    · simpa [part,same,outgoing] using WeightedPosetCut.term_le_total (removed i) k
  have sum := total_mono part (outgoing removed) fits
  unfold part at sum
  rw [totalAdd,total_single] at sum
  exact sum

/-- If only one vertex can be over capacity, the two affected margins are disjoint off the diagonal.
    The repair then retains as much of the old matching as any feasible entrywise submatching. -/
theorem repair_single_optimal (flow kept : Matrix n) (weight : Fin n → Nat) (k : Fin n)
    (noLoop : flow k k = 0)
    (elsewhere : ∀ i, i ≠ k → outgoing flow i ≤ weight i ∧ incoming flow i ≤ weight i)
    (sub : ∀ i j, kept i j ≤ flow i j)
    (sourceFits : outgoing kept k ≤ weight k) (targetFits : incoming kept k ≤ weight k) :
    volume kept ≤ volume (repair flow weight) := by
  let mid := capRows flow weight
  have columnSame : incoming mid k = incoming flow k := by
    apply congrArg total
    funext i
    by_cases same : i = k
    · subst i
      have shrinks := capRows_entry flow weight k k
      change capRows flow weight k k = flow k k
      omega
    · exact capRows_eq flow weight i (elsewhere i same).1 k
  have rowLoss : total (fun i => outgoing flow i-weight i) = outgoing flow k-weight k :=
    total_at _ k (fun i other => Nat.sub_eq_zero_of_le (elsewhere i other).1)
  have colLoss : total (fun i => incoming mid i-weight i) = incoming flow k-weight k := by
    rw [total_at _ k ?_,columnSame]
    intro i other
    apply Nat.sub_eq_zero_of_le
    exact Nat.le_trans (total_mono _ _ (fun j => capRows_entry flow weight j i)) (elsewhere i other).2
  have exactLoss := repair_balance flow weight
  change volume (repair flow weight) + _ + total (fun j => incoming mid j-weight j) = volume flow at exactLoss
  rw [rowLoss,colLoss] at exactLoss
  let removed : Matrix n := fun i j => flow i j-kept i j
  have outEq (i : Fin n) : outgoing kept i+outgoing removed i = outgoing flow i := by
    unfold outgoing
    rw [← totalAdd]
    exact congrArg total (funext fun j => Nat.add_sub_of_le (sub i j))
  have inEq (j : Fin n) : incoming kept j+incoming removed j = incoming flow j := by
    unfold incoming
    rw [← totalAdd]
    exact congrArg total (funext fun i => Nat.add_sub_of_le (sub i j))
  have splitVol : volume kept+volume removed = volume flow := by
    unfold volume
    rw [← totalAdd]
    exact congrArg total (funext outEq)
  have margins := two_margins removed k (by simp [removed,noLoop])
  have outBound := outEq k
  have inBound := inEq k
  omega

end CVLab.WeightedMatchingRepair

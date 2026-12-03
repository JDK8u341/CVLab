import Init

namespace CVLab.WeightedPosetCut

variable {n : Nat}
abbrev Matrix (n : Nat) := Fin n → Fin n → Nat

def total (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

theorem total_zero {f : Fin n → Nat} (zero : ∀ i, f i = 0) : total f = 0 := by
  unfold total
  generalize List.finRange n = xs
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [zero,ih]

theorem term_le_total (f : Fin n → Nat) (i : Fin n) : f i ≤ total f := by
  have summand (xs : List (Fin n)) (inside : i ∈ xs) : f i ≤ (xs.map f).sum := by
    induction xs with
    | nil => contradiction
    | cons j rest ih =>
      rcases List.mem_cons.mp inside with rfl | later
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih later) (Nat.le_add_left _ _)
  exact summand _ (by simp [List.finRange,List.mem_ofFn])

def outgoing (flow : Matrix n) (i : Fin n) : Nat := total (flow i)

def incoming (flow : Matrix n) (j : Fin n) : Nat := total (fun i => flow i j)

def selected (left right : α → Bool) (i : α) : Bool := left i && !right i

/-- The capacity and reachability facts used to read a terminal bipartite cut.
Here each comparison arc has enough spare capacity for forward closure. -/
structure Valid (order : Fin n → Fin n → Bool) (weight : Fin n → Nat) (flow : Matrix n)
    (left right : Fin n → Bool) : Prop where
  trans : ∀ {i j k}, order i j = true → order j k = true → order i k = true
  supported : ∀ {i j}, 0 < flow i j → order i j = true
  leftSaturated : ∀ i, left i = false → outgoing flow i = weight i
  rightSaturated : ∀ j, right j = true → incoming flow j = weight j
  forward : ∀ {i j}, left i = true → order i j = true → right j = true
  backward : ∀ {i j}, right j = true → 0 < flow i j → left i = true

theorem positiveSummand (f : Fin n → Nat) (positive : 0 < total f) : ∃ i, 0 < f i := by
  by_cases somePositive : ∃ i, 0 < f i
  · exact somePositive
  · have vanish (xs : List (Fin n)) : (xs.map f).sum = 0 := by
      induction xs with
      | nil => rfl
      | cons i rest ih =>
        have zero : f i = 0 :=
          Nat.eq_zero_of_le_zero (Nat.le_of_not_lt (fun hit => somePositive ⟨i,hit⟩))
        simp only [List.map_cons,List.sum_cons,zero,ih,Nat.zero_add]
    exact ((Nat.ne_of_gt positive) (vanish _)).elim

variable {order : Fin n → Fin n → Bool} {weight : Fin n → Nat} {flow : Matrix n}
  {left right : Fin n → Bool}

theorem Valid.right_subset_left (cut : Valid order weight flow left right)
    {j : Fin n} (reach : right j = true) (positive : 0 < weight j) : left j = true := by
  have input : 0 < incoming flow j := cut.rightSaturated j reach ▸ positive
  obtain ⟨i,ij⟩ := positiveSummand (fun i => flow i j) input
  cases seen : left j with
  | true => rfl
  | false =>
    have output : 0 < outgoing flow j := cut.leftSaturated j seen ▸ positive
    obtain ⟨k,jk⟩ := positiveSummand (flow j) output
    have ik := cut.trans (cut.supported ij) (cut.supported jk)
    have rightK := cut.forward (cut.backward reach ij) ik
    exact False.elim (Bool.noConfusion (seen.symm.trans (cut.backward rightK jk)))

theorem Valid.antichain (cut : Valid order weight flow left right) {i j : Fin n}
    (pickI : selected left right i = true) (pickJ : selected left right j = true) :
    order i j = false := by
  simp only [selected,Bool.and_eq_true] at pickI pickJ
  refine Bool.eq_false_iff.mpr fun related => ?_
  have seen := cut.forward pickI.1 related
  rw [seen] at pickJ
  exact Bool.noConfusion pickJ.2

private theorem sumAdd (xs : List α) (a b : α → Nat) :
    (xs.map (fun i => a i + b i)).sum = (xs.map a).sum + (xs.map b).sum := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp [ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem totalAdd (a b : Fin n → Nat) :
    total (fun i => a i + b i) = total a + total b := sumAdd _ _ _

private theorem sumSwap (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun a => (ys.map (f a)).sum)).sum = (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons b rest ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [ih,sumAdd]

theorem total_outgoing_eq_incoming (flow : Matrix n) : total (outgoing flow) = total (incoming flow) :=
  sumSwap _ _ flow

def mask (keep : Bool) (value : Nat) : Nat := if keep then value else 0

private theorem maskSum (keep : Bool) (f : Fin n → Nat) :
    mask keep (total f) = total (fun i => mask keep (f i)) := by
  cases keep with
  | true => rfl
  | false =>
    change 0 = ((List.finRange n).map (fun _ => 0)).sum
    generalize List.finRange n = xs
    induction xs with
    | nil => rfl
    | cons i rest ih => simpa only [List.map_cons,List.sum_cons,Nat.zero_add] using ih

/-- The weight of the cut antichain is the deficit of the original matching.
In particular this identity works on integer weights without unit copies. -/
theorem Valid.weight_balance (cut : Valid order weight flow left right) :
    total (fun i => mask (selected left right i) (weight i)) + total (outgoing flow) = total weight := by
  have transfer : total (fun i => mask (left i) (outgoing flow i)) =
      total (fun j => mask (right j) (incoming flow j)) := by
    simp only [outgoing,incoming,maskSum]
    have commuteMask : (fun i => total (fun j => mask (left i) (flow i j))) =
        (fun i => total (fun j => mask (right j) (flow i j))) := by
      funext i
      apply congrArg total
      funext j
      by_cases live : 0 < flow i j
      · have same : left i = right j := by
          cases seen : left i with
          | true => exact (cut.forward seen (cut.supported live)).symm
          | false => exact (Bool.eq_false_iff.mpr (fun hit =>
              Bool.noConfusion (seen.symm.trans (cut.backward hit live)))).symm
        rw [same]
      · have zero : flow i j = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt live)
        rw [zero]
        cases left i <;> cases right j <;> rfl
    rw [commuteMask]
    exact sumSwap _ _ (fun i j => mask (right j) (flow i j))
  have maskedWeight : total (fun j => mask (right j) (incoming flow j)) =
      total (fun j => mask (right j) (weight j)) := by
    apply congrArg total
    funext j
    cases hit : right j with
    | false => simp [mask,hit]
    | true => simp [mask,hit,cut.rightSaturated j hit]
  have splitFlow : total (outgoing flow) =
      total (fun i => mask (!left i) (weight i)) + total (fun i => mask (left i) (outgoing flow i)) := by
    rw [← totalAdd]
    apply congrArg total
    funext i
    cases hit : left i with
    | false => simp [mask,hit,cut.leftSaturated i hit]
    | true => simp [mask,hit]
  rw [splitFlow,transfer,maskedWeight,← Nat.add_assoc,← totalAdd,← totalAdd]
  apply congrArg total
  funext i
  cases hit : right i with
  | true =>
    by_cases positive : 0 < weight i
    · simp [mask,selected,hit,cut.right_subset_left hit positive]
    · have zero : weight i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt positive)
      simp [mask,selected,hit,zero]
  | false => cases seen : left i <;> simp [mask,selected,hit,seen]

end CVLab.WeightedPosetCut

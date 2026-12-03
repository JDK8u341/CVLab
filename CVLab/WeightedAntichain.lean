import CVLab.WeightedMatchingResidual
import CVLab.InteractionExamples

namespace CVLab.WeightedAntichain

open WeightedChainDecomposition (Order WeightedPath)
open WeightedMatchingResidual (initial source sink picked initial_saturates initial_saturate_consistent
  initial_saturate_closed)
open WeightedPosetCut (total mask)

variable {n : Nat}

def IsAntichain (before : Fin n → Fin n → Bool) (keep : Fin n → Bool) : Prop :=
  ∀ i j, keep i = true → keep j = true → before i j = false

def value (weight : Fin n → Nat) (keep : Fin n → Bool) : Nat :=
  total (fun i => mask (keep i) (weight i))

theorem value_filter (weight : Fin n → Nat) (keep : Fin n → Bool) :
    value weight keep = (((List.finRange n).filter keep).map weight).sum := by
  unfold value total
  induction List.finRange n with
  | nil => rfl
  | cons a tail ih =>
    cases hit : keep a
    · simpa only [List.map_cons,List.sum_cons,List.filter_cons,hit,mask,if_false,Bool.false_eq_true,
        Nat.zero_add] using ih
    · simpa only [List.map_cons,List.sum_cons,List.filter_cons,hit,mask,if_true] using
        congrArg (fun x => weight a+x) ih

private theorem sum_zero (xs : List α) : (xs.map (fun _ => 0)).sum = 0 := by
  induction xs <;> simp_all

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun a => f a+g a)).sum = (xs.map f).sum+(xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a tail ih => simp [ih,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

private theorem sum_swap (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map (fun a => (ys.map (f a)).sum)).sum = (ys.map (fun b => (xs.map (fun a => f a b)).sum)).sum := by
  induction xs with
  | nil => simp [sum_zero]
  | cons a rest ih =>
    simp only [List.map_cons,List.sum_cons,sum_add,ih]

private theorem chain_charge (before : Fin n → Fin n → Bool) (keep : Fin n → Bool)
    (antichain : IsAntichain before keep) (chain : WeightedPath n)
    (ordered : chain.members.Pairwise (fun i j => before i j = true)) :
    value chain.coverage keep ≤ chain.copies := by
  rw [value_filter]
  generalize h : (List.finRange n).filter keep = candidates
  have chosen (i : Fin n) (used : i ∈ candidates) : keep i = true :=
    (List.mem_filter.mp (h.symm ▸ used)).2
  have distinct : candidates.Nodup := h ▸ ((finRange_distinct _).filter _)
  have atMostOne (i j : Fin n) (usedI : i ∈ candidates) (usedJ : j ∈ candidates)
      (inChainI : i ∈ chain.members) (inChainJ : j ∈ chain.members) (apart : i ≠ j) : False := by
    have compare (ls : List (Fin n)) (ordered : ls.Pairwise (fun i j => before i j = true))
        (hi : i ∈ ls) (hj : j ∈ ls) : before i j = true ∨ before j i = true := by
      induction ls with
      | nil => contradiction
      | cons a rest ih =>
        obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
        rcases List.mem_cons.mp hi with equal | inside
        · subst a
          exact .inl (head j ((List.mem_cons.mp hj).resolve_left (Ne.symm apart)))
        · rcases List.mem_cons.mp hj with equal | there
          · subst a
            exact .inr (head i inside)
          · exact ih tail inside there
    rcases compare _ ordered inChainI inChainJ with seen | seen
    · exact Bool.noConfusion ((antichain i j (chosen i usedI) (chosen j usedJ)).symm.trans seen)
    · exact Bool.noConfusion ((antichain j i (chosen j usedJ) (chosen i usedI)).symm.trans seen)
  clear h chosen antichain ordered
  induction candidates with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp distinct
    by_cases hits : a ∈ chain.members
    · have zero : rest.map chain.coverage = rest.map (fun _ => 0) := List.map_congr_left fun j used => by
        have different : a ≠ j := fun eq => fresh (eq.symm ▸ used)
        have absent : j ∉ chain.members := fun found =>
          atMostOne a j List.mem_cons_self (List.mem_cons_of_mem _ used) hits found different
        simp [WeightedPath.coverage,absent]
      simp [WeightedPath.coverage,hits,zero,sum_zero]
    · simpa [WeightedPath.coverage,hits] using
        ih tail (fun i j hi hj => atMostOne i j (List.mem_cons_of_mem _ hi) (List.mem_cons_of_mem _ hj))

structure Optimum (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) where
  keep : Fin n → Bool
  augmentations : Nat
  augmentations_le : augmentations ≤ (2*n+2)^3
  compatible : IsAntichain before keep
  greatest : ∀ other, IsAntichain before other → value weight other ≤ value weight keep

/-- Read a maximum-weight antichain from the terminal residual cut.
    Chain decomposition establishes optimality in the proof and is erased at runtime. -/
def maximize (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before) :
    Optimum before weight := by
  let run := (initial before weight).saturate (source n) (sink n)
  have returned : run.isSome = true := Option.isSome_iff_exists.mpr (initial_saturates before weight)
  let result := run.get returned
  have found : run = some result := (Option.some_get returned).symm
  let coherent := initial_saturate_consistent before weight found
  let closed := initial_saturate_closed before weight found
  have cert := coherent.cutWitness order closed
  have rounds := FiniteCapacityFlow.Network.saturate_rounds_le (initial before weight) found
  rw [WeightedMatchingResidual.initial_size] at rounds
  have size : sink n+1 = 2*n+2 := by simp [sink,source,Nat.add_assoc]
  rw [size] at rounds
  refine ⟨picked result.cut.reached,result.augmentations,rounds,cert.1,?_⟩
  intro other compatible
  have coverage := cert.2
  let decomp := WeightedChainDecomposition.decompose order
    (WeightedChainDecomposition.Flow.ofMatching weight (WeightedMatchingResidual.matching result.residual n))
    coherent.valid.flow_valid
  change (∀ i, (decomp.chains.map (fun c => c.coverage i)).sum = weight i) ∧
    (decomp.chains.map WeightedPath.copies).sum = value weight (picked result.cut.reached) at coverage
  rw [← coverage.2]
  calc
    value weight other =
        (decomp.chains.map (fun c => value c.coverage other)).sum := by
      simp only [value,total]
      rw [← sum_swap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      cases hit : other i
      · simp [mask,hit,sum_zero]
      · simpa [mask,hit] using (coverage.1 i).symm
    _ ≤ (decomp.chains.map WeightedPath.copies).sum := by
      have compare (c : WeightedPath n) (used : c ∈ decomp.chains) :=
        chain_charge before other compatible c (decomp.ordered c used)
      generalize decomp.chains = cs at compare
      induction cs with
      | nil => exact Nat.le_refl 0
      | cons c rest ih =>
        exact Nat.add_le_add (compare c List.mem_cons_self)
          (ih (fun d used => compare d (List.mem_cons_of_mem _ used)))

end CVLab.WeightedAntichain

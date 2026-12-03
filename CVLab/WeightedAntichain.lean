import CVLab.WeightedMatchingRepair
import CVLab.InteractionExamples

namespace CVLab.WeightedAntichain

open WeightedChainDecomposition (Order WeightedPath)
open WeightedMatchingResidual (initial source sink picked)
open WeightedPosetCut (total mask)
open FiniteCapacityFlow (Network Result)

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

theorem Optimum.value_eq {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    (a b : Optimum before weight) : value weight a.keep = value weight b.keep :=
  Nat.le_antisymm (b.greatest _ a.compatible) (a.greatest _ b.compatible)
private def optimumFromCut (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (result : Result) (rounds : result.augmentations ≤ (2*n+2)^3)
    (coherent : WeightedMatchingResidual.Consistent result.residual before weight)
    (closed : WeightedMatchingResidual.ClosedCut n result.residual result.cut.reached) :
    Optimum before weight := by
  have cert := coherent.cutWitness order closed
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

structure State (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) where
  optimum : Optimum before weight
  flow : WeightedPosetCut.Matrix n
  valid : WeightedChainDecomposition.MatchingValid before weight flow

private def stateFromCut (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (result : Result) (rounds : result.augmentations ≤ (2*n+2)^3)
    (kept : FiniteCapacityFlow.Conserved (initial before weight) result.residual (source n) (sink n))
    (closed : WeightedMatchingResidual.ClosedCut n result.residual result.cut.reached) :
    State before weight :=
  let coherent := WeightedMatchingResidual.consistent_of_conserved kept
  ⟨optimumFromCut before weight order result rounds coherent closed,
    WeightedMatchingResidual.matching result.residual n,coherent.valid⟩

private def finish (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (net : Network) (square : net.Square)
    (seeded : FiniteCapacityFlow.Conserved (initial before weight) net (source n) (sink n)) :
    State before weight := by
  have size : net.size = sink n+1 := seeded.size.trans (WeightedMatchingResidual.initial_size ..)
  have startIn : source n < net.size := by rw [size,sink]; omega
  have endIn : sink n < net.size := by rw [size]; omega
  have different : source n ≠ sink n := by unfold sink; omega
  let run := net.saturate (source n) (sink n)
  have returned : run.isSome = true := Option.isSome_iff_exists.mpr (net.saturate_total square startIn endIn different)
  let result := run.get returned
  have found : run = some result := (Option.some_get returned).symm
  have kept := seeded.trans (net.saturate_conserved square startIn endIn different found)
  have closed := net.saturate_closed square startIn found
  have rounds := net.saturate_rounds_le found
  rw [size,show sink n+1 = 2*n+2 by simp [sink,source,Nat.add_assoc]] at rounds
  exact stateFromCut before weight order result rounds kept ⟨closed.1,closed.2.1,closed.2.2⟩

/-- Start with zero matching and cache the final matching along with its optimum. -/
def start (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before) : State before weight :=
  finish before weight order (initial before weight) (@WeightedMatchingResidual.initial_square n before weight)
    ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

/-- Read a maximum-weight antichain. The chain decomposition proving optimality is erased. -/
def maximize (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before) :
    Optimum before weight :=
  (start before weight order).optimum

/-- Reuse the feasible portion of the old matching and resume ordinary residual augmentation. -/
def reweight {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) : State before weight :=
  let flow := WeightedMatchingRepair.repair previous.flow weight
  let net := WeightedMatchingResidual.seed before weight flow
  finish before weight order net
    (@WeightedMatchingResidual.seed_square n before weight flow)
    (WeightedMatchingResidual.seed_conserved before weight flow
      (WeightedMatchingRepair.repair_valid before weight previous.valid))

theorem reweight_value {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) :
    value weight (reweight order previous weight).optimum.keep = value weight (maximize before weight order).keep := by
  exact Optimum.value_eq ..

structure Restart (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) where
  state : State before weight
  abandoned : Nat

private def finishOrRestart (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (attempts : Nat) (net : Network) (square : net.Square)
    (seeded : FiniteCapacityFlow.Conserved (initial before weight) net (source n) (sink n)) : Restart before weight :=
  match found : net.saturateBudget (source n) (sink n) attempts with
  | none => ⟨start before weight order,min attempts (net.size^3+1)⟩
  | some result =>
    have size : net.size = sink n+1 := seeded.size.trans (WeightedMatchingResidual.initial_size ..)
    have startIn : source n < net.size := by rw [size,sink]; omega
    have endIn : sink n < net.size := by rw [size]; omega
    have different : source n ≠ sink n := by unfold sink; omega
    have kept := seeded.trans (net.saturateBudget_conserved square startIn endIn different found)
    have closed := net.saturateBudget_closed square startIn found
    have rounds := (net.saturateBudget_rounds found).2
    have bounded : result.augmentations ≤ (2*n+2)^3 := by
      simpa only [size,sink,source,Nat.add_assoc] using rounds
    ⟨stateFromCut before weight order result bounded kept ⟨closed.1,closed.2.1,closed.2.2⟩,0⟩

/-- Give the repaired matching a bounded number of residual searches before restarting cold. -/
def reweightBounded {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) (attempts : Nat) : Restart before weight :=
  if attempts = 0 then ⟨start before weight order,0⟩
  else
    let flow := WeightedMatchingRepair.repair previous.flow weight
    let net := WeightedMatchingResidual.seed before weight flow
    finishOrRestart before weight order attempts net
      (@WeightedMatchingResidual.seed_square n before weight flow)
      (WeightedMatchingResidual.seed_conserved before weight flow
        (WeightedMatchingRepair.repair_valid before weight previous.valid))

theorem reweightBounded_value {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) (attempts : Nat) :
    value weight (reweightBounded order previous weight attempts).state.optimum.keep =
      value weight (maximize before weight order).keep :=
  Optimum.value_eq ..

private theorem finishOrRestart_work (before : Fin n → Fin n → Bool) (weight : Fin n → Nat)
    (order : Order before) (attempts : Nat) (net : Network) (square : net.Square)
    (seeded : FiniteCapacityFlow.Conserved (initial before weight) net (source n) (sink n)) :
    let run := finishOrRestart before weight order attempts net square seeded
    run.abandoned + run.state.optimum.augmentations ≤ attempts + (maximize before weight order).augmentations := by
  unfold finishOrRestart
  dsimp only
  split
  · exact Nat.add_le_add_right (Nat.min_le_left ..) _
  · rename_i result found
    have rounds := (Network.saturateBudget_rounds found).1
    change 0+result.augmentations ≤ attempts + (maximize before weight order).augmentations
    rw [Nat.zero_add]
    exact Nat.le_trans (Nat.le_of_lt rounds) (Nat.le_add_right ..)

/-- A restart costs at most the cold augmentation count plus the supplied speculative allowance. -/
theorem reweightBounded_work {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) (attempts : Nat) :
    let run := reweightBounded order previous weight attempts
    run.abandoned + run.state.optimum.augmentations ≤ attempts + (maximize before weight order).augmentations := by
  unfold reweightBounded
  dsimp only
  by_cases empty : attempts = 0
  · rw [if_pos empty]
    exact Nat.add_le_add_right (Nat.zero_le attempts) _
  · rw [if_neg empty]
    let flow := WeightedMatchingRepair.repair previous.flow weight
    exact finishOrRestart_work before weight order attempts (WeightedMatchingResidual.seed before weight flow)
      (@WeightedMatchingResidual.seed_square n before weight flow)
      (WeightedMatchingResidual.seed_conserved before weight flow
        (WeightedMatchingRepair.repair_valid before weight previous.valid))

end CVLab.WeightedAntichain

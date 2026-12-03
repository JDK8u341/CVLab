import CVLab.WeightedMatchingRepair
import CVLab.InteractionExamples

namespace CVLab.WeightedAntichain

open WeightedChainDecomposition (Order WeightedPath)
open WeightedMatchingResidual (initial source sink picked)
open WeightedPosetCut (total mask)
open FiniteCapacityFlow (Network Result)
open WeightedMatchingRepair (volume)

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

/-- Any feasible matching gives an upper bound on every antichain. -/
theorem matching_bound {before : Fin n → Fin n → Bool} {weight : Fin n → Nat} (order : Order before)
    {flow : WeightedPosetCut.Matrix n}
    (valid : WeightedChainDecomposition.MatchingValid before weight flow)
    {keep : Fin n → Bool} (compatible : IsAntichain before keep) :
    value weight keep + volume flow ≤ total weight := by
  let decomposition := WeightedChainDecomposition.decompose order
    (WeightedChainDecomposition.Flow.ofMatching weight flow) valid.flow_valid
  have coverage (i : Fin n) : (decomposition.chains.map (fun c => c.coverage i)).sum = weight i :=
    valid.cover_exact order i
  have charge :
      value weight keep ≤ (decomposition.chains.map WeightedPath.copies).sum := calc
    value weight keep = (decomposition.chains.map (fun c => value c.coverage keep)).sum := by
      simp only [value,total]
      rw [← sum_swap]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      cases hit : keep i
      · simp [mask,hit,sum_zero]
      · simpa [mask,hit] using (coverage i).symm
    _ ≤ (decomposition.chains.map WeightedPath.copies).sum := by
      have compare (c : WeightedPath n) (used : c ∈ decomposition.chains) :=
        chain_charge before keep compatible c (decomposition.ordered c used)
      generalize decomposition.chains = cs at compare
      induction cs with
      | nil => exact Nat.le_refl 0
      | cons c rest ih =>
        exact Nat.add_le_add (compare c List.mem_cons_self)
          (ih (fun d used => compare d (List.mem_cons_of_mem _ used)))
  rw [decomposition.entries] at charge
  simp only [WeightedChainDecomposition.Flow.read_ofMatching] at charge
  have sum : total (fun i => weight i-WeightedPosetCut.incoming flow i) + volume flow = total weight := by
    rw [volume,WeightedPosetCut.total_outgoing_eq_incoming,← WeightedPosetCut.totalAdd]
    exact congrArg total (funext fun i => Nat.sub_add_cancel (valid.1 i).1)
  omega
private def optimumFromCut (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (result : Result) (rounds : result.augmentations ≤ (2*n+2)^3)
    (coherent : WeightedMatchingResidual.Consistent result.residual before weight)
    (closed : WeightedMatchingResidual.ClosedCut n result.residual result.cut.reached) :
    Optimum before weight := by
  let cut := coherent.toCut order closed
  have balance := cut.weight_balance
  change value weight (picked result.cut.reached) + volume (WeightedMatchingResidual.matching result.residual n) =
    total weight at balance
  refine ⟨picked result.cut.reached,result.augmentations,rounds,fun _ _ => cut.antichain,?_⟩
  intro other compatible
  have le := matching_bound order coherent.valid compatible
  rw [← balance] at le
  exact Nat.le_of_add_le_add_right le

structure State (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) where
  optimum : Optimum before weight
  flow : WeightedPosetCut.Matrix n
  valid : WeightedChainDecomposition.MatchingValid before weight flow
  balance : value weight optimum.keep + volume flow = total weight

private def stateFromCut (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (result : Result) (rounds : result.augmentations ≤ (2*n+2)^3)
    (kept : FiniteCapacityFlow.Conserved (initial before weight) result.residual (source n) (sink n))
    (closed : WeightedMatchingResidual.ClosedCut n result.residual result.cut.reached) :
    State before weight :=
  let coherent := WeightedMatchingResidual.consistent_of_conserved kept
  ⟨optimumFromCut before weight order result rounds coherent closed,
    WeightedMatchingResidual.matching result.residual n,coherent.valid,(coherent.toCut order closed).weight_balance⟩

private structure Completion (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (net : Network) where
  state : State before weight
  volumeProgress : volume (WeightedMatchingResidual.matching net n) + state.optimum.augmentations ≤ volume state.flow

private def finish (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before)
    (net : Network) (square : net.Square)
    (seeded : FiniteCapacityFlow.Conserved (initial before weight) net (source n) (sink n)) :
    Completion before weight net := by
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
  let state := stateFromCut before weight order result rounds kept ⟨closed.1,closed.2.1,closed.2.2⟩
  refine ⟨state,?_⟩
  have spent := net.saturate_source_drop square startIn endIn different found
  have sourceBefore := WeightedMatchingResidual.source_balance seeded
  have sourceAfter := WeightedMatchingResidual.source_balance kept
  change net.rowTotal (source n) + volume (WeightedMatchingResidual.matching net n) = total weight at sourceBefore
  change result.residual.rowTotal (source n) + volume state.flow = total weight at sourceAfter
  change volume (WeightedMatchingResidual.matching net n) + result.augmentations ≤ volume state.flow
  omega

/-- Start with zero matching and cache the final matching along with its optimum. -/
def start (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before) : State before weight :=
  (finish before weight order (initial before weight) (@WeightedMatchingResidual.initial_square n before weight)
    ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩).state

/-- Read a maximum-weight antichain. The chain decomposition proving optimality is erased. -/
def maximize (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) (order : Order before) :
    Optimum before weight :=
  (start before weight order).optimum

/-- Reuse the feasible portion of the old matching and resume ordinary residual augmentation. -/
def reweight {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) : State before weight :=
  let flow := WeightedMatchingRepair.repair previous.flow weight
  let net := WeightedMatchingResidual.seed before weight flow
  (finish before weight order net
    (@WeightedMatchingResidual.seed_square n before weight flow)
    (WeightedMatchingResidual.seed_conserved before weight flow
      (WeightedMatchingRepair.repair_valid before weight previous.valid))).state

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

/-- The old antichain and the repaired matching enclose the new optimum. -/
def gap (weight : Fin n → Nat) (keep : Fin n → Bool) (flow : WeightedPosetCut.Matrix n) : Nat :=
  total weight - (value weight keep + volume flow)

theorem remaining_le_gap {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    (finished : State before weight) {keep : Fin n → Bool} (compatible : IsAntichain before keep)
    (seedFlow : WeightedPosetCut.Matrix n) :
    volume finished.flow - volume seedFlow ≤ gap weight keep seedFlow := by
  have le := finished.optimum.greatest keep compatible
  have balance := finished.balance
  unfold gap
  omega

theorem remaining_exact {before : Fin n → Fin n → Bool} {weight : Fin n → Nat}
    (finished : State before weight) (seedFlow : WeightedPosetCut.Matrix n) :
    volume finished.flow-volume seedFlow = gap weight finished.optimum.keep seedFlow := by
  have balance := finished.balance
  unfold gap
  omega

private theorem complement (weight : Fin n → Nat) (keep : Fin n → Bool) :
    value weight keep + value weight (fun i => !keep i) = total weight := by
  unfold value
  rw [← WeightedPosetCut.totalAdd]
  apply congrArg total
  funext i
  cases hit : keep i <;> simp [hit,mask]

private theorem complement_grows (old new : Fin n → Nat) (keep : Fin n → Bool) :
    value new (fun i => !keep i) ≤
      value old (fun i => !keep i) + value (fun i => new i-old i) (fun i => !keep i) := by
  unfold value
  rw [← WeightedPosetCut.totalAdd]
  have point (i : Fin n) : mask (!keep i) (new i) ≤ mask (!keep i) (old i) + mask (!keep i) (new i-old i) := by
    cases hit : keep i <;> simp [mask,hit] <;> omega
  unfold total
  induction List.finRange n with
  | nil => exact Nat.le_refl 0
  | cons i _ ih => exact Nat.add_le_add (point i) ih

/-- Increasing a capacity can increase the optimum matching volume only through the complement
    of a previous optimum antichain. Swapping the arguments gives the corresponding decrease bound. -/
theorem volume_increase_le {before : Fin n → Fin n → Bool} {oldWeight weight : Fin n → Nat}
    (order : Order before) (old : State before oldWeight) (new : State before weight) :
    volume new.flow ≤ volume old.flow +
      value (fun i => weight i-oldWeight i) (fun i => !old.optimum.keep i) := by
  have balance := old.balance
  have feasible := matching_bound order new.valid old.optimum.compatible
  have oldC := complement oldWeight old.optimum.keep
  have newC := complement weight old.optimum.keep
  have grows := complement_grows oldWeight weight old.optimum.keep
  omega

/-- Increases on the old antichain do not appear in this upper bound. -/
theorem repaired_gap_le_loss {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat}
    (old : State before oldWeight) (weight : Fin n → Nat) :
    gap weight old.optimum.keep (WeightedMatchingRepair.repair old.flow weight) ≤
      2*total (fun i => oldWeight i-weight i) +
        value (fun i => weight i-oldWeight i) (fun i => !old.optimum.keep i) := by
  have oldC := complement oldWeight old.optimum.keep
  have newC := complement weight old.optimum.keep
  have bound := complement_grows oldWeight weight old.optimum.keep
  have loss := WeightedMatchingRepair.repair_loss_of_change before oldWeight weight old.flow old.valid
  have balance := old.balance
  unfold gap
  omega

private def certifiedState {before : Fin n → Fin n → Bool} (weight : Fin n → Nat) (order : Order before)
    (keep : Fin n → Bool) (compatible : IsAntichain before keep) (flow : WeightedPosetCut.Matrix n)
    (valid : WeightedChainDecomposition.MatchingValid before weight flow)
    (equal : value weight keep + volume flow = total weight) :
    State before weight :=
  ⟨⟨keep,0,Nat.zero_le _,compatible,by
    intro other antichain
    have le := matching_bound order valid antichain
    rw [← equal] at le
    exact Nat.le_of_add_le_add_right le⟩,flow,valid,equal⟩

private def confined (old weight : Fin n → Nat) (keep : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => if keep i then decide (old i ≤ weight i) else weight i == old i)

private theorem confined_exact (old weight : Fin n → Nat) (keep : Fin n → Bool) :
    confined old weight keep = true ↔
      (∀ i, old i ≤ weight i) ∧ (∀ i, keep i = false → weight i = old i) := by
  rw [confined,List.all_eq_true]
  constructor
  · intro all
    refine ⟨fun i => ?_,fun i outside => ?_⟩
    · have hit := all i (mem_finRange i)
      cases atI : keep i <;> simp [atI,beq_iff_eq] at hit
      · simp [hit]
      · exact hit
    · simpa [outside,beq_iff_eq] using all i (mem_finRange i)
  · rintro ⟨increases,unchanged⟩ i _
    cases atI : keep i
    · simp [atI,unchanged i atI]
    · simp [atI,increases i]

private theorem fitting_increase {before : Fin n → Fin n → Bool} {oldWeight weight : Fin n → Nat}
    (old : State before oldWeight) (increases : ∀ i, oldWeight i ≤ weight i) :
    WeightedChainDecomposition.MatchingValid before weight old.flow :=
  ⟨fun i => ⟨Nat.le_trans (old.valid.1 i).1 (increases i),Nat.le_trans (old.valid.1 i).2 (increases i)⟩,old.valid.2⟩

private theorem confined_balance {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat}
    (old : State before oldWeight) (weight : Fin n → Nat)
    (unchanged : ∀ i, old.optimum.keep i = false → weight i = oldWeight i) :
    value weight old.optimum.keep + volume old.flow = total weight := by
  have equal : value weight (fun i => !old.optimum.keep i) = value oldWeight (fun i => !old.optimum.keep i) := by
    unfold value
    apply congrArg total
    funext i
    cases hit : old.optimum.keep i <;> simp [hit,mask,unchanged]
  have oldC := complement oldWeight old.optimum.keep
  have newC := complement weight old.optimum.keep
  have balance := old.balance
  omega

structure Checked (before : Fin n → Fin n → Bool) (weight : Fin n → Nat) where
  state : State before weight
  remainingBound : Nat
  reused : Bool
  repairSkipped : Bool
  rounds_le : state.optimum.augmentations ≤ remainingBound
  reuse_exact : reused = true ↔ remainingBound = 0

/-- If the old antichain and the repaired matching meet, no residual network is needed. -/
def reweightChecked {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) : Checked before weight :=
  if within : confined oldWeight weight previous.optimum.keep = true then
    let evidence := (confined_exact oldWeight weight previous.optimum.keep).mp within
    ⟨certifiedState weight order previous.optimum.keep previous.optimum.compatible previous.flow
      (fitting_increase previous evidence.1) (confined_balance previous weight evidence.2),0,true,true,
      Nat.le_refl 0,⟨fun _ => rfl,fun _ => rfl⟩⟩
  else
    let flow := WeightedMatchingRepair.repair previous.flow weight
    let valid := WeightedMatchingRepair.repair_valid before weight previous.valid
    let used := value weight previous.optimum.keep + volume flow
    let capacity := total weight
    let bound := capacity-used
    if equal : used = capacity then
      ⟨certifiedState weight order previous.optimum.keep previous.optimum.compatible flow valid equal,bound,true,false,
        Nat.zero_le _,by simp [bound,equal]⟩
    else
      let net := WeightedMatchingResidual.seed before weight flow
      let run := finish before weight order net (@WeightedMatchingResidual.seed_square n before weight flow)
        (WeightedMatchingResidual.seed_conserved before weight flow valid)
      ⟨run.state,bound,false,false,by
        have progress := run.volumeProgress
        rw [show WeightedMatchingResidual.matching net n = flow from WeightedMatchingResidual.seed_matching ..] at progress
        have estimate := remaining_le_gap run.state previous.optimum.compatible flow
        have step : run.state.optimum.augmentations ≤ volume run.state.flow-volume flow := by omega
        exact Nat.le_trans step estimate,by
        have le := matching_bound order valid previous.optimum.compatible
        change used ≤ capacity at le
        simp only [Bool.false_eq_true,false_iff,bound]
        omega⟩

theorem reweightChecked_value {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) :
    value weight (reweightChecked order previous weight).state.optimum.keep =
      value weight (maximize before weight order).keep :=
  Optimum.value_eq ..

theorem reweightChecked_bound {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (previous : State before oldWeight) (weight : Fin n → Nat) :
    (reweightChecked order previous weight).remainingBound =
      gap weight previous.optimum.keep (WeightedMatchingRepair.repair previous.flow weight) := by
  unfold reweightChecked
  dsimp only
  by_cases hit : confined oldWeight weight previous.optimum.keep = true
  · rw [dif_pos hit]
    have evidence := (confined_exact oldWeight weight previous.optimum.keep).mp hit
    rw [WeightedMatchingRepair.repair_exact before weight _ (fitting_increase previous evidence.1),
      gap,confined_balance previous weight evidence.2,Nat.sub_self]
  · rw [dif_neg hit]
    split <;> rfl

/-- Additions to the old antichain alone always admit the certified shortcut. -/
theorem reweightChecked_reuses_of_increase {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat}
    (order : Order before) (previous : State before oldWeight) (weight : Fin n → Nat)
    (increases : ∀ i, oldWeight i ≤ weight i)
    (unchanged : ∀ i, previous.optimum.keep i = false → weight i = oldWeight i) :
    (reweightChecked order previous weight).reused = true ∧
      (reweightChecked order previous weight).repairSkipped = true ∧
      (reweightChecked order previous weight).state.flow = previous.flow := by
  unfold reweightChecked
  rw [dif_pos ((confined_exact oldWeight weight previous.optimum.keep).mpr ⟨increases,unchanged⟩)]
  exact ⟨rfl,rfl,rfl⟩


/-- A budget comparison can be settled by either certificate before searching for an optimum. -/
structure TargetDecision where
  within : Bool
  augmentations : Option Nat
  repaired : Bool

def compareTarget {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (old : State before oldWeight) (weight : Fin n → Nat) (target : Nat) : TargetDecision :=
  if target < value weight old.optimum.keep then
    ⟨false,none,false⟩
  else if confined oldWeight weight old.optimum.keep then
    ⟨true,none,false⟩
  else
    let flow := WeightedMatchingRepair.repair old.flow weight
    if total weight ≤ target + volume flow then
      ⟨true,none,true⟩
    else
      let valid := WeightedMatchingRepair.repair_valid before weight old.valid
      let net := WeightedMatchingResidual.seed before weight flow
      let run := finish before weight order net (@WeightedMatchingResidual.seed_square n before weight flow)
        (WeightedMatchingResidual.seed_conserved before weight flow valid)
      ⟨decide (value weight run.state.optimum.keep ≤ target),some run.state.optimum.augmentations,true⟩

theorem compareTarget_exact {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat} (order : Order before)
    (old : State before oldWeight) (weight : Fin n → Nat) (target : Nat) (opt : Optimum before weight) :
    (compareTarget order old weight target).within = true ↔ value weight opt.keep ≤ target := by
  unfold compareTarget
  split
  · rename_i tooLarge
    have lower := opt.greatest _ old.optimum.compatible
    simp only [Bool.false_eq_true,false_iff]
    omega
  · rename_i fits
    split
    · rename_i hit
      have enclosed := (confined_exact oldWeight weight old.optimum.keep).mp hit
      have upper := matching_bound order (fitting_increase old enclosed.1) opt.compatible
      have exactBound := confined_balance old weight enclosed.2
      simp only [true_iff]
      omega
    · dsimp only
      split
      · rename_i bound
        have upper := matching_bound order (WeightedMatchingRepair.repair_valid before weight old.valid) opt.compatible
        simp only [true_iff]
        omega
      · simp only [decide_eq_true_eq]
        rw [Optimum.value_eq _ opt]

theorem compareTarget_rejects_before_repair {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat}
    (order : Order before) (old : State before oldWeight) (weight : Fin n → Nat) (target : Nat)
    (excess : target < value weight old.optimum.keep) :
    compareTarget order old weight target = ⟨false,none,false⟩ := by
  simp [compareTarget,excess]

theorem compareTarget_accepts_without_search {before : Fin n → Fin n → Bool} {oldWeight : Fin n → Nat}
    (order : Order before) (old : State before oldWeight) (weight : Fin n → Nat) (target : Nat)
    (enough : total weight ≤ target + volume (WeightedMatchingRepair.repair old.flow weight)) :
    let decision := compareTarget order old weight target
    decision.within = true ∧ decision.augmentations = none := by
  have bound := matching_bound order (WeightedMatchingRepair.repair_valid before weight old.valid)
    old.optimum.compatible
  have fits : ¬ target < value weight old.optimum.keep := by omega
  unfold compareTarget
  rw [if_neg fits]
  split <;> simp [enough]

end CVLab.WeightedAntichain

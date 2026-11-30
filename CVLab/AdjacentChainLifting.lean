import CVLab.FourSlotChain
import CVLab.TiledFourSlotLifting
import CVLab.SlotInteraction

namespace CVLab

open BoundaryMachine

def chainObservedBit {copies : Nat} (key : Fin copies × Fin 7) (output : Fin copies → Fin 128) : Bool :=
  fourSlotOutputBit key.2 (output key.1)

/-- Read the left tile's third satellite one step after applying the quiescent external command. -/
def chainSeamObservation {seams : Nat} (rule : Rule) (seam : Fin seams) :
    Observation (Fin (seams + 1) → Fin 512) :=
  (placedFourSlotMachine (seams + 1) 3 rule).wordObservation chainObservedBit (seam.castSucc, 6) [fun _ => 0]

private theorem satellite_read (rule : Rule) (state : Fin 512) :
    fourSlotOutputBit 6 ((fourSlotSource rule).emit state) = decodeSites fourSlotBoard.cells state (2,1) :=
  decodeSites_encode_at _ _ (by decide : ((2,1) : Point) ∈ fourSlotBoard.outlet)

private def seamProbe (rule : Rule) (a b : Fin 512) : Bool :=
  step rule (chainInputConfig a 0 0 (chainRawToWest b)) (2,1)

private theorem seam_probe_eq {seams : Nat} (rule : Rule) (i : Fin seams) (states : Fin (seams + 1) → Fin 512) :
    chainSeamObservation rule i states = seamProbe rule (states i.castSucc) (states i.succ) := by
  change fourSlotOutputBit 6 ((placedFourSlotMachine (seams + 1) 3 rule).emit
    ((placedFourSlotMachine (seams + 1) 3 rule).advance (fun _ => 0) states) i.castSucc) = _
  rw [placedFourSlot_chain_emit, satellite_read, placedFourSlot_raw_advance]
  unfold chainRawAdvance
  rw [decodeSites_encode_at _ _ (by decide : ((2,1) : Point) ∈ fourSlotBoard.cells)]
  have next : chainNext 0 (chainRawToWest ∘ states) i.castSucc = chainRawToWest (states i.succ) := by
    have bound : i.castSucc.val + 1 < seams + 1 := Nat.succ_lt_succ i.isLt
    unfold chainNext
    rw [dif_pos bound]
    rfl
  rw [next]
  unfold seamProbe
  apply step_local
  intro q near
  have notWest : q.1 ≠ -1 := by omega
  simp [chainInputConfig, selectSites, notWest]

theorem chainSeamObservation_depends {seams : Nat} (rule : Rule) (i : Fin seams) :
    DependsOnSlots [i.castSucc, i.succ] (chainSeamObservation rule i) := by
  intro a b agree
  rw [seam_probe_eq, seam_probe_eq, agree _ (by simp), agree _ (by simp)]

theorem chainSeamObservation_wordSpan {seams : Nat} (rule : Rule) (i : Fin seams) :
    (placedFourSlotMachine (seams + 1) 3 rule).WordSpan chainObservedBit (chainSeamObservation rule i) :=
  .generator ⟨(i.castSucc, 6), [fun _ => 0], rfl⟩

private def seamChanges {seams : Nat} (i : Fin seams) : List (SlotChange (fun _ : Fin (seams + 1) => Fin 512)) :=
  [⟨i.castSucc, 0, 8⟩, ⟨i.succ, 0, 7⟩]

private theorem seamEndpointsDistinct {seams : Nat} (i : Fin seams) : i.castSucc ≠ i.succ := by
  intro equal
  have values := congrArg Fin.val equal
  change i.val = i.val + 1 at values
  omega

private theorem seamProbe_four_cases (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    seamProbe rule 0 0 = false ∧ seamProbe rule 0 7 = true ∧
      seamProbe rule 8 0 = false ∧ seamProbe rule 8 7 = false := by
  rcases supported with rfl | rfl <;> decide +kernel

private theorem seamDifference_diag {seams : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (i : Fin seams) (states : Fin (seams + 1) → Fin 512) :
    slotDifferences (seamChanges i) (chainSeamObservation rule i) states = true := by
  have apart := seamEndpointsDistinct i
  obtain ⟨empty, right, left, both⟩ := seamProbe_four_cases rule supported
  simp [seamChanges, slotDifferences, slotDifference, seam_probe_eq, setSlot_other, apart, Ne.symm apart,
    empty, right, left, both]

private theorem seamDifference_off_diag {seams : Nat} (rule : Rule) (i j : Fin seams) (different : i ≠ j) :
    slotDifferences (seamChanges i) (chainSeamObservation rule j) = zeroObservation := by
  apply slotDifferences_zero_of_absent (chainSeamObservation_depends rule j)
  have indexDifferent : i.val ≠ j.val := fun same => different (Fin.ext same)
  by_cases left : i.castSucc ∈ [j.castSucc, j.succ]
  · refine ⟨⟨i.succ, 0, 7⟩, by simp [seamChanges], ?_⟩
    change i.succ ∉ [j.castSucc, j.succ]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at left ⊢
    rintro (first | second)
    · rcases left with same | crossed
      · have values : i.val = j.val := congrArg (fun k : Fin (seams + 1) => k.val) same
        exact indexDifferent values
      · have one : i.val = j.val + 1 := congrArg (fun k : Fin (seams + 1) => k.val) crossed
        have two : i.val + 1 = j.val := congrArg (fun k : Fin (seams + 1) => k.val) first
        omega
    · have values : i.val + 1 = j.val + 1 := congrArg (fun k : Fin (seams + 1) => k.val) second
      omega
  · exact ⟨⟨i.castSucc, 0, 8⟩, by simp [seamChanges], left⟩

private def seamSumOn {seams : Nat} (rule : Rule) (selected : Fin seams → Bool) (indices : List (Fin seams)) :
    Observation (Fin (seams + 1) → Fin 512) :=
  indices.foldr (fun i rest => if selected i then addObservation (chainSeamObservation rule i) rest else rest)
    zeroObservation

def chainSeamSum {seams : Nat} (rule : Rule) (selected : Fin seams → Bool) :
    Observation (Fin (seams + 1) → Fin 512) :=
  seamSumOn rule selected (List.finRange seams)

theorem chainSeamSum_wordSpan {seams : Nat} (rule : Rule) (selected : Fin seams → Bool) :
    (placedFourSlotMachine (seams + 1) 3 rule).WordSpan chainObservedBit (chainSeamSum rule selected) := by
  unfold chainSeamSum
  generalize List.finRange seams = indices
  induction indices with
  | nil => exact .zero
  | cons i rest ih =>
    unfold seamSumOn
    rw [List.foldr_cons]
    split
    · exact .add (chainSeamObservation_wordSpan rule i) ih
    · exact ih

private theorem seamDifference_sum {seams : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (selected : Fin seams → Bool) (indices : List (Fin seams)) (unique : indices.Nodup)
    (i : Fin seams) (states : Fin (seams + 1) → Fin 512) :
    slotDifferences (seamChanges i) (seamSumOn rule selected indices) states =
      if i ∈ indices then selected i else false := by
  induction indices with
  | nil => simp [seamSumOn, zeroObservation]
  | cons j rest ih =>
    have ⟨fresh, tail⟩ := List.nodup_cons.mp unique
    have smaller := ih tail
    by_cases same : j = i
    · subst j
      cases kept : selected i
      · simp [seamSumOn, kept, show slotDifferences (seamChanges i)
          (rest.foldr (fun j next => if selected j then addObservation (chainSeamObservation rule j) next else next)
            zeroObservation) states = false from smaller.trans (if_neg fresh)]
      · have tailZero := smaller.trans (if_neg fresh)
        change slotDifferences (seamChanges i)
          (if selected i then addObservation (chainSeamObservation rule i) (seamSumOn rule selected rest)
            else seamSumOn rule selected rest) states = _
        simp [kept, slotDifferences_add, addObservation, tailZero, seamDifference_diag rule supported]
    · have outside := seamDifference_off_diag rule i j (Ne.symm same)
      change slotDifferences (seamChanges i)
        (if selected j then addObservation (chainSeamObservation rule j) (seamSumOn rule selected rest)
          else seamSumOn rule selected rest) states = _
      cases kept : selected j <;>
        simp [kept, slotDifferences_add, addObservation, outside, zeroObservation, smaller, Ne.symm same]

/-- Every seam contributes an independent GF(2) direction modulo all sums of one-tile functions. -/
theorem chainSeamSum_local_only {seams : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (selected : Fin seams → Bool) (low : SlotDegree 1 (chainSeamSum rule selected)) :
    ∀ i, selected i = false := by
  intro i
  have unique : ((seamChanges i).map SlotChange.slot).Nodup := by
    simp [seamChanges, seamEndpointsDistinct i]
  have zero := slotDegree_annihilated low (seamChanges i) unique (by simp [seamChanges])
  have test := seamDifference_sum rule supported selected (List.finRange seams) (finRange_distinct seams) i (fun _ => 0)
  have actual := congrFun zero (fun _ => 0)
  change slotDifferences (seamChanges i) (seamSumOn rule selected (List.finRange seams)) (fun _ => 0) = false at actual
  rw [actual, if_pos (mem_finRange i)] at test
  exact test.symm

end CVLab

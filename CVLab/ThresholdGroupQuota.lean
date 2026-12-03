import CVLab.ThresholdGroupFamily

namespace CVLab.ThresholdSeamClosure.GroupBudget

open EndpointSignatures
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)

variable {m : Nat} {widths : Fin m → Nat}

structure FixedEnds (widths : Fin m → Nat) where
  lane : Fin m
  piece : Range
  cap : piece.hi ≤ widths lane+1
  first : Nat
  last : Nat
  left : EndpointSignatures.Range.Internal piece first
  right : EndpointSignatures.Range.Internal piece last
  ordered : first < last

namespace FixedEnds

def capacity (s : FixedEnds widths) : Nat := s.last-s.first

theorem capacity_pos (s : FixedEnds widths) : 0 < s.capacity := Nat.sub_pos_of_lt s.ordered

def gaps (s : FixedEnds widths) (request : Nat) : Nat := max 1 (min request s.capacity)

theorem gaps_pos (s : FixedEnds widths) (n : Nat) : 0 < s.gaps n :=
  Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left ..)

theorem gaps_le (s : FixedEnds widths) (n : Nat) : s.gaps n ≤ s.capacity :=
  Nat.max_le.mpr ⟨s.capacity_pos,Nat.min_le_right ..⟩

theorem gaps_exact (s : FixedEnds widths) (n : Nat) (positive : 0 < n) (fits : n ≤ s.capacity) :
    s.gaps n = n := by
  unfold gaps
  rw [Nat.min_eq_left fits,Nat.max_eq_right positive]

theorem gaps_mono (s : FixedEnds widths) (i j : Nat) (le : i ≤ j) : s.gaps i ≤ s.gaps j := by
  have inner : min i s.capacity ≤ min j s.capacity :=
    Nat.le_min.mpr ⟨Nat.le_trans (Nat.min_le_left ..) le,Nat.min_le_right ..⟩
  exact Nat.max_le.mpr ⟨Nat.le_max_left ..,Nat.le_trans inner (Nat.le_max_right ..)⟩

def group (s : FixedEnds widths) (n : Nat) : Group widths :=
  Group.fromEnds s.lane s.piece s.cap (s.gaps n) s.first s.last (s.gaps_pos n) (s.gaps_le n) s.left s.right

def cost (s : FixedEnds widths) (seams : List (Seam widths)) (other : List (Group widths))
    (outer : List (Port widths)) (n : Nat) : Nat := compressedWidth seams (s.group n::other) outer

def Compatible (s : FixedEnds widths) (seams : List (Seam widths)) (other : List (Group widths))
    (outer : List (Port widths)) : Prop :=
  admitted seams (s.group 1::other) ∧
    (s.group 1::other).Pairwise Group.Separate ∧
    separatedFrom (s.group 1::other) outer

theorem context (s : FixedEnds widths) (seams : List (Seam widths)) (other : List (Group widths))
    (outer : List (Port widths)) (good : s.Compatible seams other outer) (n : Nat) :
    admitted seams (s.group n::other) ∧
      (s.group n::other).Pairwise Group.Separate ∧ separatedFrom (s.group n::other) outer := by
  obtain ⟨valid,apart,outside⟩ := good
  obtain ⟨clear,tail⟩ := List.pairwise_cons.mp apart
  refine ⟨?_, List.pairwise_cons.mpr ⟨clear,tail⟩,?_⟩
  · intro a used
    rcases List.mem_cons.mp used with rfl | fromList
    · exact valid (s.group 1) List.mem_cons_self
    · exact valid a (List.mem_cons_of_mem _ fromList)
  · intro a used
    rcases List.mem_cons.mp used with rfl | fromList
    · exact outside (s.group 1) List.mem_cons_self
    · exact outside a (List.mem_cons_of_mem _ fromList)

theorem cost_exact (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer)
    (n : Nat) :
    s.cost seams other outer n = width seams ((s.group n).markers ++ (other.flatMap Group.markers ++ outer)) := by
  obtain ⟨valid,apart,outside⟩ := s.context seams other outer good n
  rw [cost,compressedWidth_exact seams layout _ _ valid apart outside,List.flatMap_cons,List.append_assoc]

private theorem compatibleReads (s : FixedEnds widths) (seams : List (Seam widths))
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer) :
    s.piece ∈ supported seams [] s.lane ∧
      OutsidePorts s.lane s.piece (other.flatMap Group.markers ++ outer) := by
  obtain ⟨valid,apart,outside⟩ := good
  obtain ⟨clear,_⟩ := List.pairwise_cons.mp apart
  refine ⟨valid (s.group 1) List.mem_cons_self,?_⟩
  intro p used
  rcases List.mem_append.mp used with group | tail
  · obtain ⟨part,listed,h⟩ := List.mem_flatMap.mp group
    exact (s.group 1).outside_markers part (clear part listed) p h
  · exact outside (s.group 1) List.mem_cons_self p tail

/-- The measured cost is optimal among placements with these ends and this quota. -/
theorem cost_le_placement (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer)
    {n : Nat} (a : Placement s.piece n) (positive : 0 < n)
    (left : a.coord 0 = s.first) (right : a.coord n = s.last)
    (valid : s.piece ∈ supported seams [] s.lane) :
    s.cost seams other outer n ≤ width seams (a.markers s.lane valid ++ (other.flatMap Group.markers ++ outer)) := by
  let b := (s.group n).place
  obtain ⟨_,outside⟩ := s.compatibleReads seams other outer good
  have available := a.quota_fits
  rw [left,right] at available
  have quota := s.gaps_exact n positive available
  obtain ⟨i,largest⟩ := a.has_widest positive
  have total := a.span_le ((a.gapAt i).gap+1) (fun j => Nat.succ_le_succ (largest j))
  rw [left,right] at total
  have covered : s.capacity ≤ s.gaps n*((a.gapAt i).gap+1) := by rwa [quota]
  have ends : a.ends s.lane valid = b.ends s.lane valid := by
    apply Prod.ext
    · apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        exact left.trans (balancedCoord_first ..).symm
    · apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        exact right.trans (balancedCoord_last _ _ _ (s.gaps_pos n) (Nat.le_of_lt s.ordered)).symm
  rw [s.cost_exact seams layout other outer good]
  apply width_replace (Fiber.geometry seams) layout s.lane valid a b _ outside ends i
  intro j
  have fit : (b.gapAt j).gap+1 ≤ gapSize (s.gaps n) s.capacity :=
    balanced_gap _ _ _ (s.gaps_pos n) (s.gaps_le n) s.left s.right j
  exact Nat.le_of_succ_le_succ (Nat.le_trans fit (gapSize_lower covered))

/-- Fixed ends and the widest unresolved gap determine the group cost in any outside context. -/
theorem cost_of_gap_le (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer)
    (i j : Nat) (order : gapSize (s.gaps j) s.capacity ≤ gapSize (s.gaps i) s.capacity) :
    s.cost seams other outer j ≤ s.cost seams other outer i := by
  let a := s.group i
  let b := s.group j
  obtain ⟨admitted,clearOuter⟩ := s.compatibleReads seams other outer good
  have ends : a.place.ends s.lane admitted = b.place.ends s.lane admitted := by
    apply Prod.ext
    · apply Sigma.ext
      · rfl
      · exact heq_of_eq (Fin.ext ((balancedCoord_first ..).trans (balancedCoord_first ..).symm))
    · apply Sigma.ext
      · rfl
      · apply heq_of_eq
        apply Fin.ext
        exact (balancedCoord_last _ _ _ (s.gaps_pos i) (Nat.le_of_lt s.ordered)).trans
          (balancedCoord_last _ _ _ (s.gaps_pos j) (Nat.le_of_lt s.ordered)).symm
  rw [s.cost_exact seams layout other outer good,s.cost_exact seams layout other outer good]
  apply width_replace (Fiber.geometry seams) layout s.lane admitted a.place b.place
    (other.flatMap Group.markers ++ outer) clearOuter ends a.widest
  intro k
  have maxA : (a.place.gapAt a.widest).gap+1 = gapSize (s.gaps i) s.capacity :=
    first_gap_max _ _ _ (s.gaps_pos i) (s.gaps_le i) s.left s.right
  have maxB : (b.place.gapAt k).gap+1 ≤ gapSize (s.gaps j) s.capacity :=
    balanced_gap _ _ _ (s.gaps_pos j) (s.gaps_le j) s.left s.right k
  exact Nat.le_of_succ_le_succ (Nat.le_trans maxB (Nat.le_trans order (Nat.le_of_eq maxA.symm)))

theorem cost_same_gap (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer)
    (i j : Nat) (equal : gapSize (s.gaps i) s.capacity = gapSize (s.gaps j) s.capacity) :
    s.cost seams other outer i = s.cost seams other outer j :=
  Nat.le_antisymm (s.cost_of_gap_le seams layout other outer good j i (Nat.le_of_eq equal))
    (s.cost_of_gap_le seams layout other outer good i j (Nat.le_of_eq equal.symm))

/-- More available gaps never worsen the best second-batch budget at fixed ends. -/
theorem cost_mono (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer)
    (i j : Nat) (order : i ≤ j) :
    s.cost seams other outer j ≤ s.cost seams other outer i := by
  apply s.cost_of_gap_le seams layout other outer good
  exact gapSize_lower (Nat.le_trans (gapSize_covers (s.gaps i) s.capacity (s.gaps_pos i))
    (Nat.mul_le_mul_right _ (s.gaps_mono i j order)))

/-- Find the least positive number of gaps that meets the supplied budget. -/
def search (s : FixedEnds widths) (seams : List (Seam widths)) (other : List (Group widths))
    (outer : List (Port widths)) (budget : Nat) : MonotoneSearch.Result :=
  MonotoneSearch.search (fun n => decide (s.cost seams other outer n ≤ budget)) 1 (s.capacity+1)

def leastQuota (s : FixedEnds widths) (seams : List (Seam widths)) (other : List (Group widths))
    (outer : List (Port widths)) (budget : Nat) : Option Nat :=
  let n := (s.search seams other outer budget).index
  if n ≤ s.capacity then some (n+1) else none

theorem leastQuota_exact (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer) (budget : Nat) :
    match s.leastQuota seams other outer budget with
    | none => ∀ n, 0 < n → n ≤ s.capacity → budget < s.cost seams other outer n
    | some count => 2 ≤ count ∧ count ≤ s.capacity+1 ∧ s.cost seams other outer (count-1) ≤ budget ∧
        ∀ n, 0 < n → n < count-1 → budget < s.cost seams other outer n := by
  let pred := fun n => decide (s.cost seams other outer n ≤ budget)
  have mono (i j : Nat) (le : i ≤ j) (small : pred i = true) : pred j = true :=
    decide_eq_true (Nat.le_trans (s.cost_mono seams layout other outer good i j le) (of_decide_eq_true small))
  let position := (s.search seams other outer budget).index
  have bounds := MonotoneSearch.search_spec pred mono 1 (s.capacity+1) (by omega)
  change 1 ≤ position ∧ position ≤ s.capacity+1 ∧ _ at bounds
  unfold leastQuota
  change (match if position ≤ s.capacity then some (position+1) else none with
    | none => _
    | some count => _)
  by_cases found : position ≤ s.capacity
  · rw [if_pos found]
    have enough : pred position = true := bounds.2.2.2 position (Nat.le_refl _) (by omega)
    refine ⟨by omega,by omega,?_,?_⟩
    · rw [Nat.add_sub_cancel]
      exact of_decide_eq_true enough
    · intro n pos earlier
      have smaller : n < position := by omega
      exact Nat.lt_of_not_ge (of_decide_eq_false (bounds.2.2.1 n pos smaller))
  · rw [if_neg found]
    intro n pos within
    have smaller : n < position := by omega
    exact Nat.lt_of_not_ge (of_decide_eq_false (bounds.2.2.1 n pos smaller))

/-- No arrangement with these ends and fewer probes can meet the target. -/
theorem leastQuota_lower (s : FixedEnds widths) (seams : List (Seam widths)) (layout : Layout widths)
    (other : List (Group widths)) (outer : List (Port widths)) (good : s.Compatible seams other outer)
    (budget : Nat) {n : Nat} (a : Placement s.piece n) (positive : 0 < n)
    (left : a.coord 0 = s.first) (right : a.coord n = s.last)
    (valid : s.piece ∈ supported seams [] s.lane)
    (works : width seams (a.markers s.lane valid ++ (other.flatMap Group.markers ++ outer)) ≤ budget) :
    ∃ count, s.leastQuota seams other outer budget = some count ∧ count ≤ n+1 := by
  have among := s.leastQuota_exact seams layout other outer good budget
  have best := Nat.le_trans (s.cost_le_placement seams layout other outer good a positive left right valid) works
  cases result : s.leastQuota seams other outer budget with
  | none =>
    rw [result] at among
    have room := a.quota_fits
    rw [left,right] at room
    have bad := among n positive room
    omega
  | some count =>
    rw [result] at among
    refine ⟨count,rfl,?_⟩
    by_cases earlier : n < count-1
    · have bad := among.2.2.2 n positive earlier
      omega
    · omega

theorem search_calls (s : FixedEnds widths) (seams : List (Seam widths)) (other : List (Group widths))
    (outer : List (Port widths)) (budget bits : Nat) (small : s.capacity < 2^bits) :
    (s.search seams other outer budget).comparisons ≤ bits := by
  apply MonotoneSearch.comparison_bound
  simpa only [Nat.add_sub_cancel] using small

end FixedEnds
end CVLab.ThresholdSeamClosure.GroupBudget

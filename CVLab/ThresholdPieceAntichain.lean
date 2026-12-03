import CVLab.ThresholdPieceCompatibility
import CVLab.ThresholdGapCoverage
import CVLab.WeightedAntichain

namespace CVLab.ThresholdSeamClosure.GroupBudget.PieceAntichain

open EndpointSignatures
open IndependentChainConditionalBudget (Port Layout)
open QuotaBoxSearch (Contains)
open PieceCompatibility (comparisons comparisons_exact)
open WeightedAntichain (value)

variable {m : Nat} {widths : Fin m → Nat}

def select (items : List α) (keep : Fin items.length → Bool) : List α :=
  ((List.finRange items.length).filter keep).map items.get

private theorem list_of_ordinals (xs : List α) : (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_get
  · simp
  · simp [List.get_eq_getElem]

private theorem select_common (seams : List (Seam widths)) (items : List (FixedEnds widths))
    (keep : Fin items.length → Bool) :
    WeightedAntichain.IsAntichain (comparisons seams items) keep ↔ JointQuota.Common seams (select items keep) := by
  rw [PieceCompatibility.common_iff_antichain]
  constructor
  · intro good a ha b hb conflict
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
    have yes := (comparisons_exact seams items i j).mpr conflict
    exact Bool.noConfusion ((good i j (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2).symm.trans yes)
  · intro good i j hi hj
    apply Bool.eq_false_iff.mpr
    intro yes
    exact good _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_finRange i,hi⟩)) _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨mem_finRange j,hj⟩))
      ((comparisons_exact seams items i j).mp yes)

private theorem quotas_length (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) : qs.length = items.length := by
  induction items generalizing qs with
  | nil => cases qs with
    | nil => rfl
    | cons q tail => exact False.elim fits
  | cons a rest ih => cases qs with
    | nil => exact False.elim fits
    | cons q tail => exact congrArg Nat.succ (ih tail fits.2.2)

private theorem get_range (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) (i : Fin items.length) :
    0 < qs.get (i.cast (quotas_length items qs fits).symm) ∧
      qs.get (i.cast (quotas_length items qs fits).symm) ≤ (items.get i).capacity := by
  induction items generalizing qs with
  | nil => exact Fin.elim0 i
  | cons a rest ih =>
    cases qs with
    | nil => exact False.elim fits
    | cons q tail =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact ⟨fits.1,fits.2.1⟩
      · exact ih tail fits.2.2 j

private theorem groups_ordinals (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) :
    (List.finRange items.length).map (fun i => (items.get i).group (qs.get (i.cast (quotas_length items qs fits).symm))) =
      SharedQuota.groups items qs := by
  apply List.ext_get
  · simp [SharedQuota.groups,quotas_length items qs fits]
  · intro j left right
    simp [List.get_eq_getElem,SharedQuota.groups,List.getElem_zipWith]

private theorem order (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (checked : SharedQuota.valid seams items outer = true) :
    WeightedChainDecomposition.Order (comparisons seams items) := by
  let qs := QuotaBoxSearch.lows (SharedQuota.box items)
  have fits := QuotaBoxSearch.lows_in (SharedQuota.box items)
  have valid : admitted seams (SharedQuota.groups items qs) := ((check_exact ..).mp checked).1
  refine ⟨fun i => ?_,fun {i j k} ab bc => ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hit
    have appears : (items.get i).group (qs.get (i.cast (quotas_length items qs fits).symm)) ∈
        SharedQuota.groups items qs := by
      rw [← groups_ordinals items qs fits]
      exact List.mem_map_of_mem (mem_finRange i)
    exact PieceCompatibility.before_irrefl seams _ (valid _ appears) ((comparisons_exact seams items i i).mp hit)
  · exact (comparisons_exact seams items i k).mpr
      (PieceCompatibility.before_trans seams ((comparisons_exact seams items i j).mp ab)
        ((comparisons_exact seams items j k).mp bc))

private theorem widest_group (a : FixedEnds widths) (q : Nat) (positive : 0 < q) (within : q ≤ a.capacity) :
    (JointGap.widest (a.group q)).gap = (a.capacity-1)/q := by
  have gap : (JointGap.widest (a.group q)).gap+1 = gapSize (a.gaps q) a.capacity :=
    first_gap_max _ _ _ (a.gaps_pos q) (a.gaps_le q) a.left a.right
  rw [a.gaps_exact q positive within,gapSize_eq_div positive a.capacity_pos] at gap
  exact Nat.add_right_cancel gap

private theorem lower (seams : List (Seam widths)) (layout : Layout widths) (items : List (FixedEnds widths))
    (outer : List (Port widths)) (good : SharedQuota.valid seams items outer = true)
    (qs : List Nat) (fits : Contains (SharedQuota.box items) qs) (keep : Fin items.length → Bool)
    (common : JointQuota.Common seams (select items keep)) :
    value (fun i => ((items.get i).capacity-1) / qs.get (i.cast (quotas_length items qs fits).symm)) keep ≤
      SharedQuota.cost seams items outer qs := by
  let ordinals := List.finRange items.length
  let getGroup := fun i => (items.get i).group (qs.get (i.cast (quotas_length items qs fits).symm))
  let selected := (ordinals.filter keep).map getGroup
  let rest := (ordinals.filter (fun i => !keep i)).map getGroup
  have perm : List.Perm (selected++rest) (SharedQuota.groups items qs) := by
    rw [← groups_ordinals items qs fits]
    exact (List.map_append ..) ▸ (List.filter_append_perm keep ordinals).map getGroup
  obtain ⟨t,legal,inside⟩ := common
  have witnessed : JointGap.Common seams selected := by
    refine ⟨t,legal,?_⟩
    intro a used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    exact inside _ (List.mem_map_of_mem hi)
  have gapBound := PieceCompatibility.lower_subfamily seams layout _ selected rest outer perm
    (SharedQuota.safe_all seams layout items outer good qs fits) witnessed
  rw [WeightedAntichain.value_filter,← List.map_congr_left (fun i _ =>
    widest_group (items.get i) _ (get_range items qs fits i).1 (get_range items qs fits i).2)]
  simpa only [selected,List.map_map,Function.comp_def] using gapBound

/-- The unrevealed part of the widest balanced bracket, indexed by the original group. -/
def gapWeight (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) (i : Fin items.length) : Nat :=
  ((items.get i).capacity-1) / qs.get (i.cast (quotas_length items qs fits).symm)

/-- Compute just the contribution of simultaneously available interior gaps. -/
def interiorWidth (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (qs : List Nat) (fits : Contains (SharedQuota.box items) qs) (checked : SharedQuota.valid seams items outer = true) :
    Nat :=
  let best := WeightedAntichain.maximize (comparisons seams items) (gapWeight items qs fits)
    (order seams items outer checked)
  value (gapWeight items qs fits) best.keep

theorem interiorWidth_lower (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) (checked : SharedQuota.valid seams items outer = true) :
    interiorWidth seams items outer qs fits checked ≤ SharedQuota.cost seams items outer qs := by
  let best := WeightedAntichain.maximize (comparisons seams items) (gapWeight items qs fits)
    (order seams items outer checked)
  exact lower seams layout items outer checked qs fits best.keep ((select_common ..).mp best.compatible)

/-- If all ports outside the group spans are read, the interior antichain gives the entire second-batch width. -/
theorem interiorWidth_exact (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) (checked : SharedQuota.valid seams items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer) :
    interiorWidth seams items outer qs fits checked = SharedQuota.cost seams items outer qs := by
  apply Nat.le_antisymm (interiorWidth_lower seams layout items outer qs fits checked)
  obtain ⟨legal,apart,outside⟩ := SharedQuota.safe_all seams layout items outer checked qs fits
  apply JointGap.upper seams layout _ outer legal apart outside cover
  intro t valid
  let keep (i : Fin items.length) :=
    let a := items.get i
    decide (a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi)
  have common : JointQuota.Common seams (select items keep) := by
    refine ⟨t,valid,?_⟩
    intro a used
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp used
    have h := (List.mem_filter.mp hi).2
    unfold keep at h
    unfold Projection.Range.Has
    exact of_decide_eq_true h
  let best := WeightedAntichain.maximize (comparisons seams items) (gapWeight items qs fits)
    (order seams items outer checked)
  have same :
      ((List.filter (fun a : Group widths => decide
        (a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi)) (SharedQuota.groups items qs)).map
          (fun a => (JointGap.widest a).gap)).sum = value (gapWeight items qs fits) keep := by
    rw [← groups_ordinals items qs fits,List.filter_map,List.map_map,WeightedAntichain.value_filter]
    congr 1
    apply List.map_congr_left
    intro i _
    exact widest_group (items.get i) _ (get_range items qs fits i).1 (get_range items qs fits i).2
  rw [same]
  exact best.greatest keep ((select_common ..).mpr common)

theorem interiorWidth_physical (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) (checked : SharedQuota.valid seams items outer = true)
    (cover : JointGap.Covers (SharedQuota.groups items qs) outer)
    (source : List (Fin layout.size)) (addresses : source.map layout.port =
      (SharedQuota.groups items qs).flatMap Group.markers ++ outer)
    (rule : Rule) (rules : rule = life ∨ rule = highLife) (clock budget : Nat) :
    PhysicalSecondBatchBudget seams layout rule clock source budget ↔
      interiorWidth seams items outer qs fits checked ≤ budget := by
  rw [width_physical seams layout source rule rules clock budget,addresses,
    interiorWidth_exact seams layout items outer qs fits checked cover]
  obtain ⟨valid,apart,outside⟩ := SharedQuota.safe_all seams layout items outer checked qs fits
  exact Iff.of_eq (by rw [SharedQuota.cost,compressedWidth_exact seams layout _ _ valid apart outside])

/-- Invalid square estimates contribute zero. The index preserves the identity of each group. -/
def weight (items : List (FixedEnds widths)) (anchors : Fin items.length → Nat) (i : Fin items.length) : Nat :=
  let n := anchors i
  if n*n ≤ (items.get i).capacity-1 then 2*n else 0

private theorem affine (items : List (FixedEnds widths)) (anchors : Fin items.length → Nat) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) (keep : Fin items.length → Bool) :
    value (weight items anchors) keep ≤ qs.sum+
      value (fun i => ((items.get i).capacity-1) / qs.get (i.cast (quotas_length items qs fits).symm)) keep := by
  let q := fun (i : Fin items.length) => qs.get (i.cast (quotas_length items qs fits).symm)
  let quotient := fun (i : Fin items.length) => ((items.get i).capacity-1) / q i
  have allQuotas : WeightedPosetCut.total q = qs.sum := by
    unfold WeightedPosetCut.total
    have eq : (List.finRange items.length).map q = qs := by
      apply List.ext_get
      · simp [quotas_length items qs fits]
      · simp [q,List.get_eq_getElem]
    rw [eq]
  rw [← allQuotas]
  unfold value
  rw [← WeightedPosetCut.totalAdd]
  unfold WeightedPosetCut.total
  have pointwise (i : Fin items.length) :
      WeightedPosetCut.mask (keep i) (weight items anchors i) ≤ q i+WeightedPosetCut.mask (keep i) (quotient i) := by
    cases hit : keep i
    · simp [WeightedPosetCut.mask,hit]
    · simp only [WeightedPosetCut.mask,hit,if_true,weight]
      split
      · exact QuotientRuns.square_support _ _ _ ‹_› (get_range items qs fits i).1
      · exact Nat.zero_le _
  induction List.finRange items.length with
  | nil => exact Nat.le_refl 0
  | cons i rest ih => exact Nat.add_le_add (pointwise i) ih

structure Prepared (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (anchors : Fin items.length → Nat) where
  checked : SharedQuota.valid seams items outer = true
  optimum : WeightedAntichain.Optimum (comparisons seams items) (weight items anchors)
  floor : Nat
  floor_exact : floor = value (weight items anchors) optimum.keep

/-- Prepare once. The conflict closure and flow do not depend on the future target or quotas. -/
def prepare (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (anchors : Fin items.length → Nat) : Option (Prepared seams items outer anchors) :=
  if checked : SharedQuota.valid seams items outer then
    let best := WeightedAntichain.maximize (comparisons seams items) (weight items anchors)
      (order seams items outer checked)
    some ⟨checked,best,value (weight items anchors) best.keep,rfl⟩
  else none

variable {seams : List (Seam widths)} {items : List (FixedEnds widths)} {outer : List (Port widths)}
  {anchors : Fin items.length → Nat}

theorem Prepared.floor_sound (p : Prepared seams items outer anchors) (layout : Layout widths)
    (qs : List Nat) (fits : Contains (SharedQuota.box items) qs) :
    p.floor ≤ qs.sum+SharedQuota.cost seams items outer qs := by
  rw [p.floor_exact]
  exact Nat.le_trans (affine items anchors qs fits p.optimum.keep)
    (Nat.add_le_add_left (lower seams layout items outer p.checked qs fits _
      ((select_common ..).mp p.optimum.compatible)) _)

theorem Prepared.floor_greatest (p : Prepared seams items outer anchors) (other : Fin items.length → Bool)
    (common : JointQuota.Common seams (select items other)) :
    value (weight items anchors) other ≤ p.floor := by
  rw [p.floor_exact]
  exact p.optimum.greatest other ((select_common ..).mpr common)

def Prepared.search (p : Prepared seams items outer anchors) (budget target : Nat) : JointQuota.Result :=
  if budget+target < p.floor then .jointCut
  else .searched (QuotaBoxSearch.solve (SharedQuota.cost seams items outer) budget target (SharedQuota.box items))

theorem Prepared.search_exact (p : Prepared seams items outer anchors) (layout : Layout widths) (budget target : Nat) :
    QuotaBoxSearch.Correct (SharedQuota.cost seams items outer) budget target (SharedQuota.box items)
      (p.search budget target).point := by
  unfold Prepared.search
  split
  · rename_i cut
    rintro ⟨qs,member,quota,width⟩
    have bound := p.floor_sound layout qs member
    omega
  · exact QuotaBoxSearch.solve_exact _ _ _ _ (SharedQuota.cost_monotone seams layout items outer p.checked)
      (SharedQuota.cost_stable seams layout items outer p.checked)

end CVLab.ThresholdSeamClosure.GroupBudget.PieceAntichain

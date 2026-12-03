import CVLab.ThresholdJointGap
import CVLab.ThresholdSharedQuota

namespace CVLab.ThresholdSeamClosure.GroupBudget.JointQuota

open EndpointSignatures
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Port Layout)
open QuotaBoxSearch (Contains)
open Fiber (Bounds)
open Projection (Range)

variable {m : Nat} {widths : Fin m → Nat}

def Common (seams : List (Seam widths)) (items : List (FixedEnds widths)) : Prop :=
  ∃ t : Thresholds widths, Legal seams t ∧ ∀ a ∈ items, a.piece.Has (t a.lane).val

private def restrict (bounds : Bounds widths) (s : FixedEnds widths) : Bounds widths :=
  Bounds.ofFn
    (fun i => if i = s.lane then max (bounds.lower i) s.piece.lo else bounds.lower i)
    (fun i => if i = s.lane then min (bounds.upper i) (s.piece.hi-1) else bounds.upper i)
    (fun i => by
      dsimp only
      split
      · exact Nat.le_trans (Nat.min_le_left ..) (bounds.bounded i)
      · exact bounds.bounded i)

private theorem restrict_exact (bounds : Bounds widths) (s : FixedEnds widths) (t : Thresholds widths) :
    (restrict bounds s).Contains t ↔ bounds.Contains t ∧ s.piece.Has (t s.lane).val := by
  have atLane :
      (restrict bounds s).lower s.lane ≤ (t s.lane).val ∧ (t s.lane).val ≤ (restrict bounds s).upper s.lane ↔
        (bounds.lower s.lane ≤ (t s.lane).val ∧ (t s.lane).val ≤ bounds.upper s.lane) ∧
          s.piece.Has (t s.lane).val := by
    simp only [restrict,Bounds.lower_ofFn,Bounds.upper_ofFn,if_true,Nat.max_le,Nat.le_min,Range.Has]
    have := s.left.2
    omega
  constructor
  · intro all
    have here := atLane.mp (all s.lane)
    refine ⟨fun i => ?_,here.2⟩
    by_cases same : i = s.lane
    · subst i
      exact here.1
    · simpa [restrict,same] using all i
  · rintro ⟨before,here⟩ i
    by_cases same : i = s.lane
    · subst i
      exact atLane.mpr ⟨before s.lane,here⟩
    · simpa [restrict,same] using before i

private theorem fold_exact (items : List (FixedEnds widths)) (bounds : Bounds widths) (t : Thresholds widths) :
    (items.foldl restrict bounds).Contains t ↔ bounds.Contains t ∧ ∀ a ∈ items, a.piece.Has (t a.lane).val := by
  induction items generalizing bounds with
  | nil => simp
  | cons a rest ih =>
    rw [List.foldl_cons,ih,restrict_exact]
    simp [and_assoc]

/-- One bounded closure decides simultaneous occupancy of all pieces, before quotas are chosen. -/
def complete (seams : List (Seam widths)) (items : List (FixedEnds widths)) : Option (Thresholds widths) :=
  Fiber.complete seams (items.foldl restrict (Bounds.unrestricted widths))

theorem complete_exact (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    (complete seams items).isSome = true ↔ Common seams items := by
  constructor
  · intro ready
    obtain ⟨t,found⟩ := Option.isSome_iff_exists.mp ready
    have ok := Fiber.complete_fits seams _ found
    exact ⟨t,ok.1,((fold_exact ..).mp ok.2).2⟩
  · rintro ⟨t,legal,inside⟩
    have free : (Bounds.unrestricted widths).Contains t := fun i => by
      simp [Bounds.unrestricted,Nat.le_of_lt_succ (t i).isLt]
    have fit : Fiber.Fits seams (items.foldl restrict (Bounds.unrestricted widths)) t :=
      ⟨legal,(fold_exact ..).mpr ⟨free,inside⟩⟩
    exact Option.isSome_iff_exists.mpr ⟨_,Fiber.complete_some seams _ fit⟩

theorem complete_fits (seams : List (Seam widths)) (items : List (FixedEnds widths)) {t : Thresholds widths}
    (found : complete seams items = some t) :
    Legal seams t ∧ ∀ a ∈ items, a.piece.Has (t a.lane).val := by
  have ok := Fiber.complete_fits seams _ found
  exact ⟨ok.1,((fold_exact ..).mp ok.2).2⟩

private theorem common_groups (seams : List (Seam widths)) (items : List (FixedEnds widths))
    (qs : List Nat) (common : Common seams items) : JointGap.Common seams (SharedQuota.groups items qs) := by
  obtain ⟨t,legal,inside⟩ := common
  refine ⟨t,legal,?_⟩
  induction items generalizing qs with
  | nil => simp [SharedQuota.groups]
  | cons a rest ih =>
    cases qs with
    | nil => simp [SharedQuota.groups]
    | cons q tail =>
      intro g found
      rcases List.mem_cons.mp found with rfl | later
      · exact inside a List.mem_cons_self
      · exact ih tail (fun b used => inside b (List.mem_cons_of_mem _ used)) g later

private theorem quotient_gaps (items : List (FixedEnds widths)) (qs : List Nat)
    (fits : Contains (SharedQuota.box items) qs) :
    (SharedQuota.groups items qs).map (fun a => (JointGap.widest a).gap) =
      QuotaBoxSearch.quotient (SharedQuota.box items) qs := by
  induction items generalizing qs with
  | nil => rfl
  | cons a rest ih =>
    cases qs with
    | nil => exact False.elim fits
    | cons q tail =>
      change (JointGap.widest (a.group q)).gap :: (SharedQuota.groups rest tail).map (fun g => (JointGap.widest g).gap) =
        (a.capacity-1)/q :: QuotaBoxSearch.quotient (SharedQuota.box rest) tail
      have exactGap : (JointGap.widest (a.group q)).gap+1 = gapSize (a.gaps q) a.capacity :=
        first_gap_max _ _ _ (a.gaps_pos q) (a.gaps_le q) a.left a.right
      rw [a.gaps_exact q fits.1 fits.2.1,gapSize_eq_div (Nat.zero_lt_of_lt fits.1) a.capacity_pos] at exactGap
      rw [Nat.add_right_cancel exactGap,ih tail fits.2.2]

theorem quotient_lower (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (checked : SharedQuota.valid seams items outer = true)
    (common : Common seams items) (qs : List Nat) (fits : Contains (SharedQuota.box items) qs) :
    (QuotaBoxSearch.quotient (SharedQuota.box items) qs).sum ≤ SharedQuota.cost seams items outer qs := by
  obtain ⟨legal,apart,outside⟩ := SharedQuota.safe_all seams layout items outer checked qs fits
  rw [← quotient_gaps items qs fits]
  exact JointGap.lower seams layout _ outer legal apart outside (common_groups seams items qs common)

def anchorsFit : List (FixedEnds widths) → List Nat → Bool
  | [],[] => true
  | a::rest,n::tail => decide (n*n ≤ a.capacity-1) && anchorsFit rest tail
  | _,_ => false

private theorem affine_lower (items : List (FixedEnds widths)) (anchors qs : List Nat)
    (accepted : anchorsFit items anchors = true) (fits : Contains (SharedQuota.box items) qs) :
    2*anchors.sum ≤ qs.sum+(QuotaBoxSearch.quotient (SharedQuota.box items) qs).sum := by
  induction items generalizing anchors qs with
  | nil =>
    cases anchors with
    | nil => exact Nat.zero_le _
    | cons _ _ => contradiction
  | cons a rest ih =>
    cases anchors with
    | nil => contradiction
    | cons n ns =>
      cases qs with
      | nil => exact False.elim fits
      | cons q tail =>
        obtain ⟨square,remainder⟩ := Bool.and_eq_true_iff.mp accepted
        have head := QuotientRuns.square_support (a.capacity-1) n q (of_decide_eq_true square)
          (Nat.zero_lt_of_lt fits.1)
        have body := ih ns tail remainder fits.2.2
        change 2*(n+ns.sum) ≤ q+tail.sum+((a.capacity-1)/q+(QuotaBoxSearch.quotient (SharedQuota.box rest) tail).sum)
        omega

/-- Compile a reusable lower bound from fixed endpoints, anchors and one joint witness. -/
def floor (seams : List (Seam widths)) (items : List (FixedEnds widths)) (anchors : List Nat) : Nat :=
  if anchorsFit items anchors && (complete seams items).isSome then 2*anchors.sum else 0

theorem floor_sound (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (anchors : List Nat)
    (checked : SharedQuota.valid seams items outer = true) (qs : List Nat) (fits : Contains (SharedQuota.box items) qs) :
    floor seams items anchors ≤ qs.sum+SharedQuota.cost seams items outer qs := by
  unfold floor
  split
  · rename_i ready
    obtain ⟨accepted,common⟩ := Bool.and_eq_true_iff.mp ready
    exact Nat.le_trans (affine_lower items anchors qs accepted fits) (Nat.add_le_add_left
      (quotient_lower seams layout items outer checked ((complete_exact seams items).mp common) qs fits) _)
  · exact Nat.zero_le _

inductive Result where
  | jointCut
  | searched (result : QuotaBoxSearch.Result)
  deriving Repr

def Result.point : Result → Option (List Nat)
  | .jointCut => none
  | .searched result => result.point

/-- A joint bound can reject an admitted target without a width call. -/
def search (seams : List (Seam widths)) (items : List (FixedEnds widths)) (outer : List (Port widths))
    (anchors : List Nat) (budget target : Nat) : Option Result :=
  if SharedQuota.valid seams items outer then
    if budget+target < floor seams items anchors then some .jointCut
    else some (.searched (QuotaBoxSearch.solve (SharedQuota.cost seams items outer) budget target (SharedQuota.box items)))
  else none

theorem search_exact (seams : List (Seam widths)) (layout : Layout widths)
    (items : List (FixedEnds widths)) (outer : List (Port widths)) (anchors : List Nat) (budget target : Nat) :
    match search seams items outer anchors budget target with
    | none => SharedQuota.valid seams items outer = false
    | some r => SharedQuota.valid seams items outer = true ∧
      QuotaBoxSearch.Correct (SharedQuota.cost seams items outer) budget target (SharedQuota.box items) r.point := by
  unfold search
  cases checked : SharedQuota.valid seams items outer
  · simp [checked]
  · simp only [checked,if_true]
    by_cases cut : budget+target < floor seams items anchors
    · simp only [if_pos cut]
      refine ⟨trivial,?_⟩
      rintro ⟨qs,member,quota,width⟩
      have floorLe := floor_sound seams layout items outer anchors checked qs member
      omega
    · simp only [if_neg cut]
      exact ⟨trivial,QuotaBoxSearch.solve_exact _ _ _ _ (SharedQuota.cost_monotone seams layout items outer checked)
        (SharedQuota.cost_stable seams layout items outer checked)⟩

end CVLab.ThresholdSeamClosure.GroupBudget.JointQuota

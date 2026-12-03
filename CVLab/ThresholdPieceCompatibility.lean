import CVLab.ThresholdJointQuota

namespace CVLab.ThresholdSeamClosure.GroupBudget.PieceCompatibility

open EndpointSignatures
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Port Layout)
open Projection (Range)

variable {m : Nat} {widths : Fin m → Nat}

private def cap (a : FixedEnds widths) (i : Fin m) : Nat :=
  if i = a.lane then a.piece.hi-1 else widths i

private theorem cap_bound (a : FixedEnds widths) (i : Fin m) : cap a i ≤ widths i := by
  unfold cap
  split
  · rename_i same
    rw [same]
    have := a.cap
    omega
  · exact Nat.le_refl _

private def ceiling (seams : List (Seam widths)) (a : FixedEnds widths) : Thresholds widths :=
  let closed := close seams (cap a)
  fun i => ⟨closed.get i,Nat.lt_succ_of_le
    (Nat.le_trans ((close_greatest seams (cap a)).1 i) (cap_bound a i))⟩

private theorem ceiling_legal (seams : List (Seam widths)) (a : FixedEnds widths) :
    Legal seams (ceiling seams a) :=
  (close_greatest seams (cap a)).2.1

private theorem ceiling_upper (seams : List (Seam widths)) (a : FixedEnds widths) :
    (ceiling seams a a.lane).val < a.piece.hi := by
  have le := (close_greatest seams (cap a)).1 a.lane
  simp only [cap,if_true] at le
  have positive := a.left.2
  change (ceiling seams a a.lane).val ≤ a.piece.hi-1 at le
  omega

private theorem below_ceiling (seams : List (Seam widths)) (a : FixedEnds widths) (t : Thresholds widths)
    (legal : Legal seams t) (upper : (t a.lane).val < a.piece.hi) (i : Fin m) :
    (t i).val ≤ (ceiling seams a i).val := by
  apply (close_greatest seams (cap a)).2.2 _ _ legal i
  intro j
  by_cases same : j = a.lane
  · subst j
    simpa [cap] using Nat.le_sub_one_of_lt upper
  · simpa [cap,same] using Nat.le_of_lt_succ (t j).isLt

def Allows (seams : List (Seam widths)) (capItem lowerItem : FixedEnds widths) : Prop :=
  lowerItem.piece.lo ≤ (ceiling seams capItem lowerItem.lane).val

private def meet (a b : Thresholds widths) : Thresholds widths :=
  fun i => ⟨min (a i).val (b i).val,Nat.lt_of_le_of_lt (Nat.min_le_left ..) (a i).isLt⟩

private theorem legal_meet (seams : List (Seam widths)) {a b : Thresholds widths}
    (legalA : Legal seams a) (legalB : Legal seams b) : Legal seams (meet a b) := by
  intro e used on
  change min (a e.src).val (b e.src).val ≤ e.trigger.val at on
  change min (a e.dst).val (b e.dst).val ≤ e.target.val
  by_cases order : (a e.src).val ≤ (b e.src).val
  · rw [Nat.min_eq_left order] at on
    exact Nat.le_trans (Nat.min_le_left ..) (legalA e used on)
  · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge order))] at on
    exact Nat.le_trans (Nat.min_le_right ..) (legalB e used on)

private def merged (seams : List (Seam widths)) : List (FixedEnds widths) → Thresholds widths
  | [] => tops widths
  | a::rest => meet (ceiling seams a) (merged seams rest)

private theorem merged_legal (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    Legal seams (merged seams items) := by
  induction items with
  | nil => exact tops_legal seams
  | cons a rest ih => exact legal_meet seams (ceiling_legal seams a) ih

private theorem merged_upper (seams : List (Seam widths)) (items : List (FixedEnds widths))
    (a : FixedEnds widths) (used : a ∈ items) :
    (merged seams items a.lane).val < a.piece.hi := by
  induction items with
  | nil => contradiction
  | cons b rest ih =>
    rcases List.mem_cons.mp used with rfl | inner
    · exact Nat.lt_of_le_of_lt (Nat.min_le_left ..) (ceiling_upper seams a)
    · exact Nat.lt_of_le_of_lt (Nat.min_le_right ..) (ih inner)

private theorem merged_lower (seams : List (Seam widths)) (items : List (FixedEnds widths))
    (b : FixedEnds widths) (allowed : ∀ a ∈ items, Allows seams a b) :
    b.piece.lo ≤ (merged seams items b.lane).val := by
  induction items with
  | nil =>
    change b.piece.lo ≤ widths b.lane
    have low := b.left.1
    have high := b.left.2
    have cap := b.cap
    omega
  | cons a rest ih =>
    exact Nat.le_min.mpr ⟨allowed a List.mem_cons_self,ih (fun c inTail => allowed c (List.mem_cons_of_mem _ inTail))⟩

theorem common_iff_allows (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    JointQuota.Common seams items ↔ ∀ a ∈ items, ∀ b ∈ items, Allows seams a b := by
  constructor
  · rintro ⟨t,legal,inside⟩ a usedA b usedB
    exact Nat.le_trans (inside b usedB).1 (below_ceiling seams a t legal (inside a usedA).2 b.lane)
  · intro all
    exact ⟨merged seams items,merged_legal seams items,fun b used =>
      ⟨merged_lower seams items b (fun a here => all a here b used),merged_upper seams items b used⟩⟩

/-- Simultaneous occupancy is determined by subfamilies of size at most two.
    Testing a piece against itself keeps the criterion valid before checking individual support. -/
theorem common_iff_pairs (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    JointQuota.Common seams items ↔ ∀ a ∈ items, ∀ b ∈ items, JointQuota.Common seams [a,b] := by
  constructor
  · rintro ⟨t,legal,inside⟩ a ha b hb
    refine ⟨t,legal,?_⟩
    intro c used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with equal | equal
    · rw [equal]
      exact inside a ha
    · rw [equal]
      exact inside b hb
  · intro pairs
    apply (common_iff_allows seams items).mpr
    intro a ha b hb
    exact (common_iff_allows seams [a,b]).mp (pairs a ha b hb) a (by simp) b (by simp)

/-- The upper constraint of one piece forces the other threshold strictly below its piece. -/
def Before (seams : List (Seam widths)) (a b : FixedEnds widths) : Prop :=
  (ceiling seams a b.lane).val < b.piece.lo

/-- Cache each one-piece closure, then compare lower endpoints by index. -/
def comparisons (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    Fin items.length → Fin items.length → Bool :=
  let pieces : Vector (FixedEnds widths) items.length := ⟨items.toArray,List.size_toArray⟩
  let ceilings := pieces.map (ceiling seams)
  fun i j =>
    let b := pieces.get j
    decide (((ceilings.get i) b.lane).val < b.piece.lo)

theorem comparisons_exact (seams : List (Seam widths)) (items : List (FixedEnds widths))
    (i j : Fin items.length) :
    comparisons seams items i j = true ↔ Before seams (items.get i) (items.get j) := by
  simp [comparisons,Before,Vector.get,List.get_eq_getElem]

theorem before_trans (seams : List (Seam widths)) {a b c : FixedEnds widths}
    (ab : Before seams a b) (bc : Before seams b c) : Before seams a c := by
  have upperB : (ceiling seams a b.lane).val < b.piece.hi := by
    have lo := b.left.1
    have hi := b.left.2
    unfold Before at ab
    omega
  exact Nat.lt_of_le_of_lt
    (below_ceiling seams b (ceiling seams a) (ceiling_legal seams a) upperB c.lane) bc

theorem before_irrefl (seams : List (Seam widths)) (a : FixedEnds widths)
    (supported : a.piece ∈ EndpointSignatures.supported seams [] a.lane) : ¬ Before seams a a := by
  have inPiece : a.piece.Has a.first := ⟨a.left.1,Nat.lt_of_succ_lt a.left.2⟩
  obtain ⟨t,legal,equal⟩ := (supported_exact seams [] a.lane a.first).mp ⟨a.piece,supported,inPiece⟩
  rw [← equal] at inPiece
  exact Nat.not_lt_of_ge (Nat.le_trans inPiece.1 (below_ceiling seams a t legal inPiece.2 a.lane))

theorem common_iff_antichain (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    JointQuota.Common seams items ↔ ∀ a ∈ items, ∀ b ∈ items, ¬ Before seams a b := by
  rw [common_iff_allows]
  simp only [Allows,Before,Nat.not_lt]

/-- Report the upper and lower endpoint constraints of a contradictory pair. -/
def conflict (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    Option (FixedEnds widths × FixedEnds widths) :=
  items.findSome? fun a =>
    let highest := ceiling seams a
    (items.find? fun b => (highest b.lane).val < b.piece.lo).map (a,·)

theorem conflict_none (seams : List (Seam widths)) (items : List (FixedEnds widths)) :
    conflict seams items = none ↔ JointQuota.Common seams items := by
  rw [common_iff_allows,conflict,List.findSome?_eq_none_iff]
  simp only [Option.map_eq_none',List.find?_eq_none,decide_eq_true_eq,Nat.not_lt,Allows]

theorem conflict_sound (seams : List (Seam widths)) (items : List (FixedEnds widths))
    {a b : FixedEnds widths} (found : conflict seams items = some (a,b)) :
    a ∈ items ∧ b ∈ items ∧ ¬ JointQuota.Common seams [a,b] := by
  obtain ⟨top,used,hit⟩ := List.exists_of_findSome?_eq_some found
  obtain ⟨bot,hbot,equal⟩ := Option.map_eq_some'.mp hit
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj equal
  refine ⟨used,List.mem_of_find?_eq_some hbot,fun both => ?_⟩
  have below := (common_iff_allows seams [top,bot]).mp both top (by simp) bot (by simp)
  have conflict : (ceiling seams top bot.lane).val < bot.piece.lo :=
    of_decide_eq_true (List.find?_some (p := fun (c : FixedEnds widths) =>
      decide ((ceiling seams top c.lane).val < c.piece.lo)) hbot)
  unfold Allows at below
  exact Nat.not_lt_of_ge below conflict

/-- The remaining groups can stay in the problem as ordinary outside reads. -/
theorem lower_subfamily (seams : List (Seam widths)) (layout : Layout widths)
    (items selected rest : List (Group widths)) (outer : List (Port widths))
    (split : List.Perm (selected++rest) items) (safe : QuotaNormalize.Safe seams items outer)
    (common : JointGap.Common seams selected) :
    (selected.map (fun a => (JointGap.widest a).gap)).sum ≤ compressedWidth seams items outer := by
  have all := safe.perm split.symm
  obtain ⟨apart,_,between⟩ := List.pairwise_append.mp all.2.1
  have admittedSelected : admitted seams selected := fun a used => all.1 a (List.mem_append_left _ used)
  let extra := rest.flatMap Group.markers ++ outer
  have outsideSelected : separatedFrom selected extra := by
    intro a used p listed
    rcases List.mem_append.mp listed with viaGroup | external
    · obtain ⟨b,hb,atB⟩ := List.mem_flatMap.mp viaGroup
      exact a.outside_markers b (between a used b hb) p atB
    · exact all.2.2 a (List.mem_append_left _ used) p external
  have bound := JointGap.lower seams layout selected extra admittedSelected apart outsideSelected common
  rw [compressedWidth_exact seams layout selected extra admittedSelected apart outsideSelected] at bound
  have equal := QuotaNormalize.score_perm seams layout outer all split
  rw [← equal,compressedWidth_exact seams layout _ outer all.1 all.2.1 all.2.2,List.flatMap_append,List.append_assoc]
  exact bound

end CVLab.ThresholdSeamClosure.GroupBudget.PieceCompatibility

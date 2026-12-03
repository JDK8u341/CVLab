import CVLab.ThresholdSingleProbeProfile

namespace CVLab.ThresholdSeamClosure.TwoProbe

open EndpointSignatures
open Fiber (Geometry Plan Matches)
open Projection (Range)
open SingleProbe (probePlan interiorPort planExtrema smallest_above largest_below)
open IndependentChainConditionalBudget (Port)
open IndependentGliderQueries (Thresholds)
open MarkerInterface (Name)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

theorem matches_pair (p q : Port widths) (a b : Bool) (t : Thresholds widths) :
    Matches [(p,a),(q,b)] t ↔ SingleProbe.bit t p = a ∧ SingleProbe.bit t q = b := by
  simp [Matches,SingleProbe.bit]

theorem observed_order (lane : Fin m) (x y : Fin (widths lane)) (within : x.val ≤ y.val)
    (t : Thresholds widths) : SingleProbe.bit t ⟨lane,x⟩ = true → SingleProbe.bit t ⟨lane,y⟩ = true :=
  fun read => decide_eq_true (Nat.le_trans (of_decide_eq_true read) within)

private theorem mixed_exists (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) :
    let p := interiorPort lane r valid x left
    let q := interiorPort lane r valid y right
    ∃ plan, g.compile [(p,false),(q,true)] = some plan := by
  let p := interiorPort lane r valid x left
  let q := interiorPort lane r valid y right
  let t := (probePlan g p false).ends.least
  apply Option.isSome_iff_exists.mp
  rw [g.compile_some]
  have first := (planExtrema g p false).1
  have second : SingleProbe.bit t q = true := by
    apply decide_eq_true
    change (t lane).val ≤ y
    rw [show (t lane).val = x+1 from smallest_above g lane valid left]
    exact order
  exact ⟨t,first.1,(matches_pair ..).mpr ⟨first.2,second⟩⟩

/-- The remaining key for the unique mixed answer of two probes in the same interval. -/
def mixedPlan (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) : Plan seams :=
  (g.compile [(interiorPort lane r valid x left,false),(interiorPort lane r valid y right,true)]).get
    (Option.isSome_iff_exists.mpr (mixed_exists g lane valid left right order))

theorem mixedPlan_eq (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) :
    g.compile [(interiorPort lane r valid x left,false),(interiorPort lane r valid y right,true)] =
      some (mixedPlan g lane valid left right order) :=
  Option.eq_some_iff_get_eq.mpr ⟨_,rfl⟩

theorem mixed_extrema (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) :
    let p := interiorPort lane r valid x left
    let q := interiorPort lane r valid y right
    let ends := (mixedPlan g lane valid left right order).ends
    ends.least = (probePlan g p false).ends.least ∧ ends.greatest = (probePlan g q true).ends.greatest := by
  let p := interiorPort lane r valid x left
  let q := interiorPort lane r valid y right
  let lo := (probePlan g p false).ends.least
  let hi := (probePlan g q true).ends.greatest
  let ends := (mixedPlan g lane valid left right order).ends
  have low := planExtrema g p false
  have high := planExtrema g q true
  have ready := (g.compile_exact [(p,false),(q,true)] (mixedPlan_eq g lane valid left right order)).1
  obtain ⟨minGood,maxGood,between⟩ := Fiber.prepare_exact _ _ ready
  have loRead : SingleProbe.bit lo q = true := by
    apply decide_eq_true
    change (lo lane).val ≤ y
    rw [show (lo lane).val = x+1 from smallest_above g lane valid left]
    exact order
  have hiRead : SingleProbe.bit hi p = false := by
    apply decide_eq_false
    change ¬ (hi lane).val ≤ x
    rw [show (hi lane).val = y from largest_below g lane valid right]
    exact Nat.not_le_of_lt order
  constructor
  · funext i
    apply Fin.ext
    exact Nat.le_antisymm
      (between lo low.1.1 ((matches_pair ..).mpr ⟨low.1.2,loRead⟩) i).1
      (low.2.2 ends.least minGood.1 ((matches_pair ..).mp minGood.2).1 i).1
  · funext i
    apply Fin.ext
    exact Nat.le_antisymm
      (high.2.2 ends.greatest maxGood.1 ((matches_pair ..).mp maxGood.2).2 i).2
      (between hi high.2.1.1 ((matches_pair ..).mpr ⟨hiRead,high.2.1.2⟩) i).2

def outside (lane : Fin m) (ends : Fiber.Extrema widths) (a : Name m) : Bool :=
  decide (a.1 ≠ lane) && Fiber.free ends a

theorem count_within_split (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (observations : List (Fiber.Observation widths))
    {plan : Plan seams} (compiled : g.compile observations = some plan)
    (lo : (plan.ends.least lane).val = x+1) (hi : (plan.ends.greatest lane).val = y) :
    Fiber.count plan.runs =
      ((classPool seams []).filter (outside lane plan.ends)).length + (y-(x+1)) := by
  have same (name : Name m) : Fiber.free plan.ends name =
      (outside lane plan.ends name || SingleProbe.inRun lane (x+1) y name) := by
    by_cases atLane : name.1 = lane
    · unfold outside SingleProbe.inRun Fiber.free
      rw [atLane,lo,hi]
      simp
    · simp [outside,SingleProbe.inRun,atLane]
  have apart (name : Name m) : (outside lane plan.ends name && SingleProbe.inRun lane (x+1) y name) = false := by
    by_cases atLane : name.1 = lane <;> simp [outside,SingleProbe.inRun,atLane]
  rw [← Fiber.length_expand,(g.compile_exact observations compiled).2.1,
    SingleProbe.split_filter _ _ _ _ same apart,
    SingleProbe.span_count seams lane valid (x+1) y (Nat.le_trans left.1 (Nat.le_succ _)) (Nat.lt_of_succ_lt right.2)]

private theorem mixed_count_split (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) :
    let plan := mixedPlan g lane valid left right order
    Fiber.count plan.runs =
      ((classPool seams []).filter (outside lane plan.ends)).length + (y-(x+1)) := by
  let p := interiorPort lane r valid x left
  let q := interiorPort lane r valid y right
  let plan := mixedPlan g lane valid left right order
  have ⟨low,high⟩ := mixed_extrema g lane valid left right order
  change Fiber.count plan.runs = _
  exact count_within_split g lane valid left right [(p,false),(q,true)] (mixedPlan_eq g lane valid left right order)
    (by rw [show plan.ends.least = _ from low,smallest_above])
    (by rw [show plan.ends.greatest = _ from high,largest_below])

/-- The mixed branch pays one read for each marker strictly between the probes, plus a fixed cost. -/
theorem mixed_count (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {a x y : Nat} (first : EndpointSignatures.Range.Internal r a)
    (next : EndpointSignatures.Range.Internal r (a+1)) (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) :
    Fiber.count (mixedPlan g lane valid left right order).runs =
      Fiber.count (mixedPlan g lane valid first next (Nat.lt_succ_self _)).runs + (y-x-1) := by
  let base := mixedPlan g lane valid first next (Nat.lt_succ_self _)
  let plan := mixedPlan g lane valid left right order
  have ⟨loBase,hiBase⟩ := mixed_extrema g lane valid first next (Nat.lt_succ_self _)
  have ⟨lo,hi⟩ := mixed_extrema g lane valid left right order
  have fixed (name : Name m) : outside lane plan.ends name = outside lane base.ends name := by
    by_cases atLane : name.1 = lane
    · simp [outside,atLane]
    · unfold outside Fiber.free
      rw [lo,hi,loBase,hiBase,SingleProbe.false_other_equal g lane name.1 atLane valid left first,
        SingleProbe.true_other_equal g lane name.1 atLane valid right next]
  rw [mixed_count_split g lane valid left right order,mixed_count_split g lane valid first next (Nat.lt_succ_self _)]
  change ((classPool seams []).filter (outside lane plan.ends)).length + (y-(x+1)) =
    ((classPool seams []).filter (outside lane base.ends)).length + (a+1-(a+1)) + (y-x-1)
  simp only [funext fixed,Nat.sub_self,Nat.add_zero,Nat.sub_sub]

end CVLab.ThresholdSeamClosure.TwoProbe

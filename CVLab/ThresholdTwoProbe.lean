import CVLab.ThresholdTwoProbeProfile
import CVLab.ThresholdFiberReplay

namespace CVLab.ThresholdSeamClosure.TwoProbe

def score (yes no middle x y : Nat) : Nat :=
  max (max (yes+x) (no-y)) (middle+(y-x-1))

def minimum (yes no middle span : Nat) : Nat :=
  max (max yes middle) (max (no-span) ((yes+no+middle+1)/3))

def lastOffset (no budget : Nat) : Nat := max 1 (no-budget)
def firstOffset (no middle budget : Nat) : Nat := lastOffset no budget - 1 - (budget-middle)

theorem budget_exact (yes no middle span budget : Nat) (room : 0 < span) :
    (∃ x y : Nat, x < y ∧ y ≤ span ∧ score yes no middle x y ≤ budget) ↔
      minimum yes no middle span ≤ budget := by
  unfold minimum
  simp only [Nat.max_le]
  constructor
  · rintro ⟨x,y,ordered,within,small⟩
    simp only [score,Nat.max_le] at small
    obtain ⟨⟨left,right⟩,gap⟩ := small
    exact ⟨⟨by omega,by omega⟩,by omega,by omega⟩
  · rintro ⟨⟨left,gap⟩,right,total⟩
    let y := lastOffset no budget
    let x := firstOffset no middle budget
    have parts : y = max 1 (no-budget) := rfl
    have start : x = y-1-(budget-middle) := rfl
    have below : y ≤ span := Nat.max_le.mpr ⟨room,by omega⟩
    have fit : y ≤ budget-yes+(budget-middle)+1 := Nat.max_le.mpr ⟨by omega,by omega⟩
    have pos : 1 ≤ y := Nat.le_max_left ..
    have response : no-budget ≤ y := Nat.le_max_right ..
    exact ⟨x,y,by omega,below,Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,by omega⟩⟩

theorem offsets_optimal (yes no middle span : Nat) (room : 0 < span) :
    let b := minimum yes no middle span
    let x := firstOffset no middle b
    let y := lastOffset no b
    x < y ∧ y ≤ span ∧ score yes no middle x y = b := by
  dsimp only
  let budget := minimum yes no middle span
  let y := lastOffset no budget
  let x := firstOffset no middle budget
  have conditions : (yes ≤ budget ∧ middle ≤ budget) ∧ no-span ≤ budget ∧
      (yes+no+middle+1)/3 ≤ budget := by
    dsimp only [budget,minimum]
    exact (by simp only [← Nat.max_le]; exact Nat.le_refl _)
  obtain ⟨⟨left,gap⟩,right,total⟩ := conditions
  have pos : 1 ≤ y := Nat.le_max_left ..
  have response : no-budget ≤ y := Nat.le_max_right ..
  have below : y ≤ span := Nat.max_le.mpr ⟨room,by omega⟩
  have fit : y ≤ budget-yes+(budget-middle)+1 := Nat.max_le.mpr ⟨by omega,by omega⟩
  have start : x = y-1-(budget-middle) := rfl
  have ordered : x < y := by omega
  have small : score yes no middle x y ≤ budget :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,by omega⟩
  exact ⟨ordered,below,Nat.le_antisymm small
    ((budget_exact yes no middle span _ room).mp ⟨x,y,ordered,below,Nat.le_refl _⟩)⟩

open EndpointSignatures
open Fiber (Geometry)
open Projection (Range)
open SingleProbe (cost probePlan interiorPort)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

def worst (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) : Nat :=
  let p := interiorPort lane r valid x left
  let q := interiorPort lane r valid y right
  max (max (cost g p true) (cost g q false)) (Fiber.count (mixedPlan g lane valid left right order).runs)

private theorem compile_true (g : Geometry seams) (lane : Fin m) (x y : Fin (widths lane)) (order : x.val < y.val) :
    g.compile [(⟨lane,x⟩,true),(⟨lane,y⟩,true)] = some (probePlan g ⟨lane,x⟩ true) := by
  rw [← SingleProbe.probePlan_eq]
  apply g.compile_congr
  intro t _
  rw [matches_pair,SingleProbe.matches_one]
  exact ⟨And.left,fun on => ⟨on,observed_order lane x y (Nat.le_of_lt order) t on⟩⟩

private theorem compile_false (g : Geometry seams) (lane : Fin m) (x y : Fin (widths lane)) (order : x.val < y.val) :
    g.compile [(⟨lane,x⟩,false),(⟨lane,y⟩,false)] = some (probePlan g ⟨lane,y⟩ false) := by
  rw [← SingleProbe.probePlan_eq]
  apply g.compile_congr
  intro t _
  rw [matches_pair,SingleProbe.matches_one]
  exact ⟨And.right,fun off => ⟨Bool.eq_false_iff.mpr (fun on =>
    Bool.noConfusion (off.symm.trans (observed_order lane x y (Nat.le_of_lt order) t on))),off⟩⟩

/-- The only legal answers are both true, both false and the increasing mixed answer. -/
theorem worst_eq_width (g : Geometry seams) (layout : Layout widths) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) (i j : Fin layout.size)
    (atI : layout.port i = interiorPort lane r valid x left) (atJ : layout.port j = interiorPort lane r valid y right) :
    worst g lane valid left right order = width seams [layout.port i,layout.port j] := by
  let p := interiorPort lane r valid x left
  let q := interiorPort lane r valid y right
  let middle := mixedPlan g lane valid left right order
  let expected := width seams [p,q]
  rw [atI,atJ]
  change worst g lane valid left right order = expected
  have seen (t : Thresholds widths) (k : Fin layout.size) :
      layout.values t k = SingleProbe.bit t (layout.port k) := rfl
  have bounded (b : Nat) : expected ≤ b ↔
      ∀ t : Thresholds widths, Legal seams t → ∀ plan : Fiber.Plan seams,
        g.compile [(p,SingleProbe.bit t p),(q,SingleProbe.bit t q)] = some plan → Fiber.count plan.runs ≤ b := by
    simpa only [expected,p,q,List.map_cons,List.map_nil,seen,atI,atJ] using g.width_le_iff_counts layout [i,j] b
  have yes := compile_true g lane p.2 q.2 order
  have no := compile_false g lane p.2 q.2 order
  have mid := mixedPlan_eq g lane valid left right order
  apply Nat.le_antisymm
  · unfold worst
    apply Nat.max_le.mpr
    have bound := (bounded expected).mp (Nat.le_refl expected)
    refine ⟨Nat.max_le.mpr ⟨?_,?_⟩,?_⟩
    · exact bound (zeros widths) (zeros_legal seams) _ (by
        have pu : SingleProbe.bit (zeros widths) p = true := decide_eq_true (Nat.zero_le _)
        have qu : SingleProbe.bit (zeros widths) q = true := decide_eq_true (Nat.zero_le _)
        rw [pu,qu]
        exact yes)
    · exact bound (tops widths) (tops_legal seams) _ (by
        have pu : SingleProbe.bit (tops widths) p = false := decide_eq_false (Nat.not_le_of_lt p.2.isLt)
        have qu : SingleProbe.bit (tops widths) q = false := decide_eq_false (Nat.not_le_of_lt q.2.isLt)
        rw [pu,qu]
        exact no)
    · have output := (g.compile_exact [(p,false),(q,true)] mid).1
      have fit := (Fiber.prepare_exact _ _ output).1
      have reads := (matches_pair ..).mp fit.2
      exact bound middle.ends.least fit.1 _ (by
        change g.compile [(p,SingleProbe.bit middle.ends.least p),(q,SingleProbe.bit middle.ends.least q)] = _
        rw [reads.1,reads.2]
        exact mid)
  · apply (bounded (worst g lane valid left right order)).mpr
    intro t _ plan compiled
    change g.compile [(p,SingleProbe.bit t p),(q,SingleProbe.bit t q)] = some plan at compiled
    cases pBit : SingleProbe.bit t p <;> cases qBit : SingleProbe.bit t q <;>
      rw [pBit,qBit] at compiled
    · rw [← Option.some.inj (no.symm.trans compiled)]
      exact Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
    · rw [← Option.some.inj (mid.symm.trans compiled)]
      exact Nat.le_max_right ..
    · exact False.elim (Bool.noConfusion (qBit.symm.trans (observed_order lane p.2 q.2 (Nat.le_of_lt order) t pBit)))
    · rw [← Option.some.inj (yes.symm.trans compiled)]
      exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)

private def firstInside {r : Range} (room : r.lo+2 < r.hi) : EndpointSignatures.Range.Internal r r.lo :=
  ⟨Nat.le_refl _,Nat.lt_trans (Nat.lt_succ_self _) room⟩

private def nextInside {r : Range} (room : r.lo+2 < r.hi) : EndpointSignatures.Range.Internal r (r.lo+1) :=
  ⟨Nat.le_succ _,room⟩

def baseline (g : Geometry seams) (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (room : r.lo+2 < r.hi) : Nat × Nat × Nat :=
  let p := interiorPort lane r valid r.lo (firstInside room)
  let mid := mixedPlan g lane valid (firstInside room) (nextInside room) (Nat.lt_succ_self _)
  (cost g p true,cost g p false,Fiber.count mid.runs)

theorem worst_score (g : Geometry seams) (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (room : r.lo+2 < r.hi) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x < y) :
    let (yes,no,middle) := baseline g lane r valid room
    worst g lane valid left right order = score yes no middle (x-r.lo) (y-r.lo) := by
  simp only [baseline,score,worst]
  rw [SingleProbe.true_cost_difference g lane valid (firstInside room) left left.1,
    mixed_count g lane valid (firstInside room) (nextInside room) left right order,
    SingleProbe.false_cost_difference g lane valid (firstInside room) right right.1,
    Nat.add_sub_cancel]
  have lower := left.1
  congr 2
  omega

/-- Choose the optimal pair inside one feasible interior and return its exact budget. -/
def bestWithin (g : Geometry seams) (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (room : r.lo+2 < r.hi) : Nat × Nat × Nat :=
  let (yes,no,middle) := baseline g lane r valid room
  let budget := minimum yes no middle (r.hi-2-r.lo)
  (r.lo + firstOffset no middle budget,r.lo + lastOffset no budget,budget)

set_option maxHeartbeats 600000 in
theorem bestWithin_exact (g : Geometry seams) (lane : Fin m) (r : Range) (valid : r ∈ supported seams [] lane)
    (room : r.lo+2 < r.hi) :
    let (x,y,b) := bestWithin g lane r valid room
    ∃ (left : EndpointSignatures.Range.Internal r x) (right : EndpointSignatures.Range.Internal r y) (order : x < y),
      worst g lane valid left right order = b ∧
        ∀ (u v : Nat) (atU : EndpointSignatures.Range.Internal r u) (atV : EndpointSignatures.Range.Internal r v)
          (ordered : u < v), b ≤ worst g lane valid atU atV ordered := by
  let data := baseline g lane r valid room
  let yes := data.1
  let no := data.2.1
  let middle := data.2.2
  let s := r.hi-2-r.lo
  have room' : 0 < s := by dsimp [s]; omega
  let b := minimum yes no middle s
  let a := firstOffset no middle b
  let z := lastOffset no b
  have both : a < z ∧ z ≤ s ∧ score yes no middle a z = b := offsets_optimal yes no middle s room'
  obtain ⟨ordered,within,computed⟩ := both
  have smallA : a ≤ s := Nat.le_trans (Nat.le_of_lt ordered) within
  have left : EndpointSignatures.Range.Internal r (r.lo+a) := ⟨Nat.le_add_right ..,by omega⟩
  have right : EndpointSignatures.Range.Internal r (r.lo+z) := ⟨Nat.le_add_right ..,by omega⟩
  have bestOrder : r.lo+a < r.lo+z := Nat.add_lt_add_left ordered _
  refine ⟨left,right,bestOrder,?_,?_⟩
  · have value : worst g lane valid left right bestOrder =
        score yes no middle (r.lo+a-r.lo) (r.lo+z-r.lo) := worst_score g lane r valid room left right bestOrder
    rw [value,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
    exact computed
  · intro u v atU atV sorted
    have value : worst g lane valid atU atV sorted = score yes no middle (u-r.lo) (v-r.lo) :=
      worst_score g lane r valid room atU atV sorted
    rw [value]
    apply (budget_exact yes no middle s _ room').mp
    obtain ⟨ulo,_⟩ := atU
    obtain ⟨_,vhi⟩ := atV
    exact ⟨u-r.lo,v-r.lo,by omega,by omega,Nat.le_refl _⟩

end CVLab.ThresholdSeamClosure.TwoProbe

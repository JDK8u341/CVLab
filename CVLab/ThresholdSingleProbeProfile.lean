import CVLab.ThresholdFiberReplay

namespace CVLab.ThresholdSeamClosure.SingleProbe

open EndpointSignatures
open Fiber (Geometry Plan Extrema Matches Observation)
open Projection (Range)
open IndependentChainConditionalBudget (Port Layout)
open IndependentGliderQueries (Thresholds)
open MarkerInterface (Name)
open HighLifeRowBlocks.Clause

variable {m : Nat} {widths : Fin m → Nat} {seams : List (Seam widths)}

def bit (t : Thresholds widths) (p : Port widths) : Bool := MarkerInterface.bit t (portName p)

theorem matches_one (p : Port widths) (answer : Bool) (t : Thresholds widths) :
    Matches [(p,answer)] t ↔ bit t p = answer := by
  simp [Matches,bit]

theorem probePlan_exists (g : Geometry seams) (p : Port widths) (answer : Bool) :
    ∃ plan, g.compile [(p,answer)] = some plan := by
  apply Option.isSome_iff_exists.mp
  rw [g.compile_some]
  cases answer with
  | false =>
    exact ⟨tops widths,tops_legal seams,(matches_one ..).mpr (decide_eq_false (Nat.not_le_of_lt p.2.isLt))⟩
  | true =>
    exact ⟨zeros widths,zeros_legal seams,(matches_one ..).mpr (decide_eq_true (Nat.zero_le _))⟩

def probePlan (g : Geometry seams) (p : Port widths) (answer : Bool) : Plan seams :=
  (g.compile [(p,answer)]).get (Option.isSome_iff_exists.mpr (probePlan_exists g p answer))

theorem probePlan_eq (g : Geometry seams) (p : Port widths) (answer : Bool) :
    g.compile [(p,answer)] = some (probePlan g p answer) := Option.eq_some_iff_get_eq.mpr ⟨_,rfl⟩

def cost (g : Geometry seams) (p : Port widths) (answer : Bool) : Nat :=
  Fiber.count (probePlan g p answer).runs

def worst (g : Geometry seams) (p : Port widths) : Nat :=
  max (cost g p true) (cost g p false)

theorem planExtrema (g : Geometry seams) (p : Port widths) (answer : Bool) :
    let ends := (probePlan g p answer).ends
    (Legal seams ends.least ∧ bit ends.least p = answer) ∧
      (Legal seams ends.greatest ∧ bit ends.greatest p = answer) ∧
      ∀ t, Legal seams t → bit t p = answer →
        ∀ i, (ends.least i).val ≤ (t i).val ∧ (t i).val ≤ (ends.greatest i).val := by
  have prep := (g.compile_exact [(p,answer)] (probePlan_eq g p answer)).1
  simpa only [matches_one] using Fiber.prepare_exact seams [(p,answer)] prep

private theorem least_true (g : Geometry seams) (p : Port widths) :
    (probePlan g p true).ends.least = zeros widths := by
  funext i
  apply Fin.ext
  exact Nat.eq_zero_of_le_zero ((planExtrema g p true).2.2 _ (zeros_legal seams) (decide_eq_true (Nat.zero_le _)) i).1

private theorem greatest_false (g : Geometry seams) (p : Port widths) :
    (probePlan g p false).ends.greatest = tops widths := by
  funext i
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_lt_succ ((probePlan g p false).ends.greatest i).isLt)
    ((planExtrema g p false).2.2 _ (tops_legal seams) (decide_eq_false (Nat.not_le_of_lt p.2.isLt)) i).2

def interiorPort (lane : Fin m) (r : Range) (inside : r ∈ supported seams [] lane)
    (x : Nat) (member : EndpointSignatures.Range.Internal r x) : Port widths :=
  ⟨lane,⟨x,by
    have hi := (supported_range seams [] inside).2
    have before := member.2
    omega⟩⟩

private theorem interior_threshold (seams : List (Seam widths)) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x : Nat} (inside : EndpointSignatures.Range.Internal r x) :
    ∃ t, Legal seams t ∧ (t lane).val = x := by
  exact (supported_exact seams [] lane x).mp ⟨r,valid,inside.1,Nat.lt_of_succ_lt inside.2⟩

theorem smallest_above (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x : Nat} (inside : EndpointSignatures.Range.Internal r x) :
    ((probePlan g (interiorPort lane r valid x inside) false).ends.least lane).val = x+1 := by
  let p := interiorPort lane r valid x inside
  let ends := (probePlan g p false).ends
  have e := planExtrema g p false
  have lower : x+1 ≤ (ends.least lane).val := Nat.lt_of_not_ge (of_decide_eq_false e.1.2)
  obtain ⟨t,legal,same⟩ := (supported_exact seams [] lane (x+1)).mp
    ⟨r,valid,Nat.le_trans inside.1 (Nat.le_succ _),inside.2⟩
  have read : bit t p = false := decide_eq_false (by
    change ¬(t lane).val ≤ x
    rw [same]
    exact Nat.not_succ_le_self _)
  exact Nat.le_antisymm (same ▸ (e.2.2 t legal read lane).1) lower

theorem largest_below (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x : Nat} (inside : EndpointSignatures.Range.Internal r x) :
    ((probePlan g (interiorPort lane r valid x inside) true).ends.greatest lane).val = x := by
  let p := interiorPort lane r valid x inside
  let ends := (probePlan g p true).ends
  have e := planExtrema g p true
  obtain ⟨t,legal,same⟩ := interior_threshold seams lane valid inside
  have read : bit t p = true := decide_eq_true (by change (t lane).val ≤ x; rw [same]; exact Nat.le_refl _)
  have comparison := (e.2.2 t legal read lane).2
  rw [same] at comparison
  exact Nat.le_antisymm (of_decide_eq_true e.2.1.2) comparison

private theorem legal_moved (seams : List (Seam widths)) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (t : Thresholds widths) (next : Fin (widths lane+1))
    (current : r.Has (t lane).val) (new : r.Has next.val) (legal : Legal seams t) :
    Legal seams (setThreshold t lane next) :=
  (moveWithin seams [] lane (supported_piece seams [] valid) t next current new legal).1

theorem true_other_equal (g : Geometry seams) (lane i : Fin m) (other : i ≠ lane) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (insideX : EndpointSignatures.Range.Internal r x) (insideY : EndpointSignatures.Range.Internal r y) :
    ((probePlan g (interiorPort lane r valid x insideX) true).ends.greatest i).val =
      ((probePlan g (interiorPort lane r valid y insideY) true).ends.greatest i).val := by
  have one (a b : Nat) (inA : EndpointSignatures.Range.Internal r a) (inB : EndpointSignatures.Range.Internal r b) :
      ((probePlan g (interiorPort lane r valid a inA) true).ends.greatest i).val ≤
        ((probePlan g (interiorPort lane r valid b inB) true).ends.greatest i).val := by
    let p := interiorPort lane r valid a inA
    let q := interiorPort lane r valid b inB
    let t := (probePlan g p true).ends.greatest
    have tAt : (t lane).val = a := largest_below g lane valid inA
    let chosen : Fin (widths lane+1) := ⟨b,Nat.lt_succ_of_lt q.2.isLt⟩
    let u := setThreshold t lane chosen
    have uLegal : Legal seams u := legal_moved seams lane valid t chosen
      (by rw [tAt]; exact ⟨inA.1,Nat.lt_of_succ_lt inA.2⟩)
      ⟨inB.1,Nat.lt_of_succ_lt inB.2⟩ (planExtrema g p true).2.1.1
    have uBit : bit u q = true := by
      apply decide_eq_true
      change (setThreshold t lane chosen lane).val ≤ b
      rw [set_at]
      exact Nat.le_refl _
    have compared := ((planExtrema g q true).2.2 u uLegal uBit i).2
    simpa [u,set_other _ _ _ _ other] using compared
  exact Nat.le_antisymm (one x y insideX insideY) (one y x insideY insideX)

theorem false_other_equal (g : Geometry seams) (lane i : Fin m) (other : i ≠ lane) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (insideX : EndpointSignatures.Range.Internal r x) (insideY : EndpointSignatures.Range.Internal r y) :
    ((probePlan g (interiorPort lane r valid x insideX) false).ends.least i).val =
      ((probePlan g (interiorPort lane r valid y insideY) false).ends.least i).val := by
  have one (a b : Nat) (inA : EndpointSignatures.Range.Internal r a) (inB : EndpointSignatures.Range.Internal r b) :
      ((probePlan g (interiorPort lane r valid a inA) false).ends.least i).val ≤
        ((probePlan g (interiorPort lane r valid b inB) false).ends.least i).val := by
    let p := interiorPort lane r valid a inA
    let q := interiorPort lane r valid b inB
    let t := (probePlan g q false).ends.least
    have tAt : (t lane).val = b+1 := smallest_above g lane valid inB
    let chosen : Fin (widths lane+1) := ⟨a+1,Nat.succ_lt_succ p.2.isLt⟩
    let u := setThreshold t lane chosen
    have uLegal : Legal seams u := legal_moved seams lane valid t chosen
      (by rw [tAt]; exact ⟨Nat.le_trans inB.1 (Nat.le_succ _),inB.2⟩)
      ⟨Nat.le_trans inA.1 (Nat.le_succ _),inA.2⟩ (planExtrema g q false).1.1
    have uBit : bit u p = false := by
      apply decide_eq_false
      change ¬(setThreshold t lane chosen lane).val ≤ a
      rw [set_at]
      exact Nat.not_succ_le_self _
    have compared := ((planExtrema g p false).2.2 u uLegal uBit i).1
    simpa [u,set_other _ _ _ _ other] using compared
  exact Nat.le_antisymm (one x y insideX insideY) (one y x insideY insideX)

def inRun (lane : Fin m) (lo hi : Nat) (name : Name m) : Bool :=
  decide (name.1 = lane ∧ lo ≤ name.2 ∧ name.2 < hi)

theorem span_count (seams : List (Seam widths)) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) (lo hi : Nat) (start : r.lo ≤ lo) (stop : hi < r.hi) :
    ((classPool seams []).filter (inRun lane lo hi)).length = hi-lo := by
  let run : Fiber.Run m := ⟨lane,⟨lo,hi⟩⟩
  let small := (classPool seams []).filter (inRun lane lo hi)
  have equivalent (name : Name m) : name ∈ small ↔ name ∈ run.expand := by
    constructor
    · intro found
      have ⟨same,le,lt⟩ := of_decide_eq_true (List.mem_filter.mp found).2
      exact (Fiber.Run.expand_exact ..).mpr ⟨same.symm,le,lt⟩
    · intro found
      obtain ⟨same,le,lt⟩ := (Fiber.Run.expand_exact ..).mp found
      change lane = name.1 at same
      obtain ⟨i,x⟩ := name
      change lane = i at same
      subst i
      have inner : EndpointSignatures.Range.Internal r x := by
        change lo ≤ x at le
        change x < hi at lt
        exact ⟨by omega,by omega⟩
      have cap := (supported_range seams [] valid).2
      have item : x < widths lane := by have := inner.2; omega
      obtain ⟨a,used,twin⟩ := classPool_cover seams [] (lane,x) item rfl
      have identity := internal_singleton seams [] lane valid inner a twin
      subst a
      exact List.mem_filter.mpr ⟨used,decide_eq_true ⟨rfl,le,lt⟩⟩
  have lengths := Nat.le_antisymm
    (nodup_length_of_subset _ _ ((classPool_distinct seams []).filter _) (fun a => (equivalent a).mp))
    (nodup_length_of_subset _ _ run.expand_nodup (fun a => (equivalent a).mpr))
  exact lengths.trans (by simp [run,Fiber.Run.expand,Range.size])

theorem split_filter (xs : List α) (p q r : α → Bool)
    (same : ∀ a, p a = (q a || r a)) (apart : ∀ a, (q a && r a) = false) :
    (xs.filter p).length = (xs.filter q).length + (xs.filter r).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    cases left : q a <;> cases right : r a <;>
      simp [same,left,right,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    have conflict := apart a
    simp [left,right] at conflict

private theorem cost_expands (g : Geometry seams) (p : Port widths) (answer : Bool) :
    cost g p answer =
      ((classPool seams []).filter (Fiber.free (probePlan g p answer).ends)).length := by
  unfold cost
  rw [← Fiber.length_expand,(g.compile_exact [(p,answer)] (probePlan_eq g p answer)).2.1]

theorem cost_twins (g : Geometry seams) (p q : Port widths) (same : Twins seams (portName p) (portName q))
    (answer : Bool) : cost g p answer = cost g q answer := by
  rw [cost_expands,cost_expands]
  have prepare (p : Port widths) :=
    (g.compile_exact [(p,answer)] (probePlan_eq g p answer)).1
  have reads (t : Thresholds widths) (legal : Legal seams t) : bit t p = bit t q :=
    (twins_exact ..).mp same t legal
  have fibers (name : Name m) (value : Bool) :
      (∃ t, Legal seams t ∧ Matches [(p,answer)] t ∧ MarkerInterface.bit t name = value) ↔
        ∃ t, Legal seams t ∧ Matches [(q,answer)] t ∧ MarkerInterface.bit t name = value := by
    constructor
    · rintro ⟨t,legal,observed,read⟩
      exact ⟨t,legal,(matches_one ..).mpr ((reads t legal).symm.trans ((matches_one ..).mp observed)),read⟩
    · rintro ⟨t,legal,observed,read⟩
      exact ⟨t,legal,(matches_one ..).mpr ((reads t legal).trans ((matches_one ..).mp observed)),read⟩
  have sameFree (name : Name m) :
      Fiber.free (probePlan g p answer).ends name = Fiber.free (probePlan g q answer).ends name := by
    apply Bool.eq_iff_iff.mpr
    rw [Fiber.free_exact _ _ (prepare p),Fiber.free_exact _ _ (prepare q),fibers name true,fibers name false]
  rw [funext sameFree]

theorem worst_twins (g : Geometry seams) (p q : Port widths) (same : Twins seams (portName p) (portName q)) :
    worst g p = worst g q := by
  simp only [worst,cost_twins g p q same]

/-- Moving an interior probe right by one increases its true-branch cost by one. -/
theorem true_cost_difference (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x ≤ y) :
    cost g (interiorPort lane r valid y right) true = cost g (interiorPort lane r valid x left) true + (y-x) := by
  let a := probePlan g (interiorPort lane r valid x left) true
  let b := probePlan g (interiorPort lane r valid y right) true
  have shape (z : Nat) (inside : EndpointSignatures.Range.Internal r z) (name : Name m) :
      Fiber.free (probePlan g (interiorPort lane r valid z inside) true).ends name =
      decide (name.2 < ((probePlan g (interiorPort lane r valid z inside) true).ends.greatest name.1).val) := by
    simp [Fiber.free,least_true,zeros]
  have shrinks (name : Name m) : Fiber.free b.ends name = (Fiber.free a.ends name || inRun lane x y name) := by
    rw [show Fiber.free b.ends name = _ from shape y right name,show Fiber.free a.ends name = _ from shape x left name]
    by_cases same : name.1 = lane
    · unfold inRun
      rw [same]
      simp only [true_and,largest_below,Bool.decide_or]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
    · have eq := true_other_equal g lane name.1 same valid left right
      simp [eq,inRun,same]
  have disjoint (name : Name m) : (Fiber.free a.ends name && inRun lane x y name) = false := by
    rw [show Fiber.free a.ends name = _ from shape x left name]
    apply Bool.eq_false_iff.mpr
    intro both
    obtain ⟨left,entered⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨same,lo,_⟩ := of_decide_eq_true entered
    have lt := of_decide_eq_true left
    rw [same,largest_below] at lt
    omega
  rw [cost_expands,cost_expands,split_filter _ _ _ _ shrinks disjoint,
    span_count seams lane valid x y left.1 (Nat.lt_of_succ_lt right.2)]

/-- Moving an interior probe right by one decreases its false-branch cost by one. -/
theorem false_cost_difference (g : Geometry seams) (lane : Fin m) {r : Range}
    (valid : r ∈ supported seams [] lane) {x y : Nat} (left : EndpointSignatures.Range.Internal r x)
    (right : EndpointSignatures.Range.Internal r y) (order : x ≤ y) :
    cost g (interiorPort lane r valid x left) false = cost g (interiorPort lane r valid y right) false + (y-x) := by
  let a := probePlan g (interiorPort lane r valid x left) false
  let b := probePlan g (interiorPort lane r valid y right) false
  have shape (z : Nat) (inside : EndpointSignatures.Range.Internal r z) (name : Name m) :
      Fiber.free (probePlan g (interiorPort lane r valid z inside) false).ends name =
        decide (((probePlan g (interiorPort lane r valid z inside) false).ends.least name.1).val ≤ name.2 ∧
          name.2 < widths name.1) := by simp [Fiber.free,greatest_false,tops]
  have shrinks (name : Name m) : Fiber.free a.ends name = (Fiber.free b.ends name || inRun lane (x+1) (y+1) name) := by
    rw [show Fiber.free a.ends name = _ from shape x left name,show Fiber.free b.ends name = _ from shape y right name]
    by_cases same : name.1 = lane
    · have cap := (supported_range seams [] valid).2
      have last := right.2
      unfold inRun
      rw [same]
      simp only [true_and,smallest_above,Bool.decide_or]
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.or_eq_true,decide_eq_true_eq]
      omega
    · have eq := false_other_equal g lane name.1 same valid left right
      simp [eq,inRun,same]
  have disjoint (name : Name m) : (Fiber.free b.ends name && inRun lane (x+1) (y+1) name) = false := by
    rw [show Fiber.free b.ends name = _ from shape y right name]
    apply Bool.eq_false_iff.mpr
    intro both
    obtain ⟨left,entered⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨same,_,hi⟩ := of_decide_eq_true entered
    have le := (of_decide_eq_true left).1
    rw [same,smallest_above] at le
    omega
  rw [cost_expands,cost_expands,split_filter _ _ _ _ shrinks disjoint,
    span_count seams lane valid (x+1) (y+1) (Nat.le_trans left.1 (Nat.le_succ _)) right.2]
  rw [Nat.add_sub_add_right]

end CVLab.ThresholdSeamClosure.SingleProbe

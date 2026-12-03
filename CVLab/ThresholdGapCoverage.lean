import CVLab.ThresholdJointGap

namespace CVLab.ThresholdSeamClosure.GroupBudget.JointGap

open EndpointSignatures
open IndependentGliderQueries (Thresholds)
open IndependentChainConditionalBudget (Port Layout)
open ConditionalBracket (Bracket)
open Projection (Range)

variable {m : Nat} {widths : Fin m → Nat}

/-- Every port is either read outside the groups or lies between a group's two end reads. -/
def Covers (rows : List (Group widths)) (outer : List (Port widths)) : Prop :=
  ∀ p : Port widths, p ∈ outer ∨ ∃ a ∈ rows, p.1 = a.lane ∧ a.place.coord 0 ≤ p.2.val ∧ p.2.val ≤ a.place.coord a.gaps

private def inGap (a : Group widths) (t : Thresholds widths) (i : Fin a.gaps) : Prop :=
  (a.place.gapAt i).left < (t a.lane).val ∧ (t a.lane).val ≤ (a.place.gapAt i).right

private def gapFor (a : Group widths) (t : Thresholds widths) : Option (Fin a.gaps) :=
  (List.finRange a.gaps).find? fun i =>
    decide ((a.place.gapAt i).left < (t a.lane).val ∧ (t a.lane).val ≤ (a.place.gapAt i).right)

private theorem gapFor_sound (a : Group widths) (t : Thresholds widths) {i : Fin a.gaps}
    (found : gapFor a t = some i) : inGap a t i := by
  unfold inGap
  unfold gapFor at found
  exact of_decide_eq_true (List.find?_some (p := fun (j : Fin a.gaps) =>
    decide ((a.place.gapAt j).left < (t a.lane).val ∧ (t a.lane).val ≤ (a.place.gapAt j).right)) found)

private theorem gapFor_empty {seams : List (Seam widths)} (a : Group widths) (t : Thresholds widths)
    (valid : a.piece ∈ supported seams [] a.lane) (none : gapFor a t = none) :
    (t a.lane).val ≤ a.place.coord 0 ∨ a.place.coord a.gaps < (t a.lane).val := by
  let p := a.place.port a.lane valid
  have self := (ManySpacing.transcript_exact p t t).mpr (fun _ => rfl)
  rcases ManySpacing.match_bracket p (a.place.bits_mono a.lane valid) t with first | last | ⟨i,middle⟩
  · have on := (SingleProbe.matches_one ..).mp ((first t).mp self)
    exact .inl (of_decide_eq_true on)
  · have off := (SingleProbe.matches_one ..).mp ((last t).mp self)
    exact .inr (Nat.lt_of_not_ge (of_decide_eq_false off))
  · have both := (TwoProbe.matches_pair ..).mp ((middle t).mp self)
    have yes : (a.place.gapAt i).left < (t a.lane).val ∧ (t a.lane).val ≤ (a.place.gapAt i).right :=
      ⟨Nat.lt_of_not_ge (of_decide_eq_false both.1),of_decide_eq_true both.2⟩
    have no := List.find?_eq_none.mp none i (mem_finRange i)
    exact (no (decide_eq_true yes)).elim

private def bracketKey (a : Group widths) (i : Fin a.gaps) : List (Port widths) :=
  let b := a.place.gapAt i
  (List.finRange b.gap).map fun j => ⟨a.lane,⟨b.left+1+j.val,by
    have right := b.atRight.2
    have cap := a.cap
    have inside := j.isLt
    change j.val < b.right-(b.left+1) at inside
    omega⟩⟩

private theorem bracketKey_mem (a : Group widths) (i : Fin a.gaps) (p : Port widths)
    (lane : p.1 = a.lane) (lo : (a.place.gapAt i).left < p.2.val) (hi : p.2.val < (a.place.gapAt i).right) :
    p ∈ bracketKey a i := by
  let b := a.place.gapAt i
  let j : Fin b.gap := ⟨p.2.val-(b.left+1),by
    change p.2.val-(b.left+1) < b.right-(b.left+1)
    dsimp only [b]
    omega⟩
  apply List.mem_map.mpr
  refine ⟨j,mem_finRange _,?_⟩
  obtain ⟨l,k⟩ := p
  change l = a.lane at lane
  subst l
  congr
  change b.left+1+(k.val-(b.left+1)) = k.val
  exact Nat.add_sub_of_le lo

private def key (t : Thresholds widths) (a : Group widths) : List (Port widths) :=
  ((gapFor a t).map (bracketKey a)).getD []

private theorem key_count (t : Thresholds widths) (a : Group widths) :
    (key t a).length ≤ if a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi then (widest a).gap else 0 := by
  cases found : gapFor a t with
  | none => simp [key,found]
  | some i =>
    have atGap := gapFor_sound a t found
    have inPiece : a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi := by
      obtain ⟨lo,hi⟩ := atGap
      have first := (a.place.gapAt i).atLeft.1
      have last := (a.place.gapAt i).atRight.2
      exact ⟨by omega,by omega⟩
    rw [key,found,if_pos inPiece]
    change (bracketKey a i).length ≤ (widest a).gap
    simpa [bracketKey] using a.maximal i

private theorem all_keys_count (t : Thresholds widths) (rows : List (Group widths)) :
    (rows.flatMap (key t)).length ≤
      ((rows.filter (fun a => decide (a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi))).map
        (fun a => (widest a).gap)).sum := by
  induction rows with
  | nil => exact Nat.le_refl 0
  | cons a rest ih =>
    have head := key_count t a
    by_cases hit : a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi
    · simpa [List.flatMap_cons,List.length_append,hit] using
        Nat.add_le_add head ih
    · simpa [List.flatMap_cons,List.length_append,hit] using
        Nat.add_le_add head ih

/-- With complete port coverage, one response is solved by reading just its active brackets. -/
theorem upper (seams : List (Seam widths)) (layout : Layout widths) (rows : List (Group widths))
    (outer : List (Port widths)) (valid : admitted seams rows) (apart : rows.Pairwise Group.Separate)
    (outside : separatedFrom rows outer) (covered : Covers rows outer) (bound : Nat)
    (upperBound : ∀ t, Legal seams t →
      ((rows.filter (fun a => decide (a.piece.lo ≤ (t a.lane).val ∧ (t a.lane).val < a.piece.hi))).map
        (fun a => (widest a).gap)).sum ≤ bound) :
    compressedWidth seams rows outer ≤ bound := by
  rw [compressedWidth_exact seams layout _ _ valid apart outside,width_le_iff_keys seams layout]
  intro t legal
  let first := rows.flatMap Group.markers ++ outer
  let second := rows.flatMap (key t)
  refine ⟨second,Nat.le_trans (all_keys_count t rows) (upperBound t legal),?_⟩
  intro u v _ _ seenU seenV secondAgrees
  apply layout.values_injective
  funext j
  let p := layout.port j
  change MarkerInterface.bit u (portName p) = MarkerInterface.bit v (portName p)
  have observed (q : Port widths) (inFirst : q ∈ first) (a : Thresholds widths)
      (seen : Fiber.Matches (readPorts first t) a) :
      MarkerInterface.bit a (portName q) = MarkerInterface.bit t (portName q) :=
    seen _ (List.mem_map_of_mem inFirst)
  rcases covered p with external | ⟨a,used,lane,lo,hi⟩
  · exact (observed p (List.mem_append_right _ external) u seenU).trans
      (observed p (List.mem_append_right _ external) v seenV).symm
  have readAt (i : Fin (a.gaps+1)) (w : Thresholds widths) (seen : Fiber.Matches (readPorts first t) w) :
      decide ((w a.lane).val ≤ a.place.coord i.val) = decide ((t a.lane).val ≤ a.place.coord i.val) :=
    observed (a.port i) (List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨a,used,List.mem_map_of_mem (mem_finRange i)⟩)) w seen
  have atLane (w : Thresholds widths) : (w p.1).val = (w a.lane).val :=
    congrArg (fun i => (w i).val) lane
  cases found : gapFor a t with
  | none =>
    rcases gapFor_empty a t (valid a used) found with left | right
    · have loU := of_decide_eq_true ((readAt 0 u seenU).trans (decide_eq_true left))
      have loV := of_decide_eq_true ((readAt 0 v seenV).trans (decide_eq_true left))
      simp only [MarkerInterface.bit,portName,atLane,decide_eq_true (Nat.le_trans loU lo),
        decide_eq_true (Nat.le_trans loV lo)]
    · have hiU := of_decide_eq_false ((readAt (Fin.last a.gaps) u seenU).trans (decide_eq_false (Nat.not_le_of_lt right)))
      have hiV := of_decide_eq_false ((readAt (Fin.last a.gaps) v seenV).trans (decide_eq_false (Nat.not_le_of_lt right)))
      simp only [MarkerInterface.bit,portName,atLane,decide_eq_false (fun le => hiU (Nat.le_trans le hi)),
        decide_eq_false (fun le => hiV (Nat.le_trans le hi))]
  | some i =>
    by_cases middle : (a.place.gapAt i).left < p.2.val ∧ p.2.val < (a.place.gapAt i).right
    · have member : p ∈ second := List.mem_flatMap.mpr ⟨a,used,by
        simpa only [key,found,Option.map_some,Option.getD_some] using bracketKey_mem a i p lane middle.1 middle.2⟩
      exact congrArg Prod.snd (List.map_inj_left.mp secondAgrees p member)
    · obtain ⟨left,right⟩ := gapFor_sound a t found
      apply Bool.eq_iff_iff.mpr
      simp only [MarkerInterface.bit,portName,atLane,decide_eq_true_eq]
      have leftAt (w : Thresholds widths) (seen : Fiber.Matches (readPorts first t) w) :
          (a.place.gapAt i).left < (w a.lane).val :=
        Nat.lt_of_not_ge (of_decide_eq_false ((readAt i.castSucc w seen).trans (decide_eq_false (Nat.not_le_of_lt left))))
      have rightAt (w : Thresholds widths) (seen : Fiber.Matches (readPorts first t) w) :
          (w a.lane).val ≤ (a.place.gapAt i).right :=
        of_decide_eq_true ((readAt i.succ w seen).trans (decide_eq_true right))
      have := leftAt u seenU
      have := leftAt v seenV
      have := rightAt u seenU
      have := rightAt v seenV
      omega

end CVLab.ThresholdSeamClosure.GroupBudget.JointGap

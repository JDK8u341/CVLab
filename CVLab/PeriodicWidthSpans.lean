import CVLab.PeriodicTrailWidth

namespace CVLab.PeriodicColumns.TrailColumns

open FrontInverse (Span)
open TrailDistance (SameCuts)

private def rejectedPiece (bad : Nat → Bool) (lo hi : Nat) : List Span :=
  if lo < hi ∧ bad lo = true then [⟨lo,hi⟩] else []

private theorem rejectedPiece_exact (bad : Nat → Bool) (lo hi w : Nat) :
    Covered (rejectedPiece bad lo hi) w ↔ lo ≤ w ∧ w < hi ∧ bad lo = true := by
  by_cases yes : lo < hi ∧ bad lo = true
  · simp [Covered,rejectedPiece,yes,Span.has,yes.2]
  · simp only [rejectedPiece,if_neg yes,Covered,List.not_mem_nil,false_and,exists_false,false_iff]
    exact fun ⟨a,b,observed⟩ => yes ⟨Nat.lt_of_le_of_lt a b,observed⟩

private theorem rejectedPiece_valid (bad : Nat → Bool) (lo hi : Nat) (a : Span)
    (used : a ∈ rejectedPiece bad lo hi) : a.lo < a.hi := by
  unfold rejectedPiece at used
  split at used <;> simp_all

private theorem rejectedPiece_length (bad : Nat → Bool) (lo hi : Nat) : (rejectedPiece bad lo hi).length ≤ 1 := by
  unfold rejectedPiece
  split <;> simp

private def scanWidths (bad : Nat → Bool) (lo hi : Nat) : List Nat → List Span
  | [] => rejectedPiece bad lo hi
  | cut::rest => rejectedPiece bad lo cut ++ scanWidths bad cut hi rest

private theorem scanWidths_exact (bad : Nat → Bool) (lo hi : Nat) (cutpoints : List Nat)
    (ordered : cutpoints.Pairwise (· ≤ ·)) (bounds : ∀ c ∈ cutpoints, lo ≤ c ∧ c ≤ hi)
    (stable : ∀ a b, lo ≤ a → a < hi → lo ≤ b → b < hi → SameCuts cutpoints a b → bad a = bad b)
    (w : Nat) : Covered (scanWidths bad lo hi cutpoints) w ↔ lo ≤ w ∧ w < hi ∧ bad w = true := by
  induction cutpoints generalizing lo with
  | nil =>
    rw [scanWidths,rejectedPiece_exact]
    by_cases inRange : lo ≤ w ∧ w < hi
    · have eq := stable lo w (Nat.le_refl _) (by omega) inRange.1 inRange.2 (by simp [SameCuts])
      rw [eq]
    · exact iff_of_false (fun hit => inRange ⟨hit.1,hit.2.1⟩) (fun hit => inRange ⟨hit.1,hit.2.1⟩)
  | cons cut rest ih =>
    have ⟨before,after⟩ := bounds cut List.mem_cons_self
    have tailBounds (c : Nat) (found : c ∈ rest) : cut ≤ c ∧ c ≤ hi :=
      ⟨List.rel_of_pairwise_cons ordered found,(bounds c (List.mem_cons_of_mem _ found)).2⟩
    have exactTail := ih cut (List.pairwise_cons.mp ordered).2 tailBounds (by
      intro a b afterA endA afterB endB agreed
      apply stable a b (Nat.le_trans before afterA) endA (Nat.le_trans before afterB) endB
      intro c used
      rcases List.mem_cons.mp used with rfl | later
      · exact iff_of_true afterA afterB
      · exact agreed c later)
    have split (a b : List Span) : Covered (a ++ b) w ↔ Covered a w ∨ Covered b w := by
      simp only [Covered,List.mem_append,or_and_right,exists_or]
    rw [scanWidths,split,rejectedPiece_exact,exactTail]
    by_cases first : w < cut ∧ lo ≤ w
    · have eq := stable lo w (Nat.le_refl _) (by omega) first.2 (by omega) (by
        intro c used
        have atOrAfter : cut ≤ c := by
          rcases List.mem_cons.mp used with rfl | later
          · exact Nat.le_refl _
          · exact (tailBounds c later).1
        omega)
      rw [eq]
      constructor
      · rintro (⟨lower,upper,wrong⟩ | ⟨lower,upper,wrong⟩)
        · exact ⟨lower,Nat.lt_of_lt_of_le upper after,wrong⟩
        · exact ⟨Nat.le_trans before lower,upper,wrong⟩
      · rintro ⟨lower,_,wrong⟩
        exact .inl ⟨lower,first.1,wrong⟩
    · constructor
      · rintro (⟨lower,upper,_⟩ | ⟨lower,upper,wrong⟩)
        · exact (first ⟨upper,lower⟩).elim
        · exact ⟨Nat.le_trans before lower,upper,wrong⟩
      · rintro ⟨lower,upper,wrong⟩
        exact .inr ⟨by omega,upper,wrong⟩

private theorem scanWidths_valid (bad : Nat → Bool) (lo hi : Nat) (cutpoints : List Nat) :
    ∀ a ∈ scanWidths bad lo hi cutpoints, a.lo < a.hi := by
  induction cutpoints generalizing lo with
  | nil => exact rejectedPiece_valid bad lo hi
  | cons cut rest ih =>
    intro a used
    rcases List.mem_append.mp used with early | late
    · exact rejectedPiece_valid _ _ _ _ early
    · exact ih cut a late

private theorem scanWidths_length (bad : Nat → Bool) (lo hi : Nat) (cutpoints : List Nat) :
    (scanWidths bad lo hi cutpoints).length ≤ cutpoints.length+1 := by
  induction cutpoints generalizing lo with
  | nil => exact rejectedPiece_length ..
  | cons cut rest ih =>
    have first := rejectedPiece_length bad lo cut
    have tail := ih cut
    simp only [scanWidths,List.length_append,List.length_cons]
    omega

private def offsetCuts (cuts : List Nat) (left cap : Nat) : List Nat :=
  ((cuts.map (left+·)).filter fun w => decide (left+1 < w ∧ w < cap)).mergeSort (fun a b => decide (a ≤ b))

private theorem offsetCuts_stable (cuts : List Nat) (left cap a b : Nat)
    (aStart : left+1 ≤ a) (aEnd : a < cap) (bStart : left+1 ≤ b) (bEnd : b < cap)
    (agreed : SameCuts (offsetCuts cuts left cap) a b) : SameCuts cuts (a-left) (b-left) := by
  intro c used
  by_cases interior : left+1 < left+c ∧ left+c < cap
  · have seen : left+c ∈ offsetCuts cuts left cap :=
      List.mem_mergeSort.mpr (List.mem_filter.mpr ⟨List.mem_map_of_mem used,decide_eq_true interior⟩)
    have cmp := agreed _ seen
    omega
  · omega

/-- Fixing the left distance translates each right distance cut into an arc width cut.
Widths that end at or before the observation are delegated to the next arc. -/
def BranchTest.rejectedWidths (test : BranchTest) (left cap : Nat) (want : Bool) : List Span :=
  if left = 0 then rejectedPiece (fun _ => want) 1 cap
  else if left+1 < cap then
    scanWidths (fun w => !(test.run left (w-left) == want)) (left+1) cap (offsetCuts test.thresholds left cap)
  else []

theorem BranchTest.rejectedWidths_exact (test : BranchTest) (left cap : Nat) (want : Bool) (w : Nat) :
    Covered (test.rejectedWidths left cap want) w ↔
      left < w ∧ w < cap ∧ (if left = 0 then false else test.run left (w-left)) ≠ want := by
  by_cases first : left = 0
  · subst left
    rw [BranchTest.rejectedWidths,if_pos rfl,rejectedPiece_exact,if_pos rfl]
    cases want <;> simp <;> omega
  · rw [BranchTest.rejectedWidths,if_neg first,if_neg first]
    by_cases room : left+1 < cap
    · rw [if_pos room]
      have order : (offsetCuts test.thresholds left cap).Pairwise (· ≤ ·) :=
        (List.sorted_mergeSort (fun _ _ _ => by simp; omega) (fun _ _ => by simp; omega) _).imp of_decide_eq_true
      have bounds (c : Nat) (listed : c ∈ offsetCuts test.thresholds left cap) : left+1 ≤ c ∧ c ≤ cap := by
        simp only [offsetCuts,List.mem_mergeSort,List.mem_filter,decide_eq_true_eq] at listed
        omega
      have same (a b : Nat) (aStart : left+1 ≤ a) (aEnd : a < cap) (bStart : left+1 ≤ b) (bEnd : b < cap)
          (agreed : SameCuts (offsetCuts test.thresholds left cap) a b) : test.run left (a-left) = test.run left (b-left) :=
        test.stable left (a-left) left (b-left) (fun _ _ => Iff.rfl)
          (offsetCuts_stable _ _ _ _ _ aStart aEnd bStart bEnd agreed)
      rw [scanWidths_exact _ _ _ _ order bounds (fun a b al au bl bu cuts => by rw [same a b al au bl bu cuts])]
      simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
      rw [show left+1 ≤ w ↔ left < w by omega]
    · simp only [if_neg room,Covered,List.not_mem_nil,false_and,exists_false,false_iff]
      omega

theorem BranchTest.rejectedWidths_valid (test : BranchTest) (left cap : Nat) (want : Bool) :
    ∀ a ∈ test.rejectedWidths left cap want, a.lo < a.hi := by
  unfold BranchTest.rejectedWidths
  split
  · exact rejectedPiece_valid _ _ _
  · split
    · exact scanWidths_valid _ _ _ _
    · simp

theorem BranchTest.rejectedWidths_length (test : BranchTest) (left cap : Nat) (want : Bool) :
    (test.rejectedWidths left cap want).length ≤ test.thresholds.length+1 := by
  unfold BranchTest.rejectedWidths
  split
  · exact Nat.le_trans (rejectedPiece_length ..) (by omega)
  · split
    · apply Nat.le_trans (scanWidths_length _ _ _ _)
      have bound := List.length_filter_le (fun w => decide (left+1 < w ∧ w < cap)) (test.thresholds.map (left+·))
      simpa only [offsetCuts,List.length_mergeSort,List.length_map] using Nat.succ_le_succ bound
    · simp

theorem BranchTest.rejectedWidths_gap (test : BranchTest) (gap : Gap p) (x : Int) (want : Bool) :
    Covered (test.rejectedWidths (clockwise gap.start (residue p x)) (p+2) want) gap.width ↔
      ∃ bit, gap.readTest test x = some bit ∧ bit ≠ want := by
  let left := clockwise gap.start (residue p x)
  have bound := Nat.lt_succ_of_le gap.width_bounds.2
  rw [test.rejectedWidths_exact]
  change (left < gap.width ∧ gap.width < p+2 ∧ (if left = 0 then false else test.run left (gap.width-left)) ≠ want) ↔
    ∃ bit, (if left < gap.width then some (if left = 0 then false else test.run left (gap.width-left)) else none) = some bit ∧ bit ≠ want
  by_cases used : left < gap.width <;> simp [used,bound]

end CVLab.PeriodicColumns.TrailColumns

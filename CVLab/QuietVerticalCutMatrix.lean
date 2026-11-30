import CVLab.QuietVerticalShortestCore

namespace CVLab

theorem quietVertical_cut_iff {width : Nat} (left right : List (QuietVerticalLabel width)) :
    QuietVerticalAccepts (left ++ right) ↔
      (quietVerticalPackedRun (quietVerticalPackedInitial width) left &&&
        quietVerticalPackedRun (quietVerticalPackedInitial width) right.reverse) ≠ 0 := by
  let front := quietVerticalPackedRun (quietVerticalPackedInitial width) left
  let back := quietVerticalPackedRun (quietVerticalPackedInitial width) right.reverse
  have atCut : front &&& back ≠ 0 ↔
      ∃ parent : QuietVerticalParent width, front.testBit parent.val = true ∧ back.testBit parent.val = true := by
    constructor
    · intro nonempty
      apply Classical.byContradiction
      intro absent
      apply nonempty
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit,Nat.testBit_and]
      by_cases valid : i < 2^(width+2)
      · apply Bool.eq_false_iff.mpr
        intro meets
        have both := Bool.and_eq_true_iff.mp meets
        exact absent ⟨⟨i,valid⟩,both.1,both.2⟩
      · have limited : front < 2^(2^(width+2)) := quietVerticalPackedRun_bound _ (packBits_bound _ _) left
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le limited
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt valid))),Bool.false_and]
    · rintro ⟨p,a,b⟩ empty
      have impossible := congrArg (fun mask : Nat => mask.testBit p.val) empty
      simp [Nat.testBit_and,a,b] at impossible
  rw [show _ &&& _ ≠ 0 ↔ _ from atCut]
  constructor
  · rintro ⟨start,finish,startQuiet,finishQuiet,path⟩
    obtain ⟨parent,before,after⟩ := (relationTrace_append _ left right start finish).mp path
    have quiet := quietVerticalTrace_end left start parent startQuiet before
    have reversed := relationTrace_reverse _ (fun label a b h => by
      change quietVerticalEdge label b a = true
      rwa [← quietVerticalEdge_symmetric label a b]) before
    have readFront := (quietVerticalFrom_iff_bit parent left.reverse).mp ⟨quiet,start,reversed⟩
    rw [List.reverse_reverse] at readFront
    exact ⟨parent,readFront,(quietVerticalFrom_iff_bit parent right).mp ⟨quiet,finish,after⟩⟩
  · rintro ⟨parent,first,second⟩
    exact quietVertical_cut_accepts left right parent first second

/-- Encode which left pools meet a fixed right pool, in the given order. -/
def packedCutRow (fronts : List Nat) (back : Nat) : Nat :=
  fronts.foldr (fun front tail => (tail <<< 1) ||| (if front &&& back = 0 then 0 else 1)) 0

theorem packedCutRow_bit (fronts : List Nat) (back : Nat) (i : Nat) (inside : i < fronts.length) :
    (packedCutRow fronts back).testBit i = decide (fronts[i] &&& back ≠ 0) := by
  induction fronts generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    cases i with
    | zero =>
      simp only [packedCutRow,List.foldr_cons,List.getElem_cons_zero,Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases meets : head &&& back = 0 <;> simp [meets,Nat.testBit_one_zero]
    | succ i =>
      have enough : i < tail.length := Nat.lt_of_succ_lt_succ inside
      simp only [packedCutRow,List.foldr_cons,List.getElem_cons_succ,Nat.testBit_or,Nat.testBit_shiftLeft]
      have shift : 1 ≤ i+1 := by omega
      have idx : i+1-1 = i := by omega
      simp only [show decide (1 ≤ i+1) = true from decide_eq_true shift,Bool.true_and,idx]
      change ((packedCutRow tail back).testBit i || (if head &&& back = 0 then 0 else 1).testBit (i+1)) =
        decide (tail[i] &&& back ≠ 0)
      rw [ih i enough]
      by_cases meets : head &&& back = 0
      · simp [meets]
      · simp only [if_neg meets,Nat.testBit_succ,show (1 : Nat)/2 = 0 by decide,Nat.zero_testBit,Bool.or_false]

end CVLab

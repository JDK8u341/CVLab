import CVLab.InteractionExamples
import CVLab.RowBits
import CVLab.SeparatedRows

namespace CVLab

/-- Two visible horizontal slots and a shared row between them.
    Sites on all other rows are initially dead. -/
def middleRows (lower middle upper : Int → Bool) : Config := fun p =>
  if p.2 = 0 then lower p.1
  else if p.2 = 1 then middle p.1
  else if p.2 = 2 then upper p.1
  else false

theorem middleRows_empty (lower upper : Int → Bool) :
    middleRows lower (fun _ => false) upper = separatedRows lower upper := by
  funext p
  by_cases down : p.2 = 0
  · simp [middleRows, separatedRows, down]
  · by_cases between : p.2 = 1
    · simp [middleRows, separatedRows, down, between]
    · simp [middleRows, separatedRows, down, between]

private theorem filter_count_map (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases b : f a <;> simp [b, ih]

private theorem count_live (xs : List Bool) : (xs.filter id).length = (xs.map bit).sum := by
  induction xs with
  | nil => rfl
  | cons live tail ih => cases live <;> simp [List.filter_cons, bit, ih, Nat.add_comm]

theorem middleRows_step_lower (rule : Rule) (lower middle upper : Int → Bool) (x : Int) :
    step rule (middleRows lower middle upper) (x,0) =
      rule (lower x) (bit (lower (x-1)) + bit (lower (x+1)) +
        bit (middle (x-1)) + bit (middle x) + bit (middle (x+1))) := by
  unfold step neighborCount
  rw [filter_count_map _ moore, count_live]
  simp [moore, add, middleRows, bit, Int.sub_eq_add_neg]
  congr 1 <;> omega

theorem middleRows_step_upper (rule : Rule) (lower middle upper : Int → Bool) (x : Int) :
    step rule (middleRows lower middle upper) (x,2) =
      rule (upper x) (bit (upper (x-1)) + bit (upper (x+1)) +
        bit (middle (x-1)) + bit (middle x) + bit (middle (x+1))) := by
  unfold step neighborCount
  rw [filter_count_map _ moore, count_live]
  simp [moore, add, middleRows, bit, Int.sub_eq_add_neg]
  congr 1 <;> omega

/-- With a dead shared row, its births depend only on the combined count in each column. -/
theorem separatedRows_middle_step (rule : Rule) (lower upper : Int → Bool) (x : Int) :
    let height := fun i => bit (lower i) + bit (upper i)
    step rule (separatedRows lower upper) (x,1) =
      rule false (height (x-1) + height x + height (x+1)) := by
  dsimp only
  unfold step neighborCount
  rw [filter_count_map _ moore, count_live]
  simp [moore, add, separatedRows, bit, Int.sub_eq_add_neg]
  congr 1 <;> omega

theorem separatedRows_upper_step (rule : Rule) (lower upper : Int → Bool) (x : Int) :
    step rule (separatedRows lower upper) (x,2) =
      rule (upper x) (bit (upper (x-1)) + bit (upper (x+1))) := by
  unfold step neighborCount
  rw [filter_count_map _ moore, count_live]
  simp [moore, add, separatedRows, bit, Int.sub_eq_add_neg]

theorem separatedRows_lower_step (rule : Rule) (lower upper : Int → Bool) (x : Int) :
    step rule (separatedRows lower upper) (x,0) =
      rule (lower x) (bit (lower (x-1)) + bit (lower (x+1))) := by
  rw [← middleRows_empty, middleRows_step_lower]
  simp [bit]

theorem separatedRows_below_step (rule : Rule) (lower upper : Int → Bool) (x : Int) :
    step rule (separatedRows lower upper) (x,-1) =
      rule false (bit (lower (x-1)) + bit (lower x) + bit (lower (x+1))) := by
  unfold step neighborCount
  rw [filter_count_map _ moore, count_live]
  simp [moore, add, separatedRows, bit, Int.sub_eq_add_neg]
  congr 1 <;> omega

theorem separatedRows_above_step (rule : Rule) (lower upper : Int → Bool) (x : Int) :
    step rule (separatedRows lower upper) (x,3) =
      rule false (bit (upper (x-1)) + bit (upper x) + bit (upper (x+1))) := by
  unfold step neighborCount
  rw [filter_count_map _ moore, count_live]
  simp [moore, add, separatedRows, bit, Int.sub_eq_add_neg]
  congr 1 <;> omega

theorem separatedRows_offBand_step (rule : Rule) (lower upper : Int → Bool) (p : Point)
    (away : p.2 < -1 ∨ 3 < p.2) : step rule (separatedRows lower upper) p = rule false 0 := by
  calc
    step rule (separatedRows lower upper) p = step rule (fun _ => false) p := by
      apply step_local
      intro q localPoint
      simp [separatedRows, show q.2 ≠ 0 by omega, show q.2 ≠ 2 by omega]
    _ = _ := rfl

/-- The two lower neighbors compensate for the two already known bits of the middle row.
    The queried center starts dead and is born precisely when the next unknown bit is on. -/
def middleRowProbe (x : Int) (left center : Bool) (column : Int) : Bool :=
  (decide (column = x-1) && !left) || (decide (column = x+1) && !center)

theorem middleRowProbe_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (middle upper : Int → Bool) (x : Int) :
    step rule (middleRows (middleRowProbe x (middle (x-1)) (middle x)) middle upper) (x,0) =
      middle (x+1) := by
  rw [middleRows_step_lower]
  have before : x-1 ≠ x+1 := by omega
  have next : x+1 ≠ x-1 := by omega
  have centerBefore : x ≠ x-1 := by omega
  have centerNext : x ≠ x+1 := by omega
  simp only [middleRowProbe, decide_eq_true rfl, centerBefore, centerNext, before, next, decide_false,
    Bool.false_and, Bool.true_and, Bool.false_or, Bool.or_false]
  generalize hLeft : middle (x-1) = left
  generalize hCenter : middle x = center
  generalize hRight : middle (x+1) = right
  rcases supported with rfl | rfl <;> cases left <;> cases center <;> cases right <;> decide

abbrev MiddleRowState (width : Nat) := Fin (2^width)

def MiddleRowEquivalent (rule : Rule) {width : Nat} (a b : MiddleRowState width) : Prop :=
  ∀ lower upper : Int → Bool, ∀ x : Int,
    step rule (middleRows lower (readBits a.val) upper) (x,0) =
      step rule (middleRows lower (readBits b.val) upper) (x,0) ∧
    step rule (middleRows lower (readBits a.val) upper) (x,2) =
      step rule (middleRows lower (readBits b.val) upper) (x,2)

/-- The lower row alone separates all middle states, with the upper row fixed empty. -/
theorem middleRow_eq_of_lowerReads (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} (a b : MiddleRowState width)
    (same : ∀ (lower : Int → Bool) (x : Int),
      step rule (middleRows lower (readBits a.val) (fun _ => false)) (x,0) =
        step rule (middleRows lower (readBits b.val) (fun _ => false)) (x,0)) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro index
  induction index using Nat.strongRecOn with
  | ind index earlier =>
    let x : Int := (index : Int)-1
    have previous (column : Int) (left : column < index) :
        readBits a.val column = readBits b.val column := by
      by_cases positive : 0 ≤ column
      · rw [readBits, if_pos positive, readBits, if_pos positive]
        exact earlier column.toNat (by omega)
      · simp [readBits, positive]
    have red := same (middleRowProbe x (readBits a.val (x-1)) (readBits a.val x)) x
    rw [middleRowProbe_exact rule supported] at red
    rw [previous (x-1) (by dsimp [x]; omega), previous x (by dsimp [x]; omega),
      middleRowProbe_exact rule supported] at red
    have location : x+1 = (index : Int) := by dsimp [x]; omega
    rw [location, readBits_nat, readBits_nat] at red
    exact red

theorem middleRow_equiv_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} (a b : MiddleRowState width) : MiddleRowEquivalent rule a b ↔ a = b := by
  refine ⟨fun same => middleRow_eq_of_lowerReads rule supported a b (fun lower x => (same lower _ x).1), ?_⟩
  rintro rfl lower upper x
  exact ⟨rfl,rfl⟩

theorem finCode_card_le {states classes : Nat} (encode : Fin states → Fin classes)
    (injective : ∀ a b, encode a = encode b → a = b) : states ≤ classes := by
  let codes := (List.finRange states).map encode
  have distinct : codes.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp fun apart same => apart (injective _ _ same)
  have bound := nodup_length_of_subset codes (List.finRange classes) distinct (fun i _ => mem_finRange i)
  simpa only [codes, List.length_map, List.length_finRange] using bound

/-- Exact simultaneous one-step readout at both visible slots needs one bit per middle cell. -/
theorem middleRow_code_exists_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width classes : Nat) :
    (∃ encode : MiddleRowState width → Fin classes, ∀ a b,
      encode a = encode b → MiddleRowEquivalent rule a b) ↔ 2^width ≤ classes := by
  constructor
  · rintro ⟨encode, read⟩
    exact finCode_card_le encode fun a b same => (middleRow_equiv_iff rule supported a b).mp (read a b same)
  · intro enough
    let encode (a : MiddleRowState width) : Fin classes := ⟨a.val, Nat.lt_of_lt_of_le a.isLt enough⟩
    refine ⟨encode, fun a b same => (middleRow_equiv_iff rule supported a b).mpr ?_⟩
    have values : (encode a).val = (encode b).val := congrArg Fin.val same
    exact Fin.ext values

end CVLab

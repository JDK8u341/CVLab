import CVLab.MiddleRowInterface

namespace CVLab

def middleFeedbackOffset (slot : Nat) : Int := 4 * (slot : Int)

def repeatedMiddleLower (copies : Nat) (x : Int) : Bool :=
  (List.finRange copies).any fun slot =>
    decide (middleFeedbackOffset slot.val ≤ x ∧ x ≤ middleFeedbackOffset slot.val + 2)

def repeatedMiddleUpper {copies : Nat} (state : MiddleRowState copies) (x : Int) : Bool :=
  (List.finRange copies).any fun slot =>
    decide (x = middleFeedbackOffset slot.val) && state.val.testBit slot.val

def repeatedMiddleInitial {copies : Nat} (state : MiddleRowState copies) : Config :=
  separatedRows (repeatedMiddleLower copies) (repeatedMiddleUpper state)

private theorem repeatedMiddleLower_live {copies : Nat} {x : Int} :
    repeatedMiddleLower copies x = true ↔ ∃ slot : Fin copies,
      middleFeedbackOffset slot.val ≤ x ∧ x ≤ middleFeedbackOffset slot.val + 2 := by
  simp only [repeatedMiddleLower, List.any_eq_true, mem_finRange, true_and, decide_eq_true_eq]

private theorem repeatedMiddleUpper_live {copies : Nat} {state : MiddleRowState copies} {x : Int} :
    repeatedMiddleUpper state x = true ↔ ∃ slot : Fin copies,
      x = middleFeedbackOffset slot.val ∧ state.val.testBit slot.val = true := by
  simp only [repeatedMiddleUpper, List.any_eq_true, mem_finRange, true_and, Bool.and_eq_true_iff,
    decide_eq_true_eq]

theorem repeatedMiddleInitial_support {copies : Nat} (state : MiddleRowState copies) (p : Point)
    (outside : p.1 < 0 ∨ (4*copies : Int) ≤ p.1 ∨ (p.2 ≠ 0 ∧ p.2 ≠ 2)) :
    repeatedMiddleInitial state p = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  by_cases bottom : p.2 = 0
  · simp only [repeatedMiddleInitial, separatedRows, bottom, if_true] at live
    obtain ⟨slot,within⟩ := repeatedMiddleLower_live.mp live
    have bound := slot.isLt
    unfold middleFeedbackOffset at within
    omega
  · by_cases top : p.2 = 2
    · simp only [repeatedMiddleInitial, separatedRows, bottom, top, if_false, if_true] at live
      obtain ⟨slot,atColumn,_⟩ := repeatedMiddleUpper_live.mp live
      have bound := slot.isLt
      unfold middleFeedbackOffset at atColumn
      omega
    · simp [repeatedMiddleInitial, separatedRows, bottom, top] at live

private theorem isolatedUpper_neighbors {copies : Nat} {state : MiddleRowState copies} {x : Int}
    (alive : repeatedMiddleUpper state x = true) :
    repeatedMiddleUpper state (x-1) = false ∧ repeatedMiddleUpper state (x+1) = false := by
  obtain ⟨i,focus,_⟩ := repeatedMiddleUpper_live.mp alive
  constructor <;> apply Bool.eq_false_iff.mpr <;> intro adjacent
  · obtain ⟨j,next,_⟩ := repeatedMiddleUpper_live.mp adjacent
    unfold middleFeedbackOffset at focus next
    omega
  · obtain ⟨j,next,_⟩ := repeatedMiddleUpper_live.mp adjacent
    unfold middleFeedbackOffset at focus next
    omega

private theorem isolatedUpper_dies (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (left center right : Bool) (alone : center = true → left = false ∧ right = false) :
    rule center (bit left + bit right) = false := by
  rcases supported with rfl | rfl
  · exact (by decide : ∀ l c r : Bool, (c = true → l = false ∧ r = false) →
      life c (bit l + bit r) = false) left center right alone
  · exact (by decide : ∀ l c r : Bool, (c = true → l = false ∧ r = false) →
      highLife c (bit l + bit r) = false) left center right alone

/-- The public snapshot consists of both entire rows at time one, which is independent of
    every optional upper seed. -/
theorem repeatedMiddle_public_same (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {copies : Nat} (a b : MiddleRowState copies) (p : Point) (public : p.2 = 0 ∨ p.2 = 2) :
    step rule (repeatedMiddleInitial a) p = step rule (repeatedMiddleInitial b) p := by
  rcases public with lower | upper
  · exact separatedRows_step_lower rule _ _ _ p lower
  · cases p with
    | mk x y =>
      change y = 2 at upper
      subst y
      rw [repeatedMiddleInitial, repeatedMiddleInitial, separatedRows_upper_step, separatedRows_upper_step,
        isolatedUpper_dies rule supported _ _ _ isolatedUpper_neighbors,
        isolatedUpper_dies rule supported _ _ _ isolatedUpper_neighbors]

private def middleWindowLower (more : Bool) (x : Int) : Bool :=
  decide (0 ≤ x ∧ x ≤ 2) || (more && decide (x = 4))

private def middleWindowUpper (more current next : Bool) (x : Int) : Bool :=
  (current && decide (x = 0)) || (more && next && decide (x = 4))

private def middleFeedbackWindow (more current next : Bool) : Config :=
  separatedRows (middleWindowLower more) (middleWindowUpper more current next)

private theorem middleFeedbackWindow_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (more current next : Bool) :
    evolve rule 2 (middleFeedbackWindow more current next) (2,0) =
      !(Bool.xor current (more && next)) := by
  rcases supported with rfl | rfl <;> cases more <;> cases current <;> cases next <;> decide

private theorem neighboringOffset (i j : Nat) (x : Int)
    (near : middleFeedbackOffset i ≤ x ∧ x ≤ middleFeedbackOffset i + 4)
    (live : middleFeedbackOffset j ≤ x ∧ x ≤ middleFeedbackOffset j + 2) : j = i ∨ j = i + 1 := by
  unfold middleFeedbackOffset at near live
  omega

private theorem offset_next (i : Nat) : middleFeedbackOffset (i+1) = middleFeedbackOffset i+4 := by
  unfold middleFeedbackOffset
  omega

private theorem repeatedMiddle_window_lower {copies : Nat} (slot : Fin copies) (x : Int)
    (near : middleFeedbackOffset slot.val ≤ x ∧ x ≤ middleFeedbackOffset slot.val + 4) :
    repeatedMiddleLower copies x =
      middleWindowLower (decide (slot.val + 1 < copies)) (x - middleFeedbackOffset slot.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [repeatedMiddleLower_live, middleWindowLower, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨j,live⟩
    rcases neighboringOffset slot.val j.val x near live with same | next
    · exact Or.inl (by rw [same] at live; omega)
    · rw [next, offset_next] at live
      exact Or.inr ⟨next ▸ j.isLt, by omega⟩
  · rintro (inside | ⟨next,atNext⟩)
    · exact ⟨slot,by omega⟩
    · exact ⟨⟨slot.val+1,next⟩, by dsimp only; rw [offset_next]; omega⟩

private theorem repeatedMiddle_window_upper {copies : Nat} (state : MiddleRowState copies)
    (slot : Fin copies) (x : Int)
    (near : middleFeedbackOffset slot.val ≤ x ∧ x ≤ middleFeedbackOffset slot.val + 4) :
    repeatedMiddleUpper state x =
      middleWindowUpper (decide (slot.val + 1 < copies)) (state.val.testBit slot.val)
        (state.val.testBit (slot.val+1)) (x - middleFeedbackOffset slot.val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [repeatedMiddleUpper_live, middleWindowUpper, Bool.or_eq_true_iff, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨j,located,live⟩
    rcases neighboringOffset slot.val j.val x near (by omega) with same | next
    · rw [same] at located live
      exact Or.inl ⟨live, by omega⟩
    · rw [next, offset_next] at located
      rw [next] at live
      exact Or.inr ⟨⟨next ▸ j.isLt,live⟩, by omega⟩
  · rintro (⟨live,here⟩ | ⟨⟨next,live⟩,there⟩)
    · exact ⟨slot,by omega,live⟩
    · exact ⟨⟨slot.val+1,next⟩,by dsimp only; rw [offset_next]; omega,live⟩

private theorem repeatedMiddle_agree {copies : Nat} (state : MiddleRowState copies) (slot : Fin copies) :
    agreeWithin 2 (middleFeedbackOffset slot.val+2,0) (repeatedMiddleInitial state)
      (shift (middleFeedbackOffset slot.val,0)
        (middleFeedbackWindow (decide (slot.val+1 < copies)) (state.val.testBit slot.val)
          (state.val.testBit (slot.val+1)))) := by
  intro q within
  have column : middleFeedbackOffset slot.val ≤ q.1 ∧ q.1 ≤ middleFeedbackOffset slot.val+4 := by omega
  simp only [repeatedMiddleInitial, middleFeedbackWindow, shift, sub, separatedRows, Int.sub_zero]
  by_cases bottom : q.2 = 0
  · simpa only [bottom, if_true] using repeatedMiddle_window_lower slot q.1 column
  · by_cases top : q.2 = 2
    · simpa only [bottom, top, if_false, if_true, show (2 : Int) ≠ 0 by decide] using
        repeatedMiddle_window_upper state slot q.1 column
    · simp [bottom, top]

private theorem middleMask_outside {copies : Nat} (state : MiddleRowState copies) {index : Nat}
    (outside : copies ≤ index) : state.val.testBit index = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le state.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) outside))

def repeatedMiddleRead (rule : Rule) {copies : Nat} (state : MiddleRowState copies) (index : Nat) : Bool :=
  if index < copies then evolve rule 2 (repeatedMiddleInitial state) (middleFeedbackOffset index+2,0)
  else true

/-- The second snapshot reads the complement of the XOR of two adjacent hidden input bits. -/
theorem repeatedMiddleRead_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {copies : Nat} (state : MiddleRowState copies) (index : Nat) :
    repeatedMiddleRead rule state index = !(Bool.xor (state.val.testBit index) (state.val.testBit (index+1))) := by
  by_cases inside : index < copies
  · let slot : Fin copies := ⟨index,inside⟩
    rw [repeatedMiddleRead, if_pos inside]
    have physical := evolve_local rule 2 (repeatedMiddle_agree state slot)
    change evolve rule 2 (repeatedMiddleInitial state) (middleFeedbackOffset index+2,0) = _ at physical
    rw [physical, evolve_shift]
    have centered : sub (middleFeedbackOffset index+2,0) (middleFeedbackOffset index,0) = (2,0) := by
      apply Prod.ext <;> simp [sub] <;> omega
    rw [shift, centered]
    rw [middleFeedbackWindow_read rule supported]
    by_cases more : index+1 < copies
    · simp [slot, more]
    · have absent := middleMask_outside state (by omega : copies ≤ index+1)
      simp [slot, more, absent]
  · have left := middleMask_outside state (by omega : copies ≤ index)
    have right := middleMask_outside state (by omega : copies ≤ index+1)
    simp [repeatedMiddleRead, inside, left, right]

/-- Recover the hidden state from right to left, starting with a dead bit beyond its end. -/
def repeatedMiddleDecode (observed : Nat → Bool) : Nat → Nat → Bool
  | 0, _ => false
  | steps+1, index => Bool.xor (!observed index) (repeatedMiddleDecode observed steps (index+1))

theorem repeatedMiddleDecode_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {copies : Nat} (state : MiddleRowState copies) (steps index : Nat) (covers : copies ≤ index+steps) :
    repeatedMiddleDecode (repeatedMiddleRead rule state) steps index = state.val.testBit index := by
  induction steps generalizing index with
  | zero => exact (middleMask_outside state (by omega)).symm
  | succ steps ih =>
    rw [repeatedMiddleDecode, repeatedMiddleRead_exact rule supported,
      ih (index+1) (by omega), Bool.not_not]
    cases state.val.testBit index <;> cases state.val.testBit (index+1) <;> decide

/-- All 2^copies continuations must be kept distinct even though the entire time-one visible
    snapshot is the same for every state in this physically reachable family. -/
theorem repeatedMiddle_code_minimum (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {copies classes : Nat} (encode : MiddleRowState copies → Fin classes)
    (keeps : ∀ a b, encode a = encode b → ∀ index < copies,
      repeatedMiddleRead rule a index = repeatedMiddleRead rule b index) : 2^copies ≤ classes := by
  apply finCode_card_le encode
  intro a b same
  have all : repeatedMiddleRead rule a = repeatedMiddleRead rule b := by
    funext index
    by_cases inside : index < copies
    · exact keeps a b same index inside
    · simp [repeatedMiddleRead, inside]
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro index
  rw [← repeatedMiddleDecode_exact rule supported a copies index (by omega), all,
    repeatedMiddleDecode_exact rule supported b copies index (by omega)]

theorem repeatedMiddle_code_exists_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (copies classes : Nat) :
    (∃ encode : MiddleRowState copies → Fin classes, ∀ a b, encode a = encode b → ∀ index < copies,
      repeatedMiddleRead rule a index = repeatedMiddleRead rule b index) ↔ 2^copies ≤ classes := by
  constructor
  · rintro ⟨encode,keeps⟩
    exact repeatedMiddle_code_minimum rule supported encode keeps
  · intro enough
    let encode (state : MiddleRowState copies) : Fin classes := ⟨state.val, Nat.lt_of_lt_of_le state.isLt enough⟩
    refine ⟨encode,fun a b same => ?_⟩
    have values : (encode a).val = (encode b).val := congrArg Fin.val same
    have equal : a = b := Fin.ext values
    subst b
    exact fun _ _ => rfl

end CVLab

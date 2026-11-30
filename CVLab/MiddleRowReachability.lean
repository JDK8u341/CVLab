import CVLab.MiddleRowBirthPaths
import CVLab.GuardedRowWindows

namespace CVLab

private theorem columnHeight_split (height : MiddleColumnHeight) :
    bit (decide (1 ≤ height.val)) + bit (decide (2 ≤ height.val)) = height.val :=
  (by decide : ∀ h : Fin 3, bit (decide (1 ≤ h.val)) + bit (decide (2 ≤ h.val)) = h.val) height

private def middleInputRows (amounts : List MiddleColumnHeight) : (Int → Bool) × (Int → Bool) :=
  let height := finiteRowWord (0 :: 0 :: amounts) (-3) (0 : MiddleColumnHeight)
  (fun x => decide (1 ≤ (height x).val), fun x => decide (2 ≤ (height x).val))

def synthGuardedMiddleRows (word : List Bool) : Option ((Int → Bool) × (Int → Bool)) :=
  (guardedMiddleSolve word).map middleInputRows

/-- Every finite binary middle row is born in one step from a pair of visible rows.
    The same pair realizes it in Life and HighLife and uses just one extra input column
    at either end. The middle row is correct on the entire plane. -/
theorem synthGuardedMiddleRows_correct (word : List Bool) :
    ∃ lower upper : Int → Bool, synthGuardedMiddleRows word = some (lower,upper) ∧
      (∀ x : Int, x < -1 ∨ (word.length : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) → ∀ x : Int,
        step rule (separatedRows lower upper) (x,1) = finiteRowWord word 0 false x := by
  obtain ⟨amounts,solved,path⟩ := guardedMiddleSolve_correct word
  let heights : List MiddleColumnHeight := 0 :: 0 :: amounts
  let height := finiteRowWord heights (-3) (0 : MiddleColumnHeight)
  let lower : Int → Bool := fun x => decide (1 ≤ (height x).val)
  let upper : Int → Bool := fun x => decide (2 ≤ (height x).val)
  have vanishes (x : Int) (outside : x < -1 ∨ (word.length : Int) < x) : height x = 0 :=
    guardedWindowColumns_support 0 word path x outside
  refine ⟨lower,upper,?_,?_,?_⟩
  · simp only [synthGuardedMiddleRows, solved, Option.map_some]
    rfl
  · intro x outside
    simp [lower, upper, vanishes x outside]
  · intro rule supported x
    have count (i : Int) : bit (lower i) + bit (upper i) = (height i).val := columnHeight_split (height i)
    rw [separatedRows_middle_step]
    dsimp only
    rw [count, count, count]
    exact middleBirthEdge_plane rule supported _ _ _ _
      (guardedWindowColumns_exact 0 (by decide) word path x)

theorem guardedMiddle_reachable (word : List Bool) :
    ∃ lower upper : Int → Bool,
      (∀ x : Int, x < -1 ∨ (word.length : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) → ∀ x : Int,
        step rule (separatedRows lower upper) (x,1) = finiteRowWord word 0 false x := by
  obtain ⟨lower,upper,_,supported,replayed⟩ := synthGuardedMiddleRows_correct word
  exact ⟨lower,upper,supported,replayed⟩

theorem finiteRowWord_mask {width : Nat} (state : MiddleRowState width) :
    finiteRowWord (List.ofFn fun i : Fin width => state.val.testBit i.val) 0 false = readBits state.val := by
  funext x
  by_cases nonneg : 0 ≤ x
  · simp only [finiteRowWord, readBits, if_pos nonneg, Int.sub_zero, List.getElem?_ofFn]
    by_cases within : x.toNat < width
    · rw [dif_pos within]
      rfl
    · rw [dif_neg within]
      have bigger : 2^width ≤ 2^x.toNat :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le state.isLt bigger)]
      rfl
  · simp [finiteRowWord, readBits, nonneg]

/-- All 2^width interface states in the exact one-step code are physically reachable as
    middle rows. The visible rows at the next step may be correlated with the reached state. -/
theorem middleRowState_reachable {width : Nat} (state : MiddleRowState width) :
    ∃ lower upper : Int → Bool,
      (∀ x : Int, x < -1 ∨ (width : Int) < x → lower x = false ∧ upper x = false) ∧
      ∀ (rule : Rule), (rule = life ∨ rule = highLife) → ∀ x : Int,
        step rule (separatedRows lower upper) (x,1) = readBits state.val x := by
  let word := List.ofFn fun i : Fin width => state.val.testBit i.val
  obtain ⟨lower,upper,within,replayed⟩ := guardedMiddle_reachable word
  refine ⟨lower,upper,?_,?_⟩
  · simpa [word] using within
  · intro rule supported x
    rw [replayed rule supported x]
    exact congrFun (finiteRowWord_mask state) x

/-- With no input padding, a target consisting of a single born site is impossible. -/
theorem middle_single_needs_padding (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (lower upper : Int → Bool) (outside : ∀ x ≠ 0, lower x = false ∧ upper x = false) :
    step rule (separatedRows lower upper) (0,1) = false := by
  rw [separatedRows_middle_step]
  have west := outside (-1) (by decide)
  have east := outside 1 (by decide)
  simp only [Int.zero_sub, Int.zero_add, west.1, west.2, east.1, east.2, bit, Bool.false_eq_true,
    if_false, Nat.zero_add, Nat.add_zero]
  generalize lower 0 = a
  generalize upper 0 = b
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> decide

end CVLab

import CVLab.RowBits
import CVLab.Stack

namespace CVLab

structure PackedPanel where
  exitCode : Fin 5
  firstRow : Nat
  otherRows : List Nat

namespace PackedPanel

def exit (panel : PackedPanel) : Int := (panel.exitCode.val : Int) - 2

theorem exit_range (panel : PackedPanel) : -2 ≤ panel.exit ∧ panel.exit ≤ 2 := by
  have bound := panel.exitCode.isLt
  unfold exit
  omega

def rows (panel : PackedPanel) : List Nat := panel.firstRow :: panel.otherRows

def height (panel : PackedPanel) : Nat := panel.rows.length

def stride (panel : PackedPanel) : Point := (panel.exit, panel.height)

/-- Row integers use bit zero for column -4. Pad them for displacements at seams. -/
def bits (panel : PackedPanel) (y : Int) : Nat :=
  if 0 ≤ y then (panel.rows[y.toNat]?.getD 0) <<< 4 else 0

def draw (panel : PackedPanel) : Config := fun p => readBits (panel.bits p.2) (p.1 + 8)

theorem bits_outside (panel : PackedPanel) (y : Int) (outside : y < 0 ∨ (panel.height : Int) ≤ y) :
    panel.bits y = 0 := by
  unfold bits
  split
  · have beyond : panel.rows.length ≤ y.toNat := by
      unfold height at outside
      omega
    simp [List.getElem?_eq_none beyond]
  · rfl

theorem bits_padding (panel : PackedPanel) (y : Int) (i : Nat) (padding : i < 4) :
    (panel.bits y).testBit i = false := by
  unfold bits
  split
  · have before : ¬ 4 ≤ i := by omega
    simp only [Nat.testBit_shiftLeft, before, decide_false, Bool.false_and]
  · simp

theorem margin (panel : PackedPanel) (y d : Int) (bound : -2 ≤ d) :
    ∀ j < (-d).toNat, (panel.bits y).testBit j = false := by
  intro j below
  exact panel.bits_padding y j (by omega)

theorem draw_shift (panel : PackedPanel) (d p : Point) (bound : -2 ≤ d.1) :
    shift d panel.draw p = readBits (shiftBits d.1 (panel.bits (p.2 - d.2))) (p.1 + 8) := by
  rw [readBits_shift _ _ _ (panel.margin _ _ bound)]
  have index : p.1 + 8 - d.1 = p.1 - d.1 + 8 := by omega
  simp [shift, draw, sub, index]

theorem shifted_bit_zero (panel : PackedPanel) (d y : Int) (bound : -2 ≤ d) :
    (shiftBits d (panel.bits y)).testBit 0 = false := by
  have sat := readBits_shift d (panel.bits y) 0 (panel.margin y d bound)
  rw [show (0 : Int) - d = -d by omega] at sat
  have zero : readBits (panel.bits y) (-d) = false := by
    unfold readBits
    split
    · exact panel.bits_padding y (-d).toNat (by omega)
    · rfl
  rw [← readBits_nat, ← zero]
  exact sat

def alphabet (panel : Label → PackedPanel) : StackAlphabet Label where
  stride := fun label => (panel label).stride
  draw := fun label => (panel label).draw
  positive := by intro label; simp [stride, height, rows]
  supported := by
    intro label point outside
    rw [draw, bits_outside _ _ outside, readBits_zero]

def seamBits (panel : Label → PackedPanel) (before : Option Label) (head : Label) (after : Option Label)
    (y : Int) : Nat :=
  let middle := panel head
  if y < 0 then
    match before with
    | none => 0
    | some prev => shiftBits (-(panel prev).exit) ((panel prev).bits (y + (panel prev).height))
  else if y < (middle.height : Int) then middle.bits y
  else
    match after with
    | none => 0
    | some next => shiftBits middle.exit ((panel next).bits (y - middle.height))

theorem seamBits_zero (panel : Label → PackedPanel) (before : Option Label) (head : Label) (after : Option Label)
    (y : Int) : (seamBits panel before head after y).testBit 0 = false := by
  unfold seamBits
  dsimp only
  split
  · cases before with
    | none => simp
    | some prev =>
      have bound := (panel prev).exit_range.2
      exact (panel prev).shifted_bit_zero _ _ (by omega)
  · split
    · exact (panel head).bits_padding y 0 (by decide)
    · cases after with
      | none => simp
      | some next => exact (panel next).shifted_bit_zero _ _ (panel head).exit_range.1

theorem seamBits_reads (panel : Label → PackedPanel) (before : Option Label) (head : Label) (after : Option Label)
    (p : Point) : (alphabet panel).window before head after p =
      readBits (seamBits panel before head after p.2) (p.1 + 8) := by
  have noShift (config : Config) : shift (0, 0) config = config := by funext q; simp [shift, sub]
  have negative (prev : Label) : -2 ≤ -(panel prev).exit := by
    have bound := (panel prev).exit_range.2
    omega
  by_cases top : p.2 < 0
  · simp only [StackAlphabet.window, StackAlphabet.input, joinRows, if_pos top, noShift, seamBits]
    cases before with
    | none => simp [StackAlphabet.preceding, emptyConfig]
    | some prev =>
      have result := (panel prev).draw_shift (sub (0,0) (panel prev).stride) p
        (by simpa [sub, stride] using negative prev)
      simpa [StackAlphabet.preceding, alphabet, stride, sub, Int.sub_eq_add_neg] using result
  · simp only [StackAlphabet.window, StackAlphabet.input, joinRows, if_neg top, StackAlphabet.render,
      noShift, seamBits, alphabet, stride, Int.zero_add]
    by_cases middle : p.2 < (panel head).height
    · simp [middle, draw]
    · rw [if_neg middle, if_neg middle]
      cases after with
      | none => simp [StackAlphabet.render, emptyConfig]
      | some next =>
        have translated := (panel next).draw_shift (panel head).stride p (panel head).exit_range.1
        simp only [Option.toList, StackAlphabet.render, joinRows, stride, add, Int.zero_add]
        split
        · exact translated
        · have outside : (panel next).height ≤ p.2 - (panel head).height := by omega
          rw [(panel next).bits_outside _ (Or.inr outside)]
          simp [StackAlphabet.render, emptyConfig, shiftBits]

private theorem filter_count_map (f : α → Bool) (xs : List α) :
    (xs.filter f).length = ((xs.map f).filter id).length := by
  induction xs with
  | nil => rfl
  | cons a rest ih => cases b : f a <;> simp [b, ih]

theorem seamBits_step (panel : Label → PackedPanel) (before : Option Label) (head : Label) (after : Option Label)
    (p : Point) : step life ((alphabet panel).window before head after) p =
      readBits (updateRowBits (seamBits panel before head after (p.2 - 1))
        (seamBits panel before head after p.2) (seamBits panel before head after (p.2 + 1))) (p.1 + 8) := by
  rw [readBits_update _ _ _ _ (seamBits_zero ..) (seamBits_zero ..) (seamBits_zero ..)]
  unfold step neighborCount
  rw [filter_count_map]
  simp only [moore, List.map_cons, List.map_nil, seamBits_reads, add,
    Int.add_zero, Int.zero_add, Int.sub_eq_add_neg, Int.add_assoc, Int.add_comm, Int.add_left_comm]

def checkBand (panel : Label → PackedPanel) (advance : Label → Label) (moveLeft : Label → Bool)
    (before : Option Label) (head : Label) (after : Option Label) : Bool :=
  let row := seamBits panel before head after
  let passes := fun y : Int => updateRowBits (row (y - 1)) (row y) (row (y + 1)) ==
    shiftBits (if moveLeft head then -1 else 0) ((panel (advance head)).bits y)
  ((List.range (panel head).height).all fun y => passes (y : Int)) &&
    (!before.isNone || passes (-1)) && (!after.isNone || passes (panel head).height)

def delta (moveLeft : Label → Bool) (head : Label) : Point := (if moveLeft head then -1 else 0, 0)

theorem checkBand_sound (panel : Label → PackedPanel) (advance : Label → Label) (moveLeft : Label → Bool)
    (before : Option Label) (head : Label) (after : Option Label)
    (check : checkBand panel advance moveLeft before head after = true) :
    (alphabet panel).WindowProof life advance (delta moveLeft) before head after := by
  intro p low high
  let row := seamBits panel before head after
  let passes := fun y : Int => updateRowBits (row (y - 1)) (row y) (row (y + 1)) ==
      shiftBits (if moveLeft head then -1 else 0) ((panel (advance head)).bits y)
  have every : (((List.range (panel head).height).all fun y => passes (y : Int)) &&
      (!before.isNone || passes (-1)) && (!after.isNone || passes (panel head).height)) = true := check
  simp only [Bool.and_eq_true] at every
  have checkedRow : passes p.2 = true := by
    by_cases inner : 0 ≤ p.2 ∧ p.2 < (panel head).height
    · have bound : p.2.toNat < (panel head).height := (Int.toNat_lt inner.1).mpr inner.2
      have found := List.all_eq_true.mp every.1.1 p.2.toNat (List.mem_range.mpr bound)
      rw [Int.toNat_of_nonneg inner.1] at found
      exact found
    · by_cases top : p.2 < 0
      · cases before with
        | none =>
          have atTop : p.2 = -1 := by simp [StackAlphabet.leftHalo] at low; omega
          rw [atTop]
          simpa using every.1.2
        | some prev => simp [StackAlphabet.leftHalo] at low; omega
      · cases after with
        | none =>
          have atBottom : p.2 = (panel head).height := by
            simp [StackAlphabet.bandStop, alphabet, stride] at high
            omega
          rw [atBottom]
          simpa using every.2
        | some next => simp [StackAlphabet.bandStop, alphabet, stride] at high; omega
  rw [seamBits_step]
  have offset : -2 ≤ (delta moveLeft head).1 := by unfold delta; split <;> decide
  rw [show (alphabet panel).draw (advance head) = (panel (advance head)).draw from rfl,
    (panel (advance head)).draw_shift _ _ offset]
  have checked := beq_iff_eq.mp checkedRow
  change updateRowBits (row (p.2 - 1)) (row p.2) (row (p.2 + 1)) =
    shiftBits (if moveLeft head then -1 else 0) ((panel (advance head)).bits p.2) at checked
  rw [checked]
  simp [delta]

end PackedPanel

end CVLab

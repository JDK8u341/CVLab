import CVLab.BoundaryBehavior
import CVLab.FiniteBoard
import CVLab.SeamCounts

namespace CVLab

abbrev InteriorBits (w h : Nat) := Fin (2 ^ (w * h))
abbrev ExteriorColumn (h : Nat) := Fin (2 ^ h)

def stripCell (w h : Nat) (state : InteriorBits w h) : Config := fun p =>
  if inRect (0,0) w h p then state.val.testBit (p.1.toNat + w * p.2.toNat) else false

def readExterior (h : Nat) (input : ExteriorColumn h) (y : Int) : Bool :=
  if 0 ≤ y ∧ y < h then input.val.testBit y.toNat else false

def stripWithInput (w h : Nat) (input : ExteriorColumn h) (state : InteriorBits w h) : Config :=
  selectSites (fun p => p.1 == (w : Int)) (fun p => readExterior h input p.2) (stripCell w h state)

def stripAdvance (rule : Rule) (w h : Nat) (input : ExteriorColumn h) (state : InteriorBits w h) : InteriorBits w h :=
  ⟨packBits (fun i => step rule (stripWithInput w h input state) ((i % w : Nat), (i / w : Nat))) 0 (w * h),
    packBits_bound _ _⟩

def stripSignalAt (w h : Nat) (state : InteriorBits w h) (y : Int) : Nat :=
  let cell := fun z => stripCell w h state ((w : Int) - 1, z)
  tripleCount (cell (y-1)) (cell y) (cell (y+1))

def stripSignal (w h : Nat) (state : InteriorBits w h) : List Nat :=
  (List.range h).map fun (y : Nat) => stripSignalAt w h state (y : Int)

def controlledStrip (rule : Rule) (w h : Nat) : BoundaryMachine (InteriorBits w h) (ExteriorColumn h) (List Nat) where
  advance := stripAdvance rule w h
  emit := stripSignal w h

theorem stripAdvance_cell (rule : Rule) (w h : Nat) (input : ExteriorColumn h) (state : InteriorBits w h)
    (p : Point) (inside : inRect (0,0) w h p) :
    stripCell w h (stripAdvance rule w h input state) p = step rule (stripWithInput w h input state) p := by
  have xLow : 0 ≤ p.1 := inside.1
  have yLow : 0 ≤ p.2 := inside.2.2.1
  have xBound : p.1.toNat < w := (Int.toNat_lt xLow).mpr (by simpa using inside.2.1)
  have yBound : p.2.toNat < h := (Int.toNat_lt yLow).mpr (by simpa using inside.2.2.2)
  have positive : 0 < w := by omega
  have index : p.1.toNat + w * p.2.toNat < w * h := calc
    _ < w + w * p.2.toNat := Nat.add_lt_add_right xBound _
    _ = w * (p.2.toNat + 1) := by rw [Nat.mul_succ, Nat.add_comm]
    _ ≤ w * h := Nat.mul_le_mul_left w yBound
  simp only [stripCell, if_pos inside, stripAdvance, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos index]
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt xBound, Nat.add_mul_div_left _ _ positive,
    Nat.div_eq_of_lt xBound, Nat.zero_add, Int.toNat_of_nonneg xLow, Int.toNat_of_nonneg yLow]

theorem stripSignalAt_is_contribution (w h : Nat) (state : InteriorBits w h) (y : Int) :
    maskedNeighborCount (fun p => decide (p.1 < (w : Int))) (stripCell w h state) ((w : Int), y) =
      stripSignalAt w h state y := by
  have before : (w : Int) + (-1) = (w : Int) - 1 := by omega
  have rowBefore : y + (-1) = y - 1 := by omega
  have left : (w : Int) - 1 < w := by omega
  have right : ¬ ((w : Int) + 1 < w) := by omega
  unfold maskedNeighborCount moore stripSignalAt
  simp only [List.filter_cons, List.filter_nil, add, before, rowBefore, Int.add_zero, left, right,
    decide_true, decide_false, Bool.true_and, Bool.false_and, Int.lt_irrefl]
  cases a : stripCell w h state ((w : Int)-1, y-1) <;> cases b : stripCell w h state ((w : Int)-1, y) <;>
    cases c : stripCell w h state ((w : Int)-1, y+1) <;> simp [a,b,c,tripleCount,bit]

def exteriorSignalAt (h : Nat) (input : ExteriorColumn h) (y : Int) : Nat :=
  tripleCount (readExterior h input (y - 1)) (readExterior h input y) (readExterior h input (y + 1))

theorem step_with_exterior_counts (rule : Rule) (w h : Nat) (input : ExteriorColumn h)
    (state : InteriorBits w h) (point : Point) (inside : inRect (0,0) w h point) :
    step rule (stripWithInput w h input state) point = rule (stripCell w h state point)
      (neighborCount (stripCell w h state) point +
        if point.1 + 1 = w then exteriorSignalAt h input point.2 else 0) := by
  have xUpper : point.1 < (w : Int) := by simpa using inside.2.1
  have center : ¬ (point.1 = (w : Int)) := by omega
  have readCurrent : stripWithInput w h input state point = stripCell w h state point := by
    simp [stripWithInput, selectSites, center]
  have unchanged : maskedNeighborCount (fun q => !(q.1 == (w : Int))) (stripCell w h state) point =
      neighborCount (stripCell w h state) point := by
    unfold maskedNeighborCount neighborCount
    apply congrArg List.length
    apply List.filter_congr
    intro d _
    by_cases outside : (add point d).1 = (w : Int)
    · have zero : stripCell w h state (add point d) = false := by
        have notIn : ¬ inRect (0,0) w h (add point d) := by simp [outside]
        exact if_neg notIn
      simp [outside, zero]
    · simp [outside]
  have contribution : maskedNeighborCount (fun p => p.1 == (w : Int)) (fun p => readExterior h input p.2) point =
      if point.1 + 1 = w then exteriorSignalAt h input point.2 else 0 := by
    have previous : point.1 + (-1) ≠ (w : Int) := by omega
    have rowPrevious : point.2 + (-1) = point.2 - 1 := by omega
    unfold maskedNeighborCount moore exteriorSignalAt
    by_cases atEdge : point.1 + 1 = (w : Int)
    · simp only [if_pos atEdge, List.filter_cons, List.filter_nil, add, atEdge, previous, rowPrevious,
        Int.add_zero, center, beq_iff_eq, Bool.false_and, Bool.true_and, if_false, beq_self_eq_true]
      cases a : readExterior h input (point.2 - 1) <;> cases b : readExterior h input point.2 <;>
        cases c : readExterior h input (point.2 + 1) <;> simp [a,b,c,previous,center,tripleCount,bit]
    · simp [List.filter_cons, List.filter_nil, add, atEdge, previous, center]
  rw [step, readCurrent, stripWithInput, neighborCount_select, unchanged, contribution, Nat.add_comm]

theorem stripAdvance_uses_exterior_counts (rule : Rule) (w h : Nat) (a b : ExteriorColumn h)
    (counts : ∀ y : Int, 0 ≤ y → y < h → exteriorSignalAt h a y = exteriorSignalAt h b y)
    (state : InteriorBits w h) : stripAdvance rule w h a state = stripAdvance rule w h b state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases validIndex : i < w * h
  · have positive : 0 < w := by
      cases w with
      | zero => simp at validIndex
      | succ w => simp
    have xInside := Nat.mod_lt i positive
    have yInside : i / w < h := (Nat.div_lt_iff_lt_mul positive).mpr (by simpa [Nat.mul_comm] using validIndex)
    let p : Point := ((i % w : Nat), (i / w : Nat))
    have inside : inRect (0,0) w h p := by
      change 0 ≤ ((i % w : Nat) : Int) ∧ ((i % w : Nat) : Int) < 0 + ↑w ∧
        0 ≤ ((i / w : Nat) : Int) ∧ ((i / w : Nat) : Int) < 0 + ↑h
      exact ⟨Int.ofNat_zero_le _, by simpa only [Int.zero_add, Int.ofNat_lt] using xInside,
        Int.ofNat_zero_le _, by simpa only [Int.zero_add, Int.ofNat_lt] using yInside⟩
    have agreement : step rule (stripWithInput w h a state) p = step rule (stripWithInput w h b state) p := by
      rw [step_with_exterior_counts _ _ _ _ _ _ inside, step_with_exterior_counts _ _ _ _ _ _ inside,
        counts p.2 inside.2.2.1 (by simpa using inside.2.2.2)]
    simpa only [stripAdvance, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos validIndex] using agreement
  · simp [stripAdvance, testBit_packBits, validIndex]

end CVLab

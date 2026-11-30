import CVLab.Locality

namespace CVLab

def separatedRows (lower upper : Int → Bool) : Config := fun p =>
  if p.2 = 0 then lower p.1 else if p.2 = 2 then upper p.1 else false

theorem separatedRows_step_lower (rule : Rule) (lower upper other : Int → Bool)
    (p : Point) (atLower : p.2 = 0) :
    step rule (separatedRows lower upper) p = step rule (separatedRows lower other) p := by
  apply step_local
  intro q near
  have away : q.2 ≠ 2 := by omega
  simp [separatedRows, away]

theorem separatedRows_step_upper (rule : Rule) (lower other upper : Int → Bool)
    (p : Point) (atUpper : p.2 = 2) :
    step rule (separatedRows lower upper) p = step rule (separatedRows other upper) p := by
  apply step_local
  intro q near
  have away : q.2 ≠ 0 := by omega
  simp [separatedRows, away]

private def three (x : Int) : Bool := decide (0 ≤ x ∧ x ≤ 2)
private def singletonRow (x : Int) : Bool := decide (x = 0)
private def emptyRow (_ : Int) : Bool := false

theorem separatedRows_mixedDifference (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let observe := fun lower upper => evolve rule 2 (separatedRows lower upper) (2,0)
    Bool.xor (Bool.xor (observe three singletonRow) (observe three emptyRow))
      (Bool.xor (observe emptyRow singletonRow) (observe emptyRow emptyRow)) = true := by
  rcases supported with rfl | rfl <;> decide

private theorem singletonUpper_matches_empty (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (x : Int) :
    step rule (separatedRows emptyRow singletonRow) (x,2) =
      step rule (separatedRows emptyRow emptyRow) (x,2) := by
  by_cases close : -1 ≤ x ∧ x ≤ 1
  · have positions : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    rcases supported with rfl | rfl <;> rcases positions with rfl | rfl | rfl <;> decide
  · apply step_local
    intro q near
    have away : q.1 ≠ 0 := by omega
    simp [separatedRows, emptyRow, singletonRow, away]

/-- Both entire row snapshots can agree after one step while a row observation later diverges.
    Free exterior cells can therefore carry information absent from both slots' current states. -/
theorem separatedRows_hiddenExterior (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let withSingleton := separatedRows three singletonRow
    let withoutSingleton := separatedRows three emptyRow
    (∀ p : Point, p.2 = 0 ∨ p.2 = 2 →
      step rule withSingleton p = step rule withoutSingleton p) ∧
    evolve rule 2 withSingleton (2,0) ≠ evolve rule 2 withoutSingleton (2,0) := by
  dsimp only
  constructor
  · intro p row
    rcases row with lower | upper
    · exact separatedRows_step_lower rule _ _ _ _ lower
    · calc
        step rule (separatedRows three singletonRow) p =
          step rule (separatedRows emptyRow singletonRow) p :=
            separatedRows_step_upper rule _ _ _ _ upper
        _ = step rule (separatedRows emptyRow emptyRow) p := by
          cases p with
          | mk x y =>
            change y = 2 at upper
            subst y
            exact singletonUpper_matches_empty rule supported x
        _ = step rule (separatedRows three emptyRow) p :=
          (separatedRows_step_upper rule _ _ _ _ upper).symm
  · rcases supported with rfl | rfl <;> decide

end CVLab

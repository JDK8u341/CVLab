import CVLab.Locality

namespace CVLab

abbrev Column := Int → Bool
abbrev ColumnTrace := Nat → Int → Column

def fromColumns (columns : Int → Column) : Config := fun p => columns p.1 p.2

def columnWindow (left middle right : Column) : Config := fun p =>
  if p.1 = -1 then left p.2
  else if p.1 = 0 then middle p.2
  else if p.1 = 1 then right p.2
  else false

def columnStep (r : Rule) (left middle right : Column) : Column :=
  fun y => step r (columnWindow left middle right) (0, y)

theorem step_columns (r : Rule) (columns : Int → Column) (x y : Int) :
    step r (fromColumns columns) (x, y) =
      columnStep r (columns (x - 1)) (columns x) (columns (x + 1)) y := by
  have window : agreeWithin 1 (0, y) (shift (-x, 0) (fromColumns columns))
      (columnWindow (columns (x - 1)) (columns x) (columns (x + 1))) := by
    intro p near
    have positions : p.1 = -1 ∨ p.1 = 0 ∨ p.1 = 1 := by omega
    rcases positions with left | middle | right
    · have col : -1 - -x = x - 1 := by omega
      simp [shift, sub, fromColumns, columnWindow, left, col]
    · simp [shift, sub, fromColumns, columnWindow, middle]
    · have col : 1 - -x = x + 1 := by omega
      simp [shift, sub, fromColumns, columnWindow, right, col]
  have localStep := step_local r window
  rw [step_shift] at localStep
  simpa [shift, sub, columnStep] using localStep

def legalTrace (r : Rule) (period : Nat) (dy : Int) (trace : ColumnTrace) : Prop :=
  (∀ t, t < period → ∀ x y,
    columnStep r (trace t (x - 1)) (trace t x) (trace t (x + 1)) y = trace (t + 1) x y) ∧
  (∀ x y, trace period x y = trace 0 x (y - dy))

theorem trace_evolves (r : Rule) {period : Nat} {dy : Int} {trace : ColumnTrace}
    (legal : legalTrace r period dy trace) (t : Nat) (bound : t ≤ period) :
    fromColumns (trace t) = evolve r t (fromColumns (trace 0)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have ht : t < period := by omega
    simp only [evolve, ← ih (Nat.le_of_lt ht)]
    funext p
    rcases p with ⟨x, y⟩
    rw [step_columns]
    exact (legal.1 t ht x y).symm

theorem legalTrace_iff_returns (r : Rule) (period : Nat) (dy : Int) (initial : Config) :
    (∃ trace, fromColumns (trace 0) = initial ∧ legalTrace r period dy trace) ↔
      returns r period (0, dy) initial := by
  constructor
  · rintro ⟨trace, start, legal⟩
    unfold returns
    rw [← start, ← trace_evolves r legal period (Nat.le_refl _)]
    funext p
    simpa [fromColumns, shift, sub] using legal.2 p.1 p.2
  · intro handle
    let trace : ColumnTrace := fun t x y => evolve r t initial (x, y)
    refine ⟨trace, rfl, ?_⟩
    constructor
    · intro t _ x y
      exact (step_columns r (trace t) x y).symm
    · intro x y
      have whole := congrFun handle (x, y)
      simpa [trace, evolve, shift, sub] using whole

theorem finite_strip_checks_iff (r : Rule) (quiescent : r false 0 = false)
    (origin : Point) (w h period : Nat) (dy : Int) (trace : ColumnTrace)
    (fits : ∀ t, t < period → deadOutside (fromColumns (trace t)) origin w h)
    (closes : ∀ x y, trace period x y = trace 0 x (y - dy)) :
    (∀ t, t < period →
      deadOutside (fromColumns (trace (t + 1))) (expandOrigin origin) (w + 2) (h + 2) ∧
      checkRect (expandOrigin origin) (w + 2) (h + 2)
        (fun p => columnStep r (trace t (p.1 - 1)) (trace t p.1) (trace t (p.1 + 1)) p.2)
        (fromColumns (trace (t + 1))) = true) ↔
      legalTrace r period dy trace := by
  have updated (t : Nat) :
      (fun p : Point => columnStep r (trace t (p.1 - 1)) (trace t p.1)
        (trace t (p.1 + 1)) p.2) = step r (fromColumns (trace t)) := by
    funext p
    exact (step_columns r (trace t) p.1 p.2).symm
  constructor
  · intro check
    refine ⟨?_, closes⟩
    intro t bound x y
    obtain ⟨targetSupport, valid⟩ := check t bound
    rw [updated] at valid
    have transition := (checkRect_iff_eq
      (step_dead_outside r quiescent (fits t bound)) targetSupport).mp valid
    rw [← step_columns, transition]
    rfl
  · intro legal t bound
    have transition : step r (fromColumns (trace t)) = fromColumns (trace (t + 1)) := by
      funext p
      rw [step_columns]
      exact legal.1 t bound p.1 p.2
    have support := step_dead_outside r quiescent (fits t bound)
    have targetSupport := transition ▸ support
    refine ⟨targetSupport, ?_⟩
    rw [updated]
    exact (checkRect_iff_eq support targetSupport).mpr transition

end CVLab

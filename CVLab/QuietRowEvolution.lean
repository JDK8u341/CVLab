import CVLab.IsolatedMiddleOutputs

namespace CVLab

def threeIdenticalRows (row : Int → Bool) : Config := middleRows row row row

def rowEndpoints (row : Int → Bool) (x : Int) : Bool :=
  row x && Bool.xor (row (x-1)) (row (x+1))

/-- The next visible row retains the ends of runs of length at least two. -/
theorem threeRows_visible_one (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (x : Int) :
    step rule (threeIdenticalRows row) (x,0) = rowEndpoints row x ∧
      step rule (threeIdenticalRows row) (x,2) = rowEndpoints row x := by
  rw [threeIdenticalRows, middleRows_step_lower, middleRows_step_upper]
  unfold rowEndpoints
  have eval (a b c : Bool) : rule b (bit a + bit c + bit a + bit b + bit c) = (b && Bool.xor a c) := by
    rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide
  exact ⟨eval ..,eval ..⟩

private def fiveColumns (a b c d e : Bool) (x : Int) : Bool :=
  if x = -2 then a else if x = -1 then b else if x = 0 then c
  else if x = 1 then d else if x = 2 then e else false

private abbrev gapWindow (a b c d e : Bool) : Prop :=
  (c = true → b = false → a = false) ∧
  (d = true → c = false → b = false ∧ a = false) ∧
  (e = true → d = false → c = false ∧ b = false)

set_option maxRecDepth 20000 in
private theorem fiveColumns_read (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c d e : Bool) (safe : gapWindow a b c d e) :
    evolve rule 2 (threeIdenticalRows (fiveColumns a b c d e)) (0,0) = c ∧
      evolve rule 2 (threeIdenticalRows (fiveColumns a b c d e)) (0,2) = c := by
  have checked (r : Rule) (choice : r = life ∨ r = highLife) :
      ∀ a b c d e : Bool, gapWindow a b c d e →
        evolve r 2 (threeIdenticalRows (fiveColumns a b c d e)) (0,0) = c ∧
        evolve r 2 (threeIdenticalRows (fiveColumns a b c d e)) (0,2) = c := by
    rcases choice with rfl | rfl <;> decide +kernel
  exact checked rule supported a b c d e safe

private theorem gapWindow_safe (row : Int → Bool) (safe : ShortGapFree row) (x : Int) :
    gapWindow (row (x-2)) (row (x-1)) (row x) (row (x+1)) (row (x+2)) := by
  have left : x-1-1 = x-2 := by omega
  have right : x+1-2 = x-1 := by omega
  have farRight : x+1+1 = x+2 := by omega
  refine ⟨?_,safe x,?_⟩
  · intro on off
    have recent := (safe (x-1) (by simpa only [Int.sub_add_cancel] using on) off).1
    rwa [left] at recent
  · intro later off
    have recent := safe (x+1) (by rwa [farRight]) off
    rwa [Int.add_sub_cancel,right] at recent

private theorem threeRows_fiveColumns_agree (row : Int → Bool) (x y : Int) :
    agreeWithin 2 (x,y) (threeIdenticalRows row)
      (shift (x,0) (threeIdenticalRows (fiveColumns (row (x-2)) (row (x-1)) (row x) (row (x+1)) (row (x+2))))) := by
  intro p near
  have sameColumn : fiveColumns (row (x-2)) (row (x-1)) (row x) (row (x+1)) (row (x+2)) (p.1-x) = row p.1 := by
    let k := p.1
    have allowed : k = x-2 ∨ k = x-1 ∨ k = x ∨ k = x+1 ∨ k = x+2 := by dsimp [k]; omega
    change fiveColumns (row (x-2)) (row (x-1)) (row x) (row (x+1)) (row (x+2)) (k-x) = row k
    rcases allowed with loc | loc | loc | loc | loc
    · rw [loc, show x-2-x = -2 by omega]; rfl
    · rw [loc, show x-1-x = -1 by omega]; rfl
    · rw [loc, Int.sub_self]; rfl
    · rw [loc, show x+1-x = 1 by omega]; rfl
    · rw [loc, show x+2-x = 2 by omega]; rfl
  simp only [threeIdenticalRows, shift, sub, Int.sub_zero, middleRows, sameColumn]

/-- On the exact reachable language, two further generations return both visible rows
    to their original values. The full planar state may retain additional information. -/
theorem threeRows_visible_two (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (row : Int → Bool) (safe : ShortGapFree row) (x : Int) :
    evolve rule 2 (threeIdenticalRows row) (x,0) = row x ∧
      evolve rule 2 (threeIdenticalRows row) (x,2) = row x := by
  have saved := fiveColumns_read rule supported _ _ _ _ _ (gapWindow_safe row safe x)
  constructor
  · rw [evolve_local rule 2 (threeRows_fiveColumns_agree row x 0), evolve_shift]
    simpa [shift,sub] using saved.1
  · rw [evolve_local rule 2 (threeRows_fiveColumns_agree row x 2), evolve_shift]
    simpa [shift,sub] using saved.2

end CVLab

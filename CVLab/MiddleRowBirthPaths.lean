import CVLab.MiddleRowInterface
import CVLab.WindowPreimage

namespace CVLab

abbrev MiddleColumnHeight := Fin 3
abbrev MiddleBirthPair := MiddleColumnHeight × MiddleColumnHeight

/-- A common transition for Life and HighLife. Count six is excluded so the same word
    and witness work for both rules. -/
def middleBirthEdge (a b c : MiddleColumnHeight) (label : Bool) : Bool :=
  let total := a.val + b.val + c.val
  !(total == 6) && ((total == 3) == label)

theorem middleBirthEdge_plane (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : MiddleColumnHeight) (label : Bool) (edge : middleBirthEdge a b c label = true) :
    rule false (a.val + b.val + c.val) = label := by
  rcases supported with rfl | rfl
  · exact (by decide : ∀ (a b c : Fin 3) (label : Bool), middleBirthEdge a b c label = true →
      life false (a.val + b.val + c.val) = label) a b c label edge
  · exact (by decide : ∀ (a b c : Fin 3) (label : Bool), middleBirthEdge a b c label = true →
      highLife false (a.val + b.val + c.val) = label) a b c label edge

abbrev MiddleBirthPath := WindowPath middleBirthEdge
abbrev middleBirthAdvance := windowAdvance middleBirthEdge
abbrev middleBirthRun := windowRun middleBirthEdge
abbrev middleBirthSolve := windowSolve middleBirthEdge
abbrev guardedMiddleLabels := guardedWindowWord

private def middleBirthPools : List (List MiddleBirthPair) :=
  [94,126,182,190,222,246,248,250,252,254,351,383,447,504,507,509,511].map (windowMaskPairs 3)

set_option maxRecDepth 20000 in
private theorem middleBirthPools_verified :
    windowPoolsCheck middleBirthEdge 0 middleBirthPools = true := by decide +kernel

abbrev guardedMiddleSolve := guardedWindowSolve middleBirthEdge 0

theorem guardedMiddleSolve_correct (word : List Bool) :
    ∃ amounts, guardedMiddleSolve word = some amounts ∧
      MiddleBirthPath (0,0) (guardedMiddleLabels word) amounts (0,0) :=
  guardedWindowSolve_correct middleBirthEdge 0 middleBirthPools_verified word

/-- One dead guard on each side does not suffice for a single born cell. -/
theorem middle_single_no_narrow_path (amounts : List MiddleColumnHeight) :
    ¬ MiddleBirthPath (0,0) [false,true,false] amounts (0,0) := by
  intro path
  have impossible : ((0,0) : MiddleBirthPair) ∉ middleBirthRun [(0,0)] [false,true,false] := by decide
  exact impossible (path.end_mem _ (by simp))

end CVLab

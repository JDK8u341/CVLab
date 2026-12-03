import CVLab.Hickerson

namespace CVLab.Hickerson.OpenDynamics

/-- The input fills both one-panel boundary contexts. Only the rows of the
    specified open fragment are to be read from the output. -/
def surrounded (origin : Point) (before after : Option Label) (a : Label) (xs : List Label) : Config :=
  alphabet.input before origin a (xs ++ after.toList)

def End (a : Label) (xs : List Label) : Label :=
  (a::xs).getLast (by simp)

theorem step_rows (origin : Point) (before after : Option Label) (a : Label) (xs : List Label)
    (start : Before before a) (path : adjacent edge (a::xs))
    (finish : After (End a xs) after) (p : Point)
    (low : origin.2 ≤ p.2)
    (high : p.2 < origin.2 + stackHeight alphabet.stride (a::xs)) :
    step life (surrounded origin before after a xs) p =
      alphabet.render (add origin (anchorShift a)) ((a::xs).map advance) p := by
  have flat (t : Label) : (anchorShift t).2 = 0 := rfl
  induction xs generalizing origin a before with
  | nil =>
    have inside : p.2 < origin.2 + (alphabet.stride a).2 := by
      simpa [stackHeight] using high
    have cert := window_sound a before after start finish
    have inputEq : surrounded origin before after a [] = shift origin (alphabet.window before a after) := by
      change alphabet.input before origin a after.toList = _
      rw [StackAlphabet.window,alphabet.input_shift]
    rw [inputEq,step_shift]
    have value := cert (sub p origin) (by
      unfold StackAlphabet.leftHalo sub
      split <;> omega) (by
      unfold StackAlphabet.bandStop sub
      split <;> omega)
    have cut : (add origin (anchorShift a)).2 + (alphabet.stride (advance a)).2 =
        origin.2 + (alphabet.stride a).2 := by simp [add,flat,sameHeight]
    simpa [StackAlphabet.render,joinRows,cut,inside,shift,sub,add,flat,sameHeight,Int.sub_sub] using value
  | cons b xs ih =>
    by_cases inside : p.2 < origin.2 + (alphabet.stride a).2
    · let source := (b::xs) ++ after.toList
      have localMatch : agreeWithin 1 p (surrounded origin before after a (b::xs))
          (shift origin (alphabet.window before a (some b))) := by
        intro q near
        exact alphabet.input_window before origin a source q (by
          change q.2 < origin.2 + alphabet.bandStop a (some b) + 1
          simp only [StackAlphabet.bandStop,Option.isNone_some,if_false]
          omega)
      rw [step_local life localMatch,step_shift]
      have value := window_sound a before (some b) start path.1 (sub p origin) (by
        unfold StackAlphabet.leftHalo sub
        split <;> omega) (by simpa [StackAlphabet.bandStop,sub] using (show p.2-origin.2 < (alphabet.stride a).2 by omega))
      have cut : (add origin (anchorShift a)).2 + (alphabet.stride (advance a)).2 =
          origin.2 + (alphabet.stride a).2 := by simp [add,flat,sameHeight]
      simpa [StackAlphabet.render,joinRows,cut,inside,shift,sub,add,flat,sameHeight,Int.sub_sub] using value
    · let nextOrigin := add origin (alphabet.stride a)
      have matchTail : agreeWithin 1 p (surrounded origin before after a (b::xs))
          (surrounded nextOrigin (some a) after b xs) := by
        intro q near
        exact alphabet.input_suffix before origin a b (xs ++ after.toList) q (by omega)
      have highTail : p.2 < nextOrigin.2 + stackHeight alphabet.stride (b::xs) := by
        simpa [nextOrigin,stackHeight,add,Int.add_assoc] using high
      rw [step_local life matchTail,ih nextOrigin (some a) b path.1 path.2 finish (by dsimp [nextOrigin,add]; omega) highTail]
      have shiftSeam : add (add origin (anchorShift a)) (alphabet.stride (advance a)) =
          add nextOrigin (anchorShift b) := by
        have eq := (edgePhaseAndShift a b path.1).2
        simpa [add,Int.add_assoc,nextOrigin] using congrArg (add origin) eq
      have cut : (add origin (anchorShift a)).2 + (alphabet.stride (advance a)).2 =
          origin.2 + (alphabet.stride a).2 := by simp [add,flat,sameHeight]
      simp only [List.map_cons,StackAlphabet.render,joinRows,cut,if_neg inside,shiftSeam]

end CVLab.Hickerson.OpenDynamics

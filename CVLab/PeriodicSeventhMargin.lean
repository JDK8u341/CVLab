import CVLab.PeriodicSeventhSupport
import CVLab.PeriodicFifthPhases

namespace CVLab.PeriodicColumns

namespace SeventhTerminal

/-- Trim the greatest common number of completed, wide cycles. Either
    at most 50 live columns remain or the reduced clock is at most 16. -/
private theorem reduce (high : Bool) (a : Int) (w t : Nat) (positive : 0 < w)
    (late : 13 ≤ t) :
    ∃ s : Nat, s % 4 = 0 ∧ 2*s < w ∧ 13 ≤ t-s ∧ (w-2*s ≤ 50 ∨ t-s ≤ 16) ∧
      seventhReplay (planarRule high) (liveInterval a (a+w-1)) t =
        seventhReplay (planarRule high) (liveInterval (a+s) (a+s+(w-2*s : Nat)-1)) (t-s) := by
  by_cases small : w ≤ 50
  · exact ⟨0,rfl,by omega,by omega,Or.inl (by omega),by simp⟩
  let c := min ((w-19)/8) ((t-1)/4)
  have room : a+18+8*(c : Int) ≤ a+w-1 := by dsimp [c]; omega
  have passed : 4*c+1 ≤ t := by dsimp [c]; omega
  have large : 3 ≤ c := by dsimp [c]; omega
  let s := 4*(c-min 3 c)
  have skip : s = 4*(c-3) := by simp [s,Nat.min_eq_left large]
  have bound : w-2*s ≤ 50 ∨ t-s ≤ 16 := by
    rw [skip]
    dsimp [c]
    omega
  refine ⟨s,by omega,by omega,by omega,bound,?_⟩
  rw [show a+s+(w-2*s : Nat)-1 = a+w-1-s by omega]
  exact seventhReplay_trim high a (a+w-1) c t room passed

private theorem bounded_support (high : Bool) (a : Int) (w t : Nat) (x : Int)
    (small : w ≤ 50 ∨ t ≤ 16)
    (lit : (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).2 x = true) :
    a+t-9 ≤ x ∧ x ≤ a+w-1-t+9 := by
  by_cases short : w ≤ 50
  · exact support high a w t x short lit
  constructor
  · apply Int.le_of_not_gt
    intro far
    have eq := seventh_congr high (liveInterval a (a+w-1)) (liveInterval a (a+50-1)) t x
      (fun _ _ _ => by simp only [liveInterval,decide_eq_decide]; omega)
    have h := support high a 50 t x (by decide) ((congrArg SeventhColumn.seventh eq).symm.trans lit)
    omega
  · apply Int.le_of_not_gt
    intro far
    let b := a+w-50
    have eq := seventh_congr high (liveInterval a (a+w-1)) (liveInterval b (b+50-1)) t x
      (fun _ _ _ => by simp only [liveInterval,decide_eq_decide,b]; omega)
    have h := support high b 50 t x (by decide) ((congrArg SeventhColumn.seventh eq).symm.trans lit)
    dsimp [b] at h
    omega

private theorem bounded_edge (high : Bool) (a : Int) (w t : Nat) (late : 13 ≤ t)
    (small : w ≤ 50 ∨ t ≤ 16) :
    (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).2 (a+w+8-t) =
      pulse high w t := by
  by_cases short : w ≤ 50
  · exact edge high a w t short late
  let b := a+w-50
  have eq := seventh_congr high (liveInterval a (a+w-1)) (liveInterval b (b+50-1)) t (a+w+8-t)
    (fun _ _ _ => by simp only [liveInterval,decide_eq_decide,b]; omega)
  have atRight := congrArg SeventhColumn.seventh eq
  change _ = (seventhReplay _ _ _).2 (a+w+8-t) at atRight
  have read := edge high b 50 t (by decide) late
  rw [show b+((50 : Nat) : Int)+8-t = a+w+8-t by dsimp [b]; omega] at read
  refine atRight.trans (read.trans ?_)
  cases high <;> simp only [pulse,decide_eq_decide,Bool.false_eq_true,if_false,if_true] <;> omega

/-- At late ages a live seventh-line cell lies at distance at least
    t-9 from either end of the original interval. -/
theorem interval_support (high : Bool) (a : Int) (w t : Nat) (x : Int)
    (positive : 0 < w) (late : 13 ≤ t)
    (lit : (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).2 x = true) :
    a+t-9 ≤ x ∧ x ≤ a+w-1-t+9 := by
  obtain ⟨s,_,room,clock,bound,eq⟩ := reduce high a w t positive late
  rw [eq] at lit
  have h := bounded_support high (a+s) (w-2*s) (t-s) x bound lit
  omega

/-- An exact formula for the extreme right site of an isolated run.
    Both the residue and 2*t-w are unchanged by the common trim. -/
theorem interval_edge (high : Bool) (a : Int) (w t : Nat)
    (positive : 0 < w) (late : 13 ≤ t) :
    (seventhReplay (planarRule high) (liveInterval a (a+w-1)) t).2 (a+w+8-t) =
      pulse high w t := by
  obtain ⟨s,phase,room,clock,bound,eq⟩ := reduce high a w t positive late
  rw [eq,show a+w+8-t = a+s+(w-2*s : Nat)+8-(t-s : Nat) by omega,
    bounded_edge high (a+s) (w-2*s) (t-s) clock bound]
  cases high <;> simp only [pulse,decide_eq_decide,Bool.false_eq_true,if_false,if_true] <;> omega

end SeventhTerminal
end CVLab.PeriodicColumns

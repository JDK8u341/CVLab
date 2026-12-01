import CVLab.OneColumnRunGrammar

namespace CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

/-- Return a finite eastern column of length request height plus twice the
    observation time. Its first row is at origin minus observation time. -/
def solve (time : Nat) (requests : List Check) : Option (List Bool) :=
  CVLab.RunPlan.solve (singleTimeModel time) (withHalo time requests)

theorem solve_exact (time : Nat) (requests : List Check) (origin : Int) :
    (solve time requests).isSome = true ↔ Fits time origin requests := by
  rw [← derives_iff_fits time origin requests,derives_iff_finite time origin]
  exact CVLab.RunPlan.solve_exact (singleTimeModel time) _ origin

theorem solve_witness (time : Nat) (requests : List Check) (input : List Bool)
    (solved : solve time requests = some input) (origin : Int) :
    input.length = requests.length+2*time ∧
      checkRows (run time empty (tape (origin-(time : Int)) input)) origin requests = true := by
  have proof := CVLab.RunPlan.solve_witness (singleTimeModel time) _ input solved (origin-(time : Int))
  refine ⟨by
    rw [proof.1]
    simp only [withHalo,List.length_append,List.length_replicate]
    omega,?_⟩
  have checked := proof.2
  change checkRows (run time empty (tape (origin-(time : Int)) input))
    (origin-(time : Int)) (withHalo time requests) = true at checked
  rwa [checkRows_withHalo] at checked

theorem solve_physical (high : Bool) (column : Int) (time : Nat) (origin : Int) (requests : List Check) :
    (solve time requests).isSome = true ↔ PhysicalFits high column time origin requests :=
  (solve_exact time requests origin).trans (fits_iff_physical high column time origin requests)


theorem solve_replays (high : Bool) (column : Int) (time : Nat) (origin : Int)
    (requests : List Check) (input : List Bool) (solved : solve time requests = some input) :
    checkRows (physicalTracks high (installs column (tape (origin-(time : Int)) input)) column time)
      origin requests = true := by
  let east := tape (origin-(time : Int)) input
  have eastBlank (p : Point) (outside : column+1 < p.1) : installs column east p = false := by
    exact if_neg (by omega)
  have westBlank (y : Int) : installs column east (column,y) = false := by
    exact if_neg (by simp; omega)
  rw [tracks_exact high _ column time eastBlank westBlank]
  simpa only [installs,if_pos rfl] using (solve_witness time requests input solved origin).2

end CVLab.CausalColumnSeam.ExteriorCut.BlankWestRuns.Inverse

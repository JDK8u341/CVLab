import CVLab.StencilStrip

namespace CVLab.StencilCompletion

set_option maxRecDepth 16000 in
theorem neighboring_singletons (high : Bool) :
    accepts high [some 0] = true ∧ accepts high [some 1] = true ∧
      accepts high [some 0,some 1] = false := by
  cases high <;> decide +kernel

def obstruction (high : Bool) : Mask × Mask × Mask :=
  if high then (18,511,10) else (2,511,2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 25000000 in
private theorem obstruction_check (high : Bool) :
    let (left,middle,right) := obstruction high
    accepts high [none,some middle,some right] = true ∧
    accepts high [some left,none,some right] = true ∧
    accepts high [some left,some middle,none] = true ∧
    accepts high [some left,some middle,some right] = false := by
  cases high <;> decide +kernel

/-- Every pair of requests can be realized at the original coordinates.
    No single configuration realizes all three requests. -/
theorem obstruction_on_plane (high : Bool) (x : Int) :
    let (left,middle,right) := obstruction high
    (∃ state, Reads high state x [none,some middle,some right]) ∧
    (∃ state, Reads high state x [some left,none,some right]) ∧
    (∃ state, Reads high state x [some left,some middle,none]) ∧
    ¬ (∃ state, Reads high state x [some left,some middle,some right]) := by
  obtain ⟨first,second,third,rejected⟩ := obstruction_check high
  exact ⟨(accepts_iff high x _).mp first,(accepts_iff high x _).mp second,(accepts_iff high x _).mp third,
    fun bad => Bool.noConfusion (((accepts_iff high x _).mpr bad).symm.trans rejected)⟩

end CVLab.StencilCompletion

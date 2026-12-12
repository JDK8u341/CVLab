import CVLab.FrontShortTailCountData

namespace CVLab.FrontSixth.History.ShortTailCount

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase0_rows (high : Bool) (w : Fin 21) :
    checkedRow high 0 w = replayWidth high 0 w := by
  apply fields_injective
  revert w
  cases high <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase0_stamps_false : stamps false 0 = stampCertificate false 0 := by rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase0_stamps_true : stamps true 0 = stampCertificate true 0 := by rfl

end CVLab.FrontSixth.History.ShortTailCount

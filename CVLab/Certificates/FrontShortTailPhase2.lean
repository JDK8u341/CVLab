import CVLab.FrontShortTailCountData

namespace CVLab.FrontSixth.History.ShortTailCount

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase2_rows (high : Bool) (w : Fin 21) :
    checkedRow high 2 w = replayWidth high 2 w := by
  apply fields_injective
  revert w
  cases high <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase2_stamps_false : stamps false 2 = stampCertificate false 2 := by rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase2_stamps_true : stamps true 2 = stampCertificate true 2 := by rfl

end CVLab.FrontSixth.History.ShortTailCount

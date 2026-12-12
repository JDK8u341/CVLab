import CVLab.FrontShortTailCountData

namespace CVLab.FrontSixth.History.ShortTailCount

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase1_rows (high : Bool) (w : Fin 21) :
    checkedRow high 1 w = replayWidth high 1 w := by
  apply fields_injective
  revert w
  cases high <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase1_stamps_false : stamps false 1 = stampCertificate false 1 := by rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase1_stamps_true : stamps true 1 = stampCertificate true 1 := by rfl

end CVLab.FrontSixth.History.ShortTailCount

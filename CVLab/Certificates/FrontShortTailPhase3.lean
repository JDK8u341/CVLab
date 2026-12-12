import CVLab.FrontShortTailCountData

namespace CVLab.FrontSixth.History.ShortTailCount

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase3_rows (high : Bool) (w : Fin 21) :
    checkedRow high 3 w = replayWidth high 3 w := by
  apply fields_injective
  revert w
  cases high <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase3_stamps_false : stamps false 3 = stampCertificate false 3 := by rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem phase3_stamps_true : stamps true 3 = stampCertificate true 3 := by rfl

end CVLab.FrontSixth.History.ShortTailCount

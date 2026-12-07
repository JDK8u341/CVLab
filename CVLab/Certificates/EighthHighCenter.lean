import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private theorem lowerChecked : eighthHighCenterFilteredBlock false = 0 := by decide +kernel
private theorem upperChecked : eighthHighCenterFilteredBlock true = 0 := by decide +kernel

theorem eighth_high_at_fifteen_check (l r : BitVec 13)
    (lValid : erodedInputValid l = true) (rValid : erodedInputValid r = true) :
    (checkEighthGap true 14 13 13 rfl l r).eighth = false :=
  eighth_high_at_fifteen_of_filtered_blocks
    (fun upper => Bool.rec lowerChecked upperChecked upper) l r lValid rValid

end CVLab.PeriodicColumns

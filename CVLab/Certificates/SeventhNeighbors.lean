import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

private theorem life_checked : seventhRightLifeBlock = 0 := by decide +kernel

private theorem high_checked : seventhRightHighBlock = 0 := by decide +kernel

theorem seventh_right_at_eleven_check (l : BitVec 8) (r : BitVec 10) :
    (checkSeventhGap false 10 8 10 rfl l r).seventh = false :=
  seventh_right_at_eleven_of_block life_checked l r

theorem seventh_right_at_thirteen_check (l : BitVec 10) (r : BitVec 12) :
    (checkSeventhGap true 12 10 12 rfl l r).seventh = false :=
  seventh_right_at_thirteen_of_block high_checked l r

end CVLab.PeriodicColumns

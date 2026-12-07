import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

private theorem eighthLifeCenter_checked : eighthLifeCenterBlock = 0 := by decide +kernel

theorem eighth_life_at_eleven_check (l r : BitVec 9)
    (leftSingle : (l.getLsbD 4 && !(l.getLsbD 5) && l.getLsbD 6) = false)
    (rightSingle : (r.getLsbD 2 && !(r.getLsbD 3) && r.getLsbD 4) = false)
    (leftDouble : (l.getLsbD 1 && !(l.getLsbD 2) && !(l.getLsbD 3) && l.getLsbD 4) = false)
    (rightDouble : (r.getLsbD 4 && !(r.getLsbD 5) && !(r.getLsbD 6) && r.getLsbD 7) = false) :
    (checkEighthGap false 10 9 9 rfl l r).eighth = false :=
  eighth_life_at_eleven_of_block eighthLifeCenter_checked l r leftSingle rightSingle leftDouble rightDouble

end CVLab.PeriodicColumns

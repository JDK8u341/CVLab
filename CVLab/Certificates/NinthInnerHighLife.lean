import CVLab.PeriodicNinthSchedule

namespace CVLab.PeriodicColumns

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def highD5Slab : GapLayerSlab := ninthCutSlab true 5

private theorem ninth_high_d5_0_0 :
    gapSlabBlock true highD5Slab 8 9 0 0 = 0 := by decide +kernel

private theorem ninth_high_d5_0_1 :
    gapSlabBlock true highD5Slab 8 9 0 1 = 0 := by decide +kernel

theorem ninth_high_d5_checked : ninthCutCheck true 5 8 9 1 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 ∨ b = 1 := by omega
  rcases left with rfl <;> rcases right with rfl | rfl
  · exact ninth_high_d5_0_0
  · exact ninth_high_d5_0_1

private def highD6Slab : GapLayerSlab := ninthCutSlab true 6

private theorem ninth_high_d6_0_0 :
    gapSlabBlock true highD6Slab 8 9 0 0 = 0 := by decide +kernel

private theorem ninth_high_d6_0_1 :
    gapSlabBlock true highD6Slab 8 9 0 1 = 0 := by decide +kernel

private theorem ninth_high_d6_1_0 :
    gapSlabBlock true highD6Slab 8 9 1 0 = 0 := by decide +kernel

private theorem ninth_high_d6_1_1 :
    gapSlabBlock true highD6Slab 8 9 1 1 = 0 := by decide +kernel

theorem ninth_high_d6_checked : ninthCutCheck true 6 8 9 2 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 ∨ a = 1 := by omega
  have right : b = 0 ∨ b = 1 := by omega
  rcases left with rfl | rfl <;> rcases right with rfl | rfl
  · exact ninth_high_d6_0_0
  · exact ninth_high_d6_0_1
  · exact ninth_high_d6_1_0
  · exact ninth_high_d6_1_1

end CVLab.PeriodicColumns

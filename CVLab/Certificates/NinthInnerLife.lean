import CVLab.PeriodicNinthSchedule

namespace CVLab.PeriodicColumns

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def lifeD5Slab : GapLayerSlab := ninthCutSlab false 5

private theorem ninth_life_d5_0_0 :
    gapSlabBlock false lifeD5Slab 8 9 0 0 = 0 := by decide +kernel

private theorem ninth_life_d5_0_1 :
    gapSlabBlock false lifeD5Slab 8 9 0 1 = 0 := by decide +kernel

theorem ninth_life_d5_checked : ninthCutCheck false 5 8 9 1 2 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 ∨ b = 1 := by omega
  rcases left with rfl <;> rcases right with rfl | rfl
  · exact ninth_life_d5_0_0
  · exact ninth_life_d5_0_1

private def lifeD6Slab : GapLayerSlab := ninthCutSlab false 6

private theorem ninth_life_d6_0_0 :
    gapSlabBlock false lifeD6Slab 8 9 0 0 = 0 := by decide +kernel

theorem ninth_life_d6_checked : ninthCutCheck false 6 8 9 1 1 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 := by omega
  rcases left with rfl <;> rcases right with rfl
  · exact ninth_life_d6_0_0

private def lifeD7Slab : GapLayerSlab := ninthCutSlab false 7

private theorem ninth_life_d7_0_0 :
    gapSlabBlock false lifeD7Slab 8 9 0 0 = 0 := by decide +kernel

private theorem ninth_life_d7_1_0 :
    gapSlabBlock false lifeD7Slab 8 9 1 0 = 0 := by decide +kernel

theorem ninth_life_d7_checked : ninthCutCheck false 7 8 9 2 1 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 ∨ a = 1 := by omega
  have right : b = 0 := by omega
  rcases left with rfl | rfl <;> rcases right with rfl
  · exact ninth_life_d7_0_0
  · exact ninth_life_d7_1_0

private def lifeD8Slab : GapLayerSlab := ninthCutSlab false 8

private theorem ninth_life_d8_0_0 :
    gapSlabBlock false lifeD8Slab 8 9 0 0 = 0 := by decide +kernel

private theorem ninth_life_d8_1_0 :
    gapSlabBlock false lifeD8Slab 8 9 1 0 = 0 := by decide +kernel

theorem ninth_life_d8_checked : ninthCutCheck false 8 8 9 2 1 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 ∨ a = 1 := by omega
  have right : b = 0 := by omega
  rcases left with rfl | rfl <;> rcases right with rfl
  · exact ninth_life_d8_0_0
  · exact ninth_life_d8_1_0

end CVLab.PeriodicColumns

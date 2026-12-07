import CVLab.PeriodicNinthSchedule

namespace CVLab.PeriodicColumns

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def highD1Slab : GapLayerSlab := ninthCutSlab true 1

private theorem ninth_high_d1_0_0 :
    gapSlabBlock true highD1Slab 6 11 0 0 = 0 := by decide +kernel

theorem ninth_high_d1_checked : ninthCutCheck true 1 6 11 1 1 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 := by omega
  rcases left with rfl <;> rcases right with rfl
  · exact ninth_high_d1_0_0

private def highD2Slab : GapLayerSlab := ninthCutSlab true 2

private theorem ninth_high_d2_0_0 :
    gapSlabBlock true highD2Slab 6 10 0 0 = 0 := by decide +kernel

theorem ninth_high_d2_checked : ninthCutCheck true 2 6 10 1 1 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 := by omega
  rcases left with rfl <;> rcases right with rfl
  · exact ninth_high_d2_0_0

private def highD3Slab : GapLayerSlab := ninthCutSlab true 3

private theorem ninth_high_d3_0_0 :
    gapSlabBlock true highD3Slab 7 10 0 0 = 0 := by decide +kernel

theorem ninth_high_d3_checked : ninthCutCheck true 3 7 10 1 1 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 := by omega
  rcases left with rfl <;> rcases right with rfl
  · exact ninth_high_d3_0_0

private def highD4Slab : GapLayerSlab := ninthCutSlab true 4

private theorem ninth_high_d4_0_0 :
    gapSlabBlock true highD4Slab 8 9 0 0 = 0 := by decide +kernel

private theorem ninth_high_d4_0_1 :
    gapSlabBlock true highD4Slab 8 9 0 1 = 0 := by decide +kernel

private theorem ninth_high_d4_0_2 :
    gapSlabBlock true highD4Slab 8 9 0 2 = 0 := by decide +kernel

theorem ninth_high_d4_checked : ninthCutCheck true 4 8 9 1 3 := by
  refine ⟨by decide,by decide,?_⟩
  intro a aFits b bFits
  have left : a = 0 := by omega
  have right : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases left with rfl <;> rcases right with rfl | rfl | rfl
  · exact ninth_high_d4_0_0
  · exact ninth_high_d4_0_1
  · exact ninth_high_d4_0_2

end CVLab.PeriodicColumns

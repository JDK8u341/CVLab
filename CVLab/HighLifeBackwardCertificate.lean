import CVLab.AdjacentBackward

namespace CVLab

private def highBlocked : List AdjacentTileState :=
  [(399,326), (399,358), (414,484), (414,354), (414,356), (405,236), (405,357), (405,364),
   (405,428), (406,236), (406,357), (406,364), (406,428), (412,236), (412,364), (412,428),
   (487,356), (487,364), (487,354), (86,369), (86,425), (471,353), (471,360), (86,62),
   (86,63), (244,441), (86,387), (86,83), (150,154), (418,440), (420,440), (86,403),
   (78,433), (99,433), (101,433), (106,440), (108,440), (205,433)]

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option Elab.async false

private theorem block0 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 0) = true := by
  decide +kernel

private theorem block1 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 1) = true := by
  decide +kernel

private theorem block2 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 2) = true := by
  decide +kernel

private theorem block3 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 3) = true := by
  decide +kernel

private theorem block4 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 4) = true := by
  decide +kernel

private theorem block5 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 5) = true := by
  decide +kernel

private theorem block6 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 6) = true := by
  decide +kernel

private theorem block7 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 7) = true := by
  decide +kernel

private theorem block8 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 8) = true := by
  decide +kernel

private theorem block9 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 9) = true := by
  decide +kernel

private theorem block10 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 10) = true := by
  decide +kernel

private theorem block11 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 11) = true := by
  decide +kernel

private theorem block12 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 12) = true := by
  decide +kernel

private theorem block13 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 13) = true := by
  decide +kernel

private theorem block14 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 14) = true := by
  decide +kernel

private theorem block15 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 15) = true := by
  decide +kernel

private theorem block16 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 16) = true := by
  decide +kernel

private theorem block17 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 17) = true := by
  decide +kernel

private theorem block18 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 18) = true := by
  decide +kernel

private theorem block19 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 19) = true := by
  decide +kernel

private theorem block20 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 20) = true := by
  decide +kernel

private theorem block21 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 21) = true := by
  decide +kernel

private theorem block22 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 22) = true := by
  decide +kernel

private theorem block23 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 23) = true := by
  decide +kernel

private theorem block24 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 24) = true := by
  decide +kernel

private theorem block25 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 25) = true := by
  decide +kernel

private theorem block26 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 26) = true := by
  decide +kernel

private theorem block27 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 27) = true := by
  decide +kernel

private theorem block28 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 28) = true := by
  decide +kernel

private theorem block29 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 29) = true := by
  decide +kernel

private theorem block30 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 30) = true := by
  decide +kernel

private theorem block31 : verifyAdjacentBackwardOn highLife highBlocked (adjacentLeftBlock 31) = true := by
  decide +kernel

private theorem highBlocked_verified : verifyAdjacentBackward highLife highBlocked = true := by
  apply verifyAdjacentBackward_blocks
  intro ⟨block, bound⟩
  have cases : block = 0 ∨ block = 1 ∨ block = 2 ∨ block = 3 ∨ block = 4 ∨ block = 5 ∨ block = 6 ∨ block = 7 ∨
    block = 8 ∨ block = 9 ∨ block = 10 ∨ block = 11 ∨ block = 12 ∨ block = 13 ∨ block = 14 ∨ block = 15 ∨
    block = 16 ∨ block = 17 ∨ block = 18 ∨ block = 19 ∨ block = 20 ∨ block = 21 ∨ block = 22 ∨ block = 23 ∨
    block = 24 ∨ block = 25 ∨ block = 26 ∨ block = 27 ∨ block = 28 ∨ block = 29 ∨ block = 30 ∨ block = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31

set_option maxRecDepth 30000 in
private theorem highBlocked_seed_check :
    highBlocked.all (fun state => decide (state ∉ adjacentTileSeeds)) = true := by decide +kernel

theorem adjacentHighLife_unreachable : ¬ (twoAdjacentTiles highLife).ReachFrom adjacentTileSeeds (399,326) :=
  verifiedAdjacentUnreachable highLife highBlocked highBlocked_verified
    (fun state seed blocked => (of_decide_eq_true (List.all_eq_true.mp highBlocked_seed_check state blocked)) seed)
    (by decide +kernel)

end CVLab

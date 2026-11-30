import CVLab.JointQuietPacked

namespace CVLab

/-- Digits encode no birth, lower birth, upper birth, and both births in order. -/
def jointQuietForbiddenWord : List JointQuietLabel :=
  [3,2,1,2,3,2,3,1,3,2,3,1,3,2,3,2,3,2,3,1,3,2,3]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 45000000 in
theorem jointQuietForbidden_packed :
    jointPackedRun jointPoolFull jointQuietForbiddenWord = 0 := by decide +kernel

theorem jointQuietForbidden_rejected : ¬ JointWindowAccepts jointQuietForbiddenWord := by
  rintro ⟨q,present⟩
  have bitSet := (jointPackedRun_full jointQuietForbiddenWord q).mp present
  simp only [jointQuietForbidden_packed,Nat.zero_testBit,Bool.false_eq_true] at bitSet

/-- The two shared rows cannot jointly realize this crop with a dead even-row snapshot.
    There is no restriction on the ends of the input rows. -/
theorem jointQuietForbidden_unrealizable (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ ∃ rows, JointQuietCrop rule jointQuietForbiddenWord rows :=
  fun crop => jointQuietForbidden_rejected ((jointQuietCrop_iff_window rule supported _).mp crop)

end CVLab

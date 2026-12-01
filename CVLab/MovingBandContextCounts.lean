import CVLab.MovingBandContextCapacity
import CVLab.Certificates.OneStepSeamCounts

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

open CVLab.ContiguousSeam.CountTransfer.ContextGraph (generatedMachine countRows)
open CVLab.WeightedChoiceCode (total)

private def stored (time : Fin 33) (state : Fin 61) : Nat :=
  (countRows.get time).get state

set_option maxRecDepth 10000 in
private theorem stored_zero : ∀ s : Fin 61, stored 0 s = if generatedMachine.final s then 1 else 0 := by
  decide +kernel

private def checkedBlock (first : Nat) (fits : first+8 ≤ 32) : Prop :=
  ∀ (offset : Fin 8) (s : Fin 61),
    stored ⟨first+offset.val+1,by have := offset.isLt; omega⟩ s =
      total 4 (fun a => stored ⟨first+offset.val,by have := offset.isLt; omega⟩ (generatedMachine.next s a))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block0 : checkedBlock 0 (by decide) := by
  unfold checkedBlock
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block8 : checkedBlock 8 (by decide) := by
  unfold checkedBlock
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block16 : checkedBlock 16 (by decide) := by
  unfold checkedBlock
  decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 0 in
private theorem block24 : checkedBlock 24 (by decide) := by
  unfold checkedBlock
  decide +kernel

private theorem at_step (first : Nat) (fits : first+8 ≤ 32) (certificate : checkedBlock first fits)
    (t : Fin 32) (s : Fin 61) (begin : first ≤ t.val) (within : t.val < first+8) :
    stored t.succ s = total 4 (fun a => stored t.castSucc (generatedMachine.next s a)) := by
  let delta : Fin 8 := ⟨t.val-first,by omega⟩
  have here : first+delta.val = t.val := by dsimp [delta]; omega
  have check := certificate delta s
  simpa only [here,Fin.val_succ,Fin.coe_castSucc,Fin.eta] using check

private theorem stored_step (t : Fin 32) (s : Fin 61) :
    stored t.succ s = total 4 (fun a => stored t.castSucc (generatedMachine.next s a)) := by
  have stop := t.isLt
  by_cases early : t.val < 8
  · exact at_step 0 (by decide) block0 t s (by omega) early
  by_cases second : t.val < 16
  · exact at_step 8 (by decide) block8 t s (by omega) second
  by_cases third : t.val < 24
  · exact at_step 16 (by decide) block16 t s (by omega) third
  exact at_step 24 (by decide) block24 t s (by omega) stop

private theorem count_exact (time : Nat) (fits : time < 33) (state : Fin 61) :
    generatedMachine.count time state = stored ⟨time,fits⟩ state := by
  induction time generalizing state with
  | zero => rw [generatedMachine.count_zero]; exact (stored_zero state).symm
  | succ t prior =>
    let now : Fin 32 := ⟨t,by omega⟩
    rw [generatedMachine.count_succ]
    have step := stored_step now state
    change stored ⟨t+1,fits⟩ state = total 4 (fun a =>
      stored ⟨t,by omega⟩ (generatedMachine.next state a)) at step
    rw [step]
    congr 1
    funext a
    exact prior (by omega) (generatedMachine.next state a)

/-- Thirty-two columns, allowing at most two live cells per triple on both sides. -/
theorem classCount_32 : classCount 31 = 311915597 := by
  unfold classCount
  rw [count_exact _ (by decide)]
  decide +kernel

theorem classCount_8 : classCount 7 = 132 := by
  unfold classCount
  rw [count_exact _ (by decide)]
  decide +kernel

theorem fixedBits_32 (rule : Rule) (supported : rule = life ∨ rule = highLife) (budget : Nat) :
    (∃ (encode : LegalRow 31 → Fin (2^budget)) (decode : Fin (2^budget) → LegalRow 31 → Bool),
      ∀ a b, decode (encode a) b = checkPair rule 0 (windowDonor 31 a.val) (windowContext 31 b.val)) ↔
      29 ≤ budget := by
  rw [singleRow_capacity rule supported 31 (by decide),classCount_32]
  constructor
  · intro present
    by_cases enough : 29 ≤ budget
    · exact enough
    · have fits : 2^budget ≤ 2^28 := Nat.pow_le_pow_right (by decide) (by omega)
      have missing : 2^28 < 311915597 := by decide
      omega
  · intro enough
    exact Nat.le_trans (by decide : 311915597 ≤ 2^29) (Nat.pow_le_pow_right (by decide) enough)

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand.OneStepSeam

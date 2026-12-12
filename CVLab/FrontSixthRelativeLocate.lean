import CVLab.FrontSixthRelativeCapacity
import CVLab.FrontSixthLocate

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

/-- First code of the actions whose minimum realizing width is `w`. -/
def start : Nat → Nat
  | 0 => 0
  | w+1 => capacity w

theorem start_succ (w : Nat) : start (w+1) = capacity w := rfl

theorem start_lt_succ (w : Nat) : start w < start (w+1) := by
  cases w with
  | zero => decide +kernel
  | succ w =>
    rw [start_succ,start_succ,capacity_eq,capacity_eq]
    exact Nat.add_lt_add_of_le_of_lt (Open.total_mono (Nat.le_succ w)) (Dense.count_increases w)

theorem start_mono {a b : Nat} (le : a ≤ b) : start a ≤ start b := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step b _ ih => exact Nat.le_trans ih (Nat.le_of_lt (start_lt_succ b))

theorem start_strict {a b : Nat} (lt : a < b) : start a < start b :=
  Nat.lt_of_lt_of_le (start_lt_succ a) (start_mono (a := a+1) lt)

theorem start_periods (w : Nat) (large : 120 ≤ w) (i : Nat) :
    start (w+8*i) = start w + 362*i := by
  cases w with
  | zero => omega
  | succ m =>
    rw [Nat.succ_add,start_succ,start_succ]
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.mul_succ,← Nat.add_assoc,(capacity_period _).mpr (by omega),ih,
        Nat.mul_succ,Nat.add_assoc]

private def cut (j : Nat) := start (120+j)

/-- Remove complete eight-width periods in one division. The search
    uses only the fixed initial region or the first full period. -/
def locate (z : Nat) : Nat :=
  if z < start 120 then Dense.Locate.find start 119 z
  else
    let i := (z-start 120)/362
    120 + Dense.Locate.find cut 7 (z-362*i) + 8*i

theorem bracket (z : Nat) : start (locate z) ≤ z ∧ z < start (locate z+1) := by
  unfold locate
  split
  · exact (Dense.Locate.spec start 119 z start_strict (Nat.zero_le _) (by assumption)).2
  · let i := (z-start 120)/362
    let r := z-362*i
    have lo : cut 0 ≤ r := by change start 120 ≤ r; unfold r i; omega
    have hi : r < cut (7+1) := by
      change r < start (120+8*1)
      rw [start_periods _ (by decide)]
      unfold r i
      omega
    have h := (Dense.Locate.spec cut 7 r
      (fun lt => start_strict (Nat.add_lt_add_left lt 120)) lo hi).2
    let j := Dense.Locate.find cut 7 r
    change start (120+j) ≤ r ∧ r < start (120+(j+1)) at h
    change start (120+j+8*i) ≤ z ∧ z < start (120+j+8*i+1)
    rw [show 120+j+8*i+1 = 120+(j+1)+8*i by omega,
      start_periods _ (by omega),start_periods _ (by omega)]
    have eq : z = r+362*i := by unfold r i; omega
    omega

theorem locate_of (l : start w ≤ z) (r : z < start (w+1)) : locate z = w := by
  obtain ⟨lo,hi⟩ := bracket z
  apply Nat.le_antisymm
  · exact Nat.le_of_not_lt fun lt => Nat.not_le_of_gt r
      (Nat.le_trans (start_mono (a := w+1) lt) lo)
  · exact Nat.le_of_not_lt fun lt => Nat.not_le_of_gt hi
      (Nat.le_trans (start_mono (a := locate z+1) lt) l)

theorem locate_le_iff (z M : Nat) : locate z ≤ M ↔ z < capacity M := by
  obtain ⟨lo,hi⟩ := bracket z
  rw [← start_succ]
  constructor
  · exact fun ok => Nat.lt_of_lt_of_le hi (start_mono (Nat.succ_le_succ ok))
  · exact fun ok => Nat.le_of_not_lt fun lt => Nat.not_le_of_gt ok
      (Nat.le_trans (start_mono (a := M+1) lt) lo)

/-- Interior probes after the single comparison with `start 120`.
    Integer arithmetic is charged separately. -/
def probes (z : Nat) : Nat :=
  if z < start 120 then Dense.Locate.steps start 119 z
  else Dense.Locate.steps cut 7 (z-362*((z-start 120)/362))

set_option maxRecDepth 2048 in
private theorem cut_steps : ∀ i : Fin 362, Dense.Locate.steps cut 7 (start 120 + i.val) = 3 := by
  simp only [Dense.Locate.steps,show Nat.log2 (7+1) = 3 from Nat.log2_two_pow (n := 3)]
  decide +kernel

/-- Every complete period splits into eight buckets by exactly three probes. -/
theorem probes_high (h : start 120 ≤ z) : probes z = 3 := by
  rw [probes,if_neg (by omega)]
  rw [show z-362*((z-start 120)/362) = start 120+(z-start 120)%362 by omega]
  exact cut_steps ⟨(z-start 120)%362,by omega⟩

theorem probes_le (z : Nat) : probes z ≤ 7 := by
  by_cases short : z < start 120
  · rw [probes,if_pos short]
    apply Nat.le_trans (Dense.Locate.steps_le start 119 z)
    exact (Nat.log2_lt (by decide : 119+1 ≠ 0)).mpr (by decide)
  · rw [probes_high (by omega)]
    decide

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

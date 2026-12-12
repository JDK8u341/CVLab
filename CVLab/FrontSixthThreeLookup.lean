import CVLab.FrontSixthAgeTests

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

/-- Read the twelve-bit sample at or after the final batch. The index
    and bounded table lookup do not build a window or evaluate any keys.
    Earlier batches are outside the correctness domain. -/
def mask (h : Fin 7) (m b : Nat) : Nat :=
  match Reset.index h m with
  | some (i,a) => if b = i then Reset.expected3 h a else 0
  | none => 0

theorem mask_eq (h : Fin 7) (m b : Nat) (le : Reset.peak h m ≤ b) :
    mask h m b = three.measure h m b := by
  unfold mask
  cases hit : Reset.index h m with
  | none => exact (three.measured_dark hit b).symm
  | some pair =>
    obtain ⟨i,a⟩ := pair
    rw [Reset.peak,hit] at le
    change i ≤ b at le
    by_cases same : b = i
    · subst b
      simp only [if_pos rfl]
      rw [three.measured_last hit]
      exact (Reset.measured3 h a (Reset.index_at hit).1).symm
    · simp only [if_neg same]
      exact (three.measured_past hit (by omega)).symm

theorem mask_lt (h : Fin 7) (m b : Nat) : mask h m b < 4096 := by
  have table : ∀ h : Fin 7, ∀ a ∈ Reset.bases h, Reset.expected3 h a < 4096 := by decide +kernel
  unfold mask
  cases hit : Reset.index h m with
  | none => exact (by decide : 0 < 4096)
  | some pair =>
    obtain ⟨i,a⟩ := pair
    dsimp only
    split
    · exact table h a (Reset.index_at hit).1
    · decide

theorem mask_batch_iff (h j : Fin 7) (m n : Nat) :
    mask h m (Reset.batch h j m n) = mask j n (Reset.batch h j m n) ↔
      Reset.stamp h m = Reset.stamp j n := by
  rw [mask_eq h m (Reset.batch h j m n) (Nat.le_max_left _ _),
    mask_eq j n (Reset.batch h j m n) (Nat.le_max_right _ _)]
  refine ⟨three.exact _ _ _ _,fun same => ?_⟩
  exact congrArg three.read (funext fun rule => funext ((Reset.stamp_iff h j m n).mp same _ rule))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense

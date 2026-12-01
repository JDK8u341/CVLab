import CVLab.MovingBandSeparators

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

/-- A width-two moving band with a quiet row through layer two and a birth
    at layer three. At layer three the changed cell is the westmost one. -/
def delayedSeparatorFailure : MovingBand 2 := fun y x =>
  [(1,-1),(1,1),(1,2),(2,-3),(2,-2),(2,-1),(2,1)].contains (x.val,y)

theorem delayed_failure (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (∀ t, t ≤ 2 → (delayedSeparatorFailure.run rule t).QuietRow 0) ∧
    (delayedSeparatorFailure.run rule 3).read 0 0 = true := by
  have low (r : Rule) (identity : r = life ∨ r = highLife) :
      ∀ time : Fin 3, ∀ col : Fin 3, (delayedSeparatorFailure.run r time.val) 0 col = false := by
    rcases identity with rfl|rfl <;> decide +kernel
  refine ⟨?_,?_⟩
  · intro t early col
    by_cases inside : col < 3
    · simpa only [read,dif_pos inside] using low rule supported ⟨t,by omega⟩ ⟨col,inside⟩
    · exact dif_neg inside
  · rcases supported with rfl|rfl <;> decide +kernel

def lowDonor : MovingBand 1 :=
  fun y _ => y == -1

def highDonor : MovingBand 1 :=
  fun y x => (y == 1) && (x.val == 0)

theorem separate_checks_do_not_compose (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    lowDonor.checkSeparator rule 0 = true ∧ highDonor.checkSeparator rule 0 = true ∧
    (stitch 0 lowDonor highDonor).checkSeparator rule 0 = false := by
  rcases supported with rfl|rfl <;> decide +kernel

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

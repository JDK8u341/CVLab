import CVLab.BlankColumnFront

namespace CVLab.CausalColumnSeam

/-- The part of the future backward cone strictly ahead of the cut column. -/
def CutClear (state : Config) (column : Int) (tail : Nat) (y : Int) : Prop :=
  ∀ x j, column < x → x ≤ column+2*(tail : Int) →
    y-(tail : Int) ≤ j → j ≤ y+(tail : Int) → state (x,j) = false

/-- Once the future cone is clear ahead of its cut, arbitrary prior
    dynamics can be replaced by the single column on that cut. -/
theorem cut_clear_exact (rule : Rule) (supported : rule = life ∨ rule = highLife) (state : Config)
    (column : Int) (tail : Nat) (y : Int) (clear : CutClear state column tail y) :
    evolve rule tail state (column+(tail : Int),y) = true ↔
      ∀ j, y-(tail : Int) ≤ j → j ≤ y+(tail : Int) → state (column,j) = true := by
  let line := fun j => state (column,j)
  have substituted : evolve rule tail state (column+(tail : Int),y) =
      evolve rule tail (shift (column,0) (columnOnly line)) (column+(tail : Int),y) := by
    apply evolve_local
    rintro ⟨x,j⟩ withinCone
    simp only [shift,sub,Prod.fst,Prod.snd,Int.sub_zero,columnOnly,line]
    by_cases on : x = column
    · simp [on]
    · have space : x-column ≠ 0 := by omega
      simpa only [decide_eq_false space,Bool.false_and] using
        clear x j (by omega) (by omega) (by omega) (by omega)
  rw [substituted,evolve_shift]
  change evolve rule tail (columnOnly line) (sub (column+(tail : Int),y) (column,0)) = true ↔ _
  have atPoint : sub (column+(tail : Int),y) (column,0) = ((tail : Int),y) := by
    apply Prod.ext <;> simp only [sub,Prod.fst,Prod.snd] <;> omega
  rw [atPoint]
  exact blank_frontier_exact rule supported tail line y

theorem clear_after_evolve (rule : Rule) (supported : rule = life ∨ rule = highLife) (seed : Config)
    (time tail : Nat) (column y : Int) (clear : CutClear (evolve rule time seed) column tail y) :
    evolve rule (time+tail) seed (column+(tail : Int),y) = true ↔
      ∀ j, y-(tail : Int) ≤ j → j ≤ y+(tail : Int) → evolve rule time seed (column,j) = true := by
  rw [evolve_add]
  exact cut_clear_exact rule supported _ column tail y clear

end CVLab.CausalColumnSeam

import CVLab.Lifting

namespace CVLab.PeriodicColumns

private def shrinkColumnCone (step : α → α → α → α) (columns : Vector α (n+2)) : Vector α n :=
  Vector.ofFn fun i => step columns[i.val] columns[i.val+1] columns[i.val+2]

/-- Evaluate a radius-one rule on a shrinking horizontal cone. Each
intermediate column is computed once and shared by its neighbors. -/
def runColumnCone (step : α → α → α → α) : (time : Nat) → Vector α (2*time+1) → α
  | 0, columns => columns[0]
  | t+1, columns => runColumnCone step t (shrinkColumnCone step columns)

private theorem iterate_head (tick : α → α) (t : Nat) (band : α) :
    iterate tick t (tick band) = iterate tick (t+1) band := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [iterate,ih]

/-- A column reader following a radius-one update can be evaluated by
sampling its initial cone and applying `runColumnCone`. -/
theorem runColumnCone_exact (tick : β → β) (column : β → Int → α) (step : α → α → α → α)
    (locality : ∀ band x, column (tick band) x =
      step (column band (x-1)) (column band x) (column band (x+1)))
    (t : Nat) (band : β) (x : Int) :
    runColumnCone step t (Vector.ofFn fun i => column band (x-t+i.val)) =
      column (iterate tick t band) x := by
  induction t generalizing band with
  | zero => simp [runColumnCone,iterate]
  | succ t ih =>
    have sample :
        shrinkColumnCone step (n := 2*t+1)
          (Vector.ofFn fun i => column band (x-((t+1 : Nat) : Int)+i.val)) =
        Vector.ofFn fun i => column (tick band) (x-t+i.val) := by
      apply Vector.ext
      intro i fits
      simp only [shrinkColumnCone,Vector.getElem_ofFn,locality,Int.natCast_add,Int.ofNat_eq_coe]
      congr 2 <;> omega
    change runColumnCone step t (shrinkColumnCone step (Vector.ofFn fun i =>
      column band (x-((t+1 : Nat) : Int)+i.val))) = _
    rw [sample,ih,iterate_head]

end CVLab.PeriodicColumns

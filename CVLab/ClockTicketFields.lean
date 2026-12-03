import CVLab.FiniteClockBlocks

namespace CVLab.FiniteClockBlocks

/-- Actual (unshifted) payload and time represented by a ticket in each
    block. Zero has a single representative, at time zero. -/
def fields (wordPos : 0 < W) (fits : V ≤ W) : Ticket H W V → Fin W × Fin H
  | .dark h => (⟨0,wordPos⟩,⟨0,h⟩)
  | .early t w => (⟨w.val+1,by have := w.isLt; omega⟩,⟨t.val,by have := t.isLt; omega⟩)
  | .late t w => (⟨V+w.val,by have := w.isLt; omega⟩,⟨16+t.val,by have := t.isLt; omega⟩)

def ValidFields (V w t : Nat) : Prop :=
  (w = 0 ∧ t = 0) ∨ (w ≠ 0 ∧ (t < 16 ∨ V ≤ w))

theorem valid_fields (wordPos : 0 < W) (topPos : 0 < V) (fits : V ≤ W) (q : Ticket H W V) :
    ValidFields V (fields wordPos fits q).1.val (fields wordPos fits q).2.val := by
  cases q with
  | dark h => exact Or.inl ⟨rfl,rfl⟩
  | early t w => exact Or.inr ⟨by simp [fields],Or.inl (Nat.lt_of_lt_of_le t.isLt (Nat.min_le_left ..))⟩
  | late t w => exact Or.inr ⟨by simp only [fields]; omega,Or.inr (Nat.le_add_right ..)⟩

/-- Use the original clock and word to select a block directly. -/
def issue (w : Fin W) (t : Fin H) (valid : ValidFields V w.val t.val) : Ticket H W V :=
  if zero : w.val = 0 then .dark (Nat.zero_lt_of_lt t.isLt)
  else if young : t.val < 16 then
    .early ⟨t.val,by have := t.isLt; omega⟩ ⟨w.val-1,by have := w.isLt; omega⟩
  else .late ⟨t.val-16,by have := t.isLt; omega⟩ ⟨w.val-V,by
    unfold ValidFields at valid
    have := w.isLt
    omega⟩

theorem fields_issue (wordPos : 0 < W) (fits : V ≤ W) (w : Fin W) (t : Fin H)
    (valid : ValidFields V w.val t.val) :
    fields wordPos fits (issue w t valid) = (w,t) := by
  unfold ValidFields at valid
  unfold issue
  split
  next zero => apply Prod.ext <;> apply Fin.ext <;> simp only [fields] <;> omega
  next nonzero =>
    split <;> apply Prod.ext <;> apply Fin.ext <;> simp only [fields] <;> omega

theorem issue_fields (wordPos : 0 < W) (topPos : 0 < V) (fits : V ≤ W) (q : Ticket H W V) :
    issue (fields wordPos fits q).1 (fields wordPos fits q).2 (valid_fields wordPos topPos fits q) = q := by
  cases q with
  | dark => simp [issue,fields]
  | early t w =>
    have young := Nat.lt_of_lt_of_le t.isLt (Nat.min_le_left ..)
    simp [fields,issue,young]
  | late t w =>
    have nonzero : V+w.val ≠ 0 := by omega
    have old : ¬ 16+t.val < 16 := by omega
    simp [fields,issue,nonzero,old,Fin.ext_iff]
    omega

end CVLab.FiniteClockBlocks

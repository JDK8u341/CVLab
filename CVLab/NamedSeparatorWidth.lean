import CVLab.NamedSeparatorGlue

namespace CVLab.NamedSeparatorGlue

def Expression.nodes : Expression k r m → Nat
  | .empty | .edge .. => 1
  | .combine a b => a.nodes+b.nodes+1
  | .introduce e | .reindex e _ | .hide e => e.nodes+1

/-- The longest branch in the expression, counted in edges. -/
def Expression.depth : Expression k r m → Nat
  | .empty | .edge .. => 0
  | .combine a b => max a.depth b.depth + 1
  | .introduce e | .reindex e _ | .hide e => e.depth+1

def Expression.width : Expression k r m → Nat
  | .empty | .edge .. => k
  | .combine a b => max a.width b.width
  | .introduce e | .reindex e _ => max k e.width
  | .hide e => e.width

theorem Expression.width_boundary (e : Expression k r m) : k ≤ e.width := by
  induction e with
  | empty => exact Nat.le_refl _
  | edge => exact Nat.le_refl _
  | combine a b ha hb => exact Nat.le_trans ha (Nat.le_max_left _ _)
  | introduce e he => exact Nat.le_max_left _ _
  | reindex e names he => exact Nat.le_max_left _ _
  | hide e he =>
    exact Nat.le_trans (Nat.le_succ _) he

/-- One unit for a table entry, or for one input term in a projection.
    This model leaves state indexing, local ticket tests and integer bits separate. -/
def Expression.entryWork (d : Nat) : Expression k r m → Nat
  | .empty | .edge .. => d^k
  | .combine a b => a.entryWork d + b.entryWork d + d^k
  | .introduce e | .reindex e _ => e.entryWork d + d^k
  | .hide e => e.entryWork d + d^(k+1)

theorem Expression.entryWork_bound (d : Nat) (alphabet : 0 < d) (e : Expression k r m) :
    e.entryWork d ≤ e.nodes * d^e.width := by
  induction e with
  | empty => simp [entryWork,nodes,width]
  | edge => simp [entryWork,nodes,width]
  | combine a b ha hb =>
    simp only [entryWork,nodes,width,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right alphabet (Nat.le_max_left _ _))))
      (Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right alphabet (Nat.le_max_right _ _)))))
      (Nat.pow_le_pow_right alphabet (Nat.le_trans a.width_boundary (Nat.le_max_left _ _)))
  | introduce e he =>
    simp only [entryWork,nodes,width,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add
      (Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right alphabet (Nat.le_max_right _ _))))
      (Nat.pow_le_pow_right alphabet (Nat.le_max_left _ _))
  | reindex e names he =>
    simp only [entryWork,nodes,width,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add
      (Nat.le_trans he (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right alphabet (Nat.le_max_right _ _))))
      (Nat.pow_le_pow_right alphabet (Nat.le_max_left _ _))
  | hide e he =>
    simp only [entryWork,nodes,width,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add he (Nat.pow_le_pow_right alphabet e.width_boundary)

end CVLab.NamedSeparatorGlue

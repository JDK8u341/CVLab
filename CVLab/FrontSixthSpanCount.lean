import CVLab.FrontSixthDenseCapacity

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Layout

/-- Number of actions with physical width strictly below n. This recursion
    specifies the layout. Use fast to evaluate it at large widths. -/
def base : Nat → Nat
  | 0 => 0
  | n+1 => base n + count n

theorem base_succ (n : Nat) : base (n+1) = base n + count n := rfl

theorem base_mono {m n : Nat} (le : m ≤ n) : base m ≤ base n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem base_strict {m n : Nat} (lt : m < n) : base m < base n :=
  Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (count_pos m)) (base_mono (m := m+1) lt)

private def initial : Nat → Nat
  | 0 => 0
  | k+1 => initial k + countFast k

private theorem initial_eq (n : Nat) : initial n = base n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [initial,base_succ,countFast_exact,ih]

/-- The first complete eight-width block starts at 119. Moving the
    block one cell to the right increases its sum by exactly 130. -/
theorem base_add_eight {n : Nat} (large : 119 ≤ n) :
    base (n+8) = base n + 2078 + 130*(n-119) := by
  induction large with
  | refl =>
    rw [← initial_eq,← initial_eq]
    decide +kernel
  | @step n ok ih =>
    change 119 ≤ n at ok
    rw [show n+1+8 = n+8+1 by omega,base_succ,base_succ n,count_add_eight ok,ih]
    omega

/-- The sum of k consecutive blocks is quadratic in k. -/
theorem base_periods (n : Nat) (large : 119 ≤ n) (k : Nat) :
    base (n+8*k) = base n + k*(1558+130*(n-119)+520*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ 8 k,← Nat.add_assoc,base_add_eight (by omega),ih,
      Nat.mul_succ 520 k,← Nat.add_assoc (1558+130*(n-119)),Nat.succ_mul k,
      Nat.mul_add k _ 520]
    omega

/-- A fixed table, independent of the requested width. -/
private def prefixes : Vector Nat 127 := Vector.ofFn fun i => initial i.val

/-- One prefix lookup and a bounded number of operations on the input
    integers. At most eight different quadratic polynomials are needed. -/
def fast (n : Nat) : Nat :=
  let k := (n-119)/8
  let i : Fin 127 := ⟨n-8*k,by dsimp only [k]; omega⟩
  prefixes[i.val] + k*(1558+130*(i.val-119)+520*k)

theorem fast_eq (n : Nat) : fast n = base n := by
  let k := (n-119)/8
  let i : Fin 127 := ⟨n-8*k,by dsimp only [k]; omega⟩
  change prefixes[i.val] + k*(1558+130*(i.val-119)+520*k) = base n
  rw [prefixes,Vector.getElem_ofFn]
  change initial i.val + k*(1558+130*(i.val-119)+520*k) = base n
  rw [initial_eq]
  by_cases large : 119 ≤ n
  · rw [← base_periods i.val (by dsimp only [i,k]; omega) k]
    exact congrArg base (by dsimp only [i,k]; omega)
  · have zero : k = 0 := by dsimp only [k]; omega
    simp only [i,zero,Nat.mul_zero,Nat.zero_mul,Nat.sub_zero,Nat.add_zero]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Layout

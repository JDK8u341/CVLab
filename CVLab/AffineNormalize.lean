import Std

namespace CVLab.AffineNormalize

variable {n : Nat}

/-- Common divisor of the constant term and all coefficients. -/
def divisor (c : Int) (a : Fin n → Int) : Nat :=
  (List.finRange n).foldl (fun k i => Nat.gcd k (a i).natAbs) c.natAbs

/-- The all-zero row uses divisor one to keep division total and exact. -/
def factor (c : Int) (a : Fin n → Int) : Nat := max 1 (divisor c a)

/-- Cache the original coefficients before computing the gcd. Cache the
    quotients again so the result does not retain a chain of divisions. -/
def reduce (c : Int) (a : Fin n → Int) : Int × (Fin n → Int) :=
  let saved := Vector.ofFn a
  let g : Int := factor c (fun i : Fin n => saved[i.val])
  let out := Vector.ofFn (fun i : Fin n => saved[i.val] / g)
  (c / g, fun i => out[i.val])

private theorem fold_dvd (a : Fin n → Int) (indices : List (Fin n)) (d k : Nat) :
    d ∣ indices.foldl (fun m i => Nat.gcd m (a i).natAbs) k ↔
      d ∣ k ∧ ∀ i ∈ indices, d ∣ (a i).natAbs := by
  induction indices generalizing k with
  | nil => simp
  | cons i rest ih => rw [List.foldl_cons,ih,Nat.dvd_gcd_iff,List.forall_mem_cons,and_assoc]

theorem divisor_iff (c : Int) (a : Fin n → Int) (d : Nat) :
    d ∣ divisor c a ↔ (d : Int) ∣ c ∧ ∀ i, (d : Int) ∣ a i := by
  have mem (i : Fin n) : i ∈ List.finRange n :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp,List.getElem_finRange _⟩
  rw [divisor,fold_dvd]
  simp only [← Int.natAbs_dvd_natAbs,Int.natAbs_ofNat,mem,forall_const]

theorem factor_pos (c : Int) (a : Fin n → Int) : 0 < factor c a := by
  unfold factor
  omega

private theorem factor_dvd (c : Int) (a : Fin n → Int) :
    (factor c a : Int) ∣ c ∧ ∀ i, (factor c a : Int) ∣ a i := by
  apply (divisor_iff _ _ _).mp
  unfold factor
  by_cases h : 1 ≤ divisor c a
  · rw [Nat.max_eq_right h]
    exact Nat.dvd_refl _
  · rw [Nat.max_eq_left (by omega)]
    exact Nat.one_dvd _

theorem recover (c : Int) (a : Fin n → Int) :
    (factor c a : Int)*(reduce c a).1 = c ∧
      ∀ i, (factor c a : Int)*(reduce c a).2 i = a i := by
  simp only [reduce,Vector.getElem_ofFn]
  exact ⟨Int.mul_ediv_cancel' (factor_dvd c a).1,
    fun i => Int.mul_ediv_cancel' ((factor_dvd c a).2 i)⟩

private theorem recover_sum (c : Int) (a x : Fin n → Int) (indices : List (Fin n)) :
    (factor c a : Int)*(indices.map (fun i => (reduce c a).2 i * x i)).sum =
      (indices.map (fun i => a i * x i)).sum := by
  induction indices with
  | nil => simp
  | cons i rest ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,
      Int.mul_add,← Int.mul_assoc,(recover c a).2,ih]

theorem zero_iff (c : Int) (a x : Fin n → Int) :
    ((reduce c a).1 + ((List.finRange n).map (fun i => (reduce c a).2 i * x i)).sum = 0) ↔
      c + ((List.finRange n).map (fun i => a i * x i)).sum = 0 := by
  have nz : (factor c a : Int) ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt (factor_pos c a))
  have cancel (z : Int) : z = 0 ↔ (factor c a : Int)*z = 0 := by
    rw [Int.mul_eq_zero,or_iff_right nz]
  rw [cancel,Int.mul_add,(recover c a).1,recover_sum]

/-- Absolute values cannot grow during content removal. -/
theorem magnitude (c : Int) (a : Fin n → Int) :
    (reduce c a).1.natAbs ≤ c.natAbs ∧
      ∀ i, ((reduce c a).2 i).natAbs ≤ (a i).natAbs := by
  have le (x y : Int) (eq : (factor c a : Int)*x = y) : x.natAbs ≤ y.natAbs := by
    rw [← eq,Int.natAbs_mul,Int.natAbs_ofNat]
    exact Nat.le_mul_of_pos_left _ (factor_pos c a)
  exact ⟨le _ _ (recover c a).1,fun i => le _ _ ((recover c a).2 i)⟩

private theorem fold_scale (a : Fin n → Int) (indices : List (Fin n)) (d k : Nat) :
    indices.foldl (fun m i => Nat.gcd m (d*(a i).natAbs)) (d*k) =
      d*indices.foldl (fun m i => Nat.gcd m (a i).natAbs) k := by
  induction indices generalizing k with
  | nil => rfl
  | cons i is ih => rw [List.foldl_cons,List.foldl_cons,Nat.gcd_mul_left,ih]

theorem divisor_scale (c : Int) (a : Fin n → Int) (d : Nat) :
    divisor ((d : Int)*c) (fun i => (d : Int)*a i) = d*divisor c a := by
  simp only [divisor,Int.natAbs_mul,Int.natAbs_ofNat,fold_scale]

/-- A nonzero row reduces to a primitive row. The all-zero row retains
    content zero, including when there are no variables. -/
theorem divisor_reduce (c : Int) (a : Fin n → Int) :
    divisor (reduce c a).1 (reduce c a).2 = if divisor c a = 0 then 0 else 1 := by
  have h := divisor_scale (reduce c a).1 (reduce c a).2 (factor c a)
  rw [(recover c a).1,funext (recover c a).2] at h
  unfold factor at h
  split
  · rename_i zero
    rw [zero] at h
    simpa using h.symm
  · rename_i nz
    rw [Nat.max_eq_right (by omega : 1 ≤ divisor c a)] at h
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < divisor c a) (h.symm.trans (Nat.mul_one _).symm)

theorem fixed (c : Int) (a : Fin n → Int) (small : divisor c a ≤ 1) :
    reduce c a = (c,a) := by
  have one : factor c a = 1 := Nat.max_eq_left small
  simp only [reduce,Vector.getElem_ofFn,one,Int.ofNat_one,Int.ediv_one]

theorem idempotent (c : Int) (a : Fin n → Int) :
    reduce (reduce c a).1 (reduce c a).2 = reduce c a := by
  apply fixed
  rw [divisor_reduce]
  split <;> decide

theorem reduce_zero (n : Nat) : reduce 0 (fun _ : Fin n => 0) = (0,fun _ => 0) := by
  simp only [reduce,Vector.getElem_ofFn,Int.zero_ediv]

end CVLab.AffineNormalize

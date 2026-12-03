import Std

namespace CVLab.QuotientRuns

/-- The least positive denominator attaining the same quotient. -/
def first (a x : Nat) : Nat := a/(a/x+1)+1

theorem first_pos (a x : Nat) : 0 < first a x := Nat.zero_lt_succ _

theorem first_le (a x : Nat) (positive : 0 < x) : first a x ≤ x := by
  have strict := (Nat.div_lt_iff_lt_mul positive).mp (Nat.lt_succ_self (a/x))
  have smaller := (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (a/x))).mpr (by
    rw [Nat.mul_comm]
    exact strict)
  exact Nat.succ_le_of_lt smaller

theorem first_exact (a x : Nat) (positive : 0 < x) : a/first a x = a/x := by
  have lower : a/x ≤ a/first a x := Nat.div_le_div_left (first_le a x positive) (first_pos a x)
  apply Nat.le_antisymm _ lower
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul (first_pos a x)).mpr
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ (a/x))).mp (Nat.lt_succ_self _)

theorem first_minimal (a x y : Nat) (positive : 0 < y) (same : a/y = a/x) : first a x ≤ y := by
  unfold first
  rw [← same]
  exact first_le a y positive

/-- First address outside the current quotient interval, clipped to the search bound. -/
def next (a lo hi : Nat) : Nat :=
  let q := a/lo
  if q = 0 then hi else min hi (a/q+1)

theorem next_le (a lo hi : Nat) : next a lo hi ≤ hi := by
  simp only [next]
  split
  · exact Nat.le_refl _
  · exact Nat.min_le_left ..

theorem next_gt (a lo hi : Nat) (room : lo < hi) : lo < next a lo hi := by
  simp only [next]
  split
  · exact room
  · rename_i nonzero
    have fits := Nat.div_mul_le_self a lo
    rw [Nat.mul_comm] at fits
    have low := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nonzero)).mpr fits
    exact Nat.lt_min.mpr ⟨room,Nat.lt_succ_of_le low⟩

theorem within (a lo hi x : Nat) (positive : 0 < lo) (left : lo ≤ x) (right : x < next a lo hi) :
    a/x = a/lo := by
  have smaller : a/x ≤ a/lo := Nat.div_le_div_left left positive
  simp only [next] at right
  split at right
  · rename_i zero
    rw [zero] at smaller ⊢
    exact Nat.eq_zero_of_le_zero smaller
  · rename_i nonzero
    have limit := Nat.lt_of_lt_of_le right (Nat.min_le_right ..)
    have enough : x ≤ a/(a/lo) := Nat.le_of_lt_succ limit
    have fits := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero nonzero)).mp enough
    have larger := (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le positive left)).mpr (by
      rwa [Nat.mul_comm])
    exact Nat.le_antisymm smaller larger

theorem across (a lo hi : Nat) (more : next a lo hi < hi) :
    a/(next a lo hi) < a/lo := by
  simp only [next] at more ⊢
  by_cases zero : a/lo = 0
  · rw [if_pos zero] at more
    omega
  · rw [if_neg zero] at more ⊢
    have large : a/(a/lo)+1 < hi := by
      simp only [Nat.min_def] at more
      split at more <;> omega
    rw [Nat.min_eq_right (Nat.le_of_lt large)]
    have strict : a/(a/lo) < a/(a/lo)+1 := Nat.lt_succ_self _
    have mul := (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero zero)).mp strict
    apply (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ _)).mpr
    rwa [Nat.mul_comm]

/-- The least denominator of each quotient run intersecting the half-open search interval. -/
def starts (a lo hi : Nat) : List Nat :=
  if lo < hi then lo :: starts a (next a lo hi) hi else []
termination_by hi-lo
decreasing_by have := next_gt a lo hi ‹lo < hi›; omega

theorem member (a lo hi x : Nat) (found : x ∈ starts a lo hi) : lo ≤ x ∧ x < hi := by
  rw [starts] at found
  split at found
  · rename_i openInterval
    rcases List.mem_cons.mp found with rfl | after
    · exact ⟨Nat.le_refl _,openInterval⟩
    · have h := member a (next a lo hi) hi x after
      exact ⟨Nat.le_trans (Nat.le_of_lt (next_gt a lo hi openInterval)) h.1,h.2⟩
  · simp at found
termination_by hi-lo
decreasing_by have := next_gt a lo hi ‹lo < hi›; omega

theorem covers (a lo hi x : Nat) (positive : 0 < lo) (room : lo ≤ x) (fits : x < hi) :
    ∃ y ∈ starts a lo hi, y ≤ x ∧ a/y = a/x := by
  have openInterval : lo < hi := Nat.lt_of_le_of_lt room fits
  rw [starts,if_pos openInterval]
  by_cases earlier : x < next a lo hi
  · exact ⟨lo,List.mem_cons_self,room,(within a lo hi x positive room earlier).symm⟩
  · have moved := next_gt a lo hi openInterval
    obtain ⟨y,found,le,eq⟩ := covers a (next a lo hi) hi x (Nat.lt_trans positive moved)
      (Nat.le_of_not_gt earlier) fits
    exact ⟨y,List.mem_cons_of_mem _ found,le,eq⟩
termination_by hi-lo
decreasing_by have := next_gt a lo hi openInterval; omega

theorem first_listed (a hi x : Nat) (positive : 0 < x) (fits : x < hi) :
    first a x ∈ starts a 1 hi := by
  obtain ⟨y,listed,le,same⟩ := covers a 1 hi (first a x) (by decide) (first_pos a x)
    (Nat.lt_of_le_of_lt (first_le a x positive) fits)
  have bounds := member a 1 hi y listed
  have min := first_minimal a x y bounds.1 (same.trans (first_exact a x positive))
  rwa [Nat.le_antisymm le min] at listed

theorem length_range (a lo hi : Nat) : (starts a lo hi).length ≤ hi-lo := by
  rw [starts]
  split
  · rename_i openInterval
    have moved := next_gt a lo hi openInterval
    have below := next_le a lo hi
    have smaller := length_range a (next a lo hi) hi
    simp only [List.length_cons]
    omega
  · simp
termination_by hi-lo
decreasing_by omega

private theorem length_tail (a lo hi : Nat) (positive : 0 < lo) :
    (starts a lo hi).length ≤ a/lo+1 := by
  rw [starts]
  split
  · rename_i room
    have moved := next_gt a lo hi room
    by_cases more : next a lo hi < hi
    · have smaller := across a lo hi more
      have tail := length_tail a (next a lo hi) hi (Nat.lt_trans positive moved)
      simp only [List.length_cons]
      omega
    · have empty : starts a (next a lo hi) hi = [] := by rw [starts,if_neg more]
      simp [empty]
  · simp
termination_by hi-lo
decreasing_by omega

/-- Splitting denominators at a pivot bounds the number of runs by a prefix plus the remaining quotients. -/
theorem length_pivot (a lo hi pivot : Nat) (positive : 0 < lo) :
    (starts a lo hi).length ≤ (pivot+1-lo) + (a/(pivot+1)+1) := by
  by_cases high : pivot < lo
  · have tail := length_tail a lo hi positive
    have small : a/lo ≤ a/(pivot+1) := Nat.div_le_div_left high (Nat.zero_lt_succ pivot)
    omega
  · rw [starts]
    split
    · rename_i room
      have moved := next_gt a lo hi room
      have tail := length_pivot a (next a lo hi) hi pivot (Nat.lt_trans positive moved)
      simp only [List.length_cons]
      omega
    · simp
termination_by hi-lo
decreasing_by omega

private theorem square_split (n k : Nat) (fits : k ≤ n) : n*n = (n+k)*(n-k)+k*k := by
  have parts : n-k+k = n := Nat.sub_add_cancel fits
  calc
    n*n = n*(n-k)+n*k := by rw [← Nat.mul_add,parts]
    _ = n*(n-k)+((n-k)*k+k*k) := by rw [← Nat.add_mul,parts]
    _ = (n+k)*(n-k)+k*k := by rw [Nat.add_mul,Nat.mul_comm k (n-k),Nat.add_assoc]

theorem square_quotient (n k : Nat) (fits : k ≤ n) (remainder : k*k < n+k) :
    (n*n)/(n+k) = n-k := by
  have denom : 0 < n+k := Nat.zero_lt_of_lt remainder
  rw [square_split n k fits,Nat.mul_add_div denom,Nat.div_eq_of_lt remainder,Nat.add_zero]

/-- A common unit slope gives a bound that can be summed under a shared budget. -/
theorem square_support (mass n q : Nat) (anchor : n*n ≤ mass) (positive : 0 < q) :
    2*n ≤ q+mass/q := by
  have product : (2*n-q)*q ≤ n*n := by
    by_cases order : q ≤ n
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le order
      have rest : 2*(q+k)-q = q+k+k := by omega
      rw [rest]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_comm k q]
      omega
    · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (Nat.lt_of_not_ge order))
      have rest : 2*n-(n+k) = n-k := by omega
      rw [rest,Nat.mul_comm (n-k)]
      by_cases small : k ≤ n
      · have equal := square_split n k small
        omega
      · simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge small))]
  have bound := (Nat.le_div_iff_mul_le positive).mpr (Nat.le_trans product anchor)
  omega

end CVLab.QuotientRuns

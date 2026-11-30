import Init.Data.Nat.Log2

namespace CVLab.OrderedIntLookup

/-- The checked interval is half-open. Each step uses one comparison
    against a registered key and halves the remaining interval. -/
def cut (key : Nat → Int) (wanted : Int) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | fuel+1, lo, hi =>
      if lo < hi then
        let middle := lo+(hi-lo)/2
        if key middle < wanted then cut key wanted fuel (middle+1) hi
        else cut key wanted fuel lo middle
      else lo

theorem cut_spec (key : Nat → Int) (wanted : Int) (fuel lo hi : Nat)
    (ordered : ∀ i j, lo ≤ i → i ≤ j → j < hi → key i ≤ key j)
    (valid : lo ≤ hi) (enough : hi-lo < 2^fuel) :
    let result := cut key wanted fuel lo hi
    lo ≤ result ∧ result ≤ hi ∧
      (∀ i, lo ≤ i → i < result → key i < wanted) ∧
      (∀ i, result ≤ i → i < hi → wanted ≤ key i) := by
  induction fuel generalizing lo hi with
  | zero =>
    have same : lo = hi := by simp only [Nat.pow_zero] at enough; omega
    subst hi
    simp [cut]
    constructor <;> intro i low high <;> omega
  | succ fuel ih =>
    by_cases openInterval : lo < hi
    · let mid := lo+(hi-lo)/2
      have lower : lo ≤ mid := by unfold mid; omega
      have upper : mid < hi := by unfold mid; omega
      have leftHalf : mid-lo < 2^fuel := by
        unfold mid
        rw [Nat.pow_succ] at enough
        omega
      have rightHalf : hi-(mid+1) < 2^fuel := by
        unfold mid
        rw [Nat.pow_succ] at enough
        omega
      dsimp only
      by_cases skip : key mid < wanted
      · have branch : cut key wanted (fuel+1) lo hi = cut key wanted fuel (mid+1) hi := by
          rw [cut,if_pos openInterval]
          change (if key mid < wanted then cut key wanted fuel (mid+1) hi else cut key wanted fuel lo mid) = _
          rw [if_pos skip]
        rw [branch]
        obtain ⟨newLo,newHi,past,future⟩ := ih (mid+1) hi
          (fun i j a b c => ordered i j (by omega) b c) (by omega) rightHalf
        refine ⟨by omega,newHi,?_,future⟩
        intro i inside left
        by_cases before : i ≤ mid
        · exact Int.lt_of_le_of_lt (ordered i mid inside before upper) skip
        · exact past i (by omega) left
      · have branch : cut key wanted (fuel+1) lo hi = cut key wanted fuel lo mid := by
          rw [cut,if_pos openInterval]
          change (if key mid < wanted then cut key wanted fuel (mid+1) hi else cut key wanted fuel lo mid) = _
          rw [if_neg skip]
        rw [branch]
        obtain ⟨newLo,newHi,past,future⟩ := ih lo mid
          (fun i j a b c => ordered i j a b (by omega)) lower leftHalf
        refine ⟨newLo,by omega,past,?_⟩
        intro i after inside
        by_cases before : i < mid
        · exact future i after before
        · have h := ordered mid i lower (by omega) inside
          omega
    · have same : hi = lo := by omega
      subst hi
      simp [cut]
      constructor <;> intro i low high <;> omega

/-- The first index with key at least the threshold, or `size`. -/
def firstAtLeast (key : Nat → Int) (size : Nat) (wanted : Int) : Nat :=
  cut key wanted (size.log2+1) 0 size

theorem firstAtLeast_spec (key : Nat → Int) (size : Nat) (wanted : Int)
    (ordered : ∀ i j, i ≤ j → j < size → key i ≤ key j) :
    let result := firstAtLeast key size wanted
    result ≤ size ∧
      (∀ i, i < result → key i < wanted) ∧
      (∀ i, result ≤ i → i < size → wanted ≤ key i) := by
  have h := cut_spec key wanted (size.log2+1) 0 size (fun i j _ => ordered i j)
    (Nat.zero_le _) (by simpa using (Nat.lt_log2_self (n := size)))
  exact ⟨h.2.1,fun i => h.2.2.1 i (Nat.zero_le i),h.2.2.2⟩

/-- Number of key comparisons made by the interval routine. -/
def comparisons (key : Nat → Int) (wanted : Int) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | fuel+1, lo, hi =>
    if lo < hi then
      let middle := lo+(hi-lo)/2
      1 + if key middle < wanted then comparisons key wanted fuel (middle+1) hi
          else comparisons key wanted fuel lo middle
    else 0

theorem comparisons_le (key : Nat → Int) (wanted : Int) (fuel lo hi : Nat) :
    comparisons key wanted fuel lo hi ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [comparisons]
    split
    · dsimp only
      split
      · have bound := ih (lo+(hi-lo)/2+1) hi
        omega
      · have bound := ih lo (lo+(hi-lo)/2)
        omega
    · omega

theorem firstAtLeast_comparisons (key : Nat → Int) (size : Nat) (wanted : Int) :
    comparisons key wanted (size.log2+1) 0 size ≤ size.log2+1 :=
  comparisons_le key wanted _ _ _

end CVLab.OrderedIntLookup

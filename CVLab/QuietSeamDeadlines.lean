import CVLab.QuietSeamMonitorPaths

namespace CVLab.CausalColumnSeam.QuietProbe

def latestDead (live : Nat → Bool) : Nat → Nat
  | 0 => 1
  | i+1 => if live i then latestDead live i else i+2

private theorem latestDead_bounds (live : Nat → Bool) (n : Nat) :
    0 < latestDead live n ∧ latestDead live n ≤ n+1 := by
  induction n with
  | zero => simp [latestDead]
  | succ n ih =>
    rw [latestDead]
    split <;> omega

theorem latestDead_iff (live : Nat → Bool) (low n : Nat) :
    low+2 ≤ latestDead live n ↔ ∃ j, low ≤ j ∧ j < n ∧ live j = false := by
  induction n with
  | zero =>
    constructor
    · intro bad
      change low+2 ≤ 1 at bad
      omega
    · rintro ⟨j,_,before,_⟩
      omega
  | succ n ih =>
    cases last : live n with
    | false =>
      simp only [latestDead,last,Bool.false_eq_true,if_false]
      constructor
      · intro enough
        exact ⟨n,by omega,by omega,last⟩
      · rintro ⟨j,lo,hi,_⟩
        omega
    | true =>
      simp only [latestDead,last,if_true]
      rw [ih]
      constructor
      · rintro ⟨j,lo,hi,dead⟩
        exact ⟨j,lo,by omega,dead⟩
      · rintro ⟨j,lo,hi,dead⟩
        have different : j ≠ n := by
          intro eq
          rw [eq,last] at dead
          contradiction
        exact ⟨j,lo,by omega,dead⟩

def deadlineRows (allowed pulse : Nat → Row → Row → Row → Bool) (need : Nat → Nat)
    (i : Nat) : MonitorRow where
  test := fun a b c => if allowed i a b c then some (pulse i a b c) else none
  stamp := i+2
  deadline := need i

theorem deadlineRow_update (allowed pulse : Nat → Row → Row → Row → Bool) (need : Nat → Nat)
    (rows : Nat → Row) (i : Nat) :
    let live := fun j => pulse j (rows j) (rows (j+1)) (rows (j+2))
    advanceRank (deadlineRows allowed pulse need i) (rows i) (rows (i+1)) (rows (i+2)) (latestDead live i) =
      if allowed i (rows i) (rows (i+1)) (rows (i+2)) = true ∧ need i ≤ latestDead live (i+1)
        then latestDead live (i+1) else 0 := by
  dsimp only
  let live := fun j => pulse j (rows j) (rows (j+1)) (rows (j+2))
  have previous := latestDead_bounds live i
  change advanceRank (deadlineRows allowed pulse need i) (rows i) (rows (i+1)) (rows (i+2)) (latestDead live i) =
    if allowed i (rows i) (rows (i+1)) (rows (i+2)) = true ∧ need i ≤ latestDead live (i+1)
      then latestDead live (i+1) else 0
  cases h : allowed i (rows i) (rows (i+1)) (rows (i+2)) with
  | false => simp [advanceRank,deadlineRows,h]
  | true =>
    have same : (if live i then latestDead live i else max (latestDead live i) (i+2)) = latestDead live (i+1) := by
      rw [latestDead]
      cases live i <;> simp [Nat.max_eq_right (by omega : latestDead live i ≤ i+2)]
    simp only [advanceRank,deadlineRows,h,if_true,true_and,previous.1]
    change (if need i ≤ (if live i then latestDead live i else max (latestDead live i) (i+2))
      then (if live i then latestDead live i else max (latestDead live i) (i+2)) else 0) = _
    rw [same]

private def meets (allowed pulse : Nat → Row → Row → Row → Bool) (need : Nat → Nat)
    (rows : Nat → Row) (n : Nat) : Prop :=
  let live := fun i => pulse i (rows i) (rows (i+1)) (rows (i+2))
  ∀ i, i < n → allowed i (rows i) (rows (i+1)) (rows (i+2)) = true ∧ need i ≤ latestDead live (i+1)

private theorem deadlineRows_invariant (allowed pulse : Nat → Row → Row → Row → Bool) (need : Nat → Nat)
    (rows : Nat → Row) (n : Nat) :
    let live := fun i => pulse i (rows i) (rows (i+1)) (rows (i+2))
    (0 < runRows (deadlineRows allowed pulse need) rows n ↔ meets allowed pulse need rows n) ∧
    (0 < runRows (deadlineRows allowed pulse need) rows n →
      runRows (deadlineRows allowed pulse need) rows n = latestDead live n) := by
  let live := fun j => pulse j (rows j) (rows (j+1)) (rows (j+2))
  induction n with
  | zero => simp [runRows,meets,latestDead]
  | succ n ih =>
    have latest := latestDead_bounds live (n+1)
    let checks := deadlineRows allowed pulse need
    have step (prev : 0 < runRows checks rows n) :
        runRows checks rows (n+1) =
          if allowed n (rows n) (rows (n+1)) (rows (n+2)) = true ∧ need n ≤ latestDead live (n+1)
            then latestDead live (n+1) else 0 := by
      rw [runRows,ih.2 prev]
      exact deadlineRow_update allowed pulse need rows n
    constructor
    · constructor
      · intro survives i bound
        have prev := runRows_positive_before checks rows n (n+1) (by omega) survives
        by_cases before : i < n
        · exact (ih.1.mp prev) i before
        · have atEnd : i = n := by omega
          subst i
          change 0 < runRows checks rows (n+1) at survives
          rw [step prev] at survives
          split at survives
          · assumption
          · omega
      · intro valid
        have prev : 0 < runRows checks rows n := ih.1.mpr (fun i h => valid i (by omega))
        change 0 < runRows checks rows (n+1)
        rw [step prev,if_pos (valid n (by omega))]
        exact latest.1
    · intro survives
      have prev := runRows_positive_before checks rows n (n+1) (by omega) survives
      change 0 < runRows checks rows (n+1) at survives
      change runRows checks rows (n+1) = latestDead live (n+1)
      by_cases ok : allowed n (rows n) (rows (n+1)) (rows (n+2)) = true ∧ need n ≤ latestDead live (n+1)
      · rw [step prev,if_pos ok]
      · rw [step prev,if_neg ok] at survives
        omega

theorem deadlineRows_exact (allowed pulse : Nat → Row → Row → Row → Bool) (need : Nat → Nat)
    (rows : Nat → Row) (n : Nat) :
    0 < runRows (deadlineRows allowed pulse need) rows n ↔
      ∀ i, i < n → allowed i (rows i) (rows (i+1)) (rows (i+2)) = true ∧
        need i ≤ latestDead (fun j => pulse j (rows j) (rows (j+1)) (rows (j+2))) (i+1) :=
  (deadlineRows_invariant allowed pulse need rows n).1

theorem deadlineRows_bound (allowed pulse : Nat → Row → Row → Row → Bool) (need : Nat → Nat)
    (rows : Nat → Row) (n : Nat) : runRows (deadlineRows allowed pulse need) rows n ≤ n+1 := by
  by_cases positive : 0 < runRows (deadlineRows allowed pulse need) rows n
  · rw [(deadlineRows_invariant allowed pulse need rows n).2 positive]
    exact (latestDead_bounds _ n).2
  · omega

end CVLab.CausalColumnSeam.QuietProbe

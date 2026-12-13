import CVLab.FrontSixthMaskPower

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

/-- Index and period of the monogenic sequence starting at exponent zero.
    The repeat and distinct-prefix certificates below check the entire table. -/
private def profiles : Vector (Nat × Nat) 94 :=
  #v[(0,1),(2,1),(1,3),(1,1),(3,2),(3,2),(1,3),(1,1),(2,1),(1,1),
     (1,1),(1,1),(1,1),(1,1),(1,1),(1,1),(2,1),(3,1),(1,1),(2,1),
     (3,1),(3,1),(3,1),(1,1),(2,1),(2,2),(2,1),(1,1),(1,1),(2,2),
     (3,2),(2,2),(3,2),(3,2),(1,2),(2,1),(2,1),(1,1),(1,2),(2,1),
     (2,1),(2,1),(1,1),(2,1),(1,1),(2,1),(1,1),(2,1),(1,1),(2,1),
     (2,1),(1,1),(2,1),(2,1),(2,1),(3,1),(1,1),(2,1),(2,1),(1,1),
     (2,1),(2,1),(2,1),(2,2),(2,1),(2,1),(2,2),(2,1),(1,2),(1,2),
     (1,2),(2,1),(1,2),(1,2),(2,1),(1,2),(2,1),(2,1),(2,1),(2,1),
     (2,1),(1,1),(2,1),(2,1),(1,1),(2,1),(1,1),(1,1),(1,1),(2,1),
     (2,1),(1,2),(1,2),(2,1)]

def preperiod (i : Fin 94) : Nat := profiles[i.val].1
def period (i : Fin 94) : Nat := profiles[i.val].2

theorem cycle_bounds (i : Fin 94) :
    preperiod i ≤ 3 ∧ (period i = 1 ∨ period i = 2 ∨ period i = 3) ∧
    preperiod i + period i ≤ 5 := by
  revert i
  decide +kernel

/-- Canonical exponent. The large input is used only for a comparison,
    subtraction and remainder by a positive integer at most three. -/
def exponent (i : Fin 94) (n : Nat) : Nat :=
  if n < preperiod i then n else preperiod i + (n - preperiod i) % period i

theorem exponent_lt (i : Fin 94) (n : Nat) : exponent i n < preperiod i + period i := by
  obtain ⟨_,p,_⟩ := cycle_bounds i
  have h := Nat.mod_lt (n - preperiod i) (show 0 < period i by omega)
  unfold exponent
  split <;> omega

theorem exponent_le (i : Fin 94) (n : Nat) : exponent i n ≤ 4 :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (exponent_lt i n) (cycle_bounds i).2.2)

/-- At most two compositions. In the fourth-power case the square is shared. -/
def jump (i : Fin 94) (n : Nat) : Fin 94 :=
  match exponent i n with
  | 0 => start
  | 1 => i
  | 2 => compose i i
  | 3 => compose (compose i i) i
  | _ => let sq := compose i i; compose sq sq

/-- Linear recursion is used only as the specification, never by jump. -/
private def iter (i : Fin 94) : Nat → Fin 94
  | 0 => start
  | k+1 => compose (iter i k) i

set_option maxHeartbeats 0 in
private theorem cycle_certificate (i : Fin 94) :
    iter i (preperiod i + period i) = iter i (preperiod i) ∧
    ((List.range (preperiod i + period i)).map (iter i)).Nodup := by
  revert i
  decide +kernel

private theorem exponent_succ (i : Fin 94) (n : Nat) :
    exponent i (n+1) =
      if exponent i n + 1 = preperiod i + period i then preperiod i else exponent i n + 1 := by
  unfold exponent
  rcases (cycle_bounds i).2.1 with h|h|h <;> rw [h] <;> split <;> split <;> split <;> omega

private theorem iter_exponent (i : Fin 94) (n : Nat) : iter i (exponent i n) = iter i n := by
  induction n with
  | zero =>
    have eq : exponent i 0 = 0 := by
      unfold exponent
      split
      · rfl
      · rename_i h
        simp [show preperiod i = 0 by omega]
    rw [eq]
  | succ n ih =>
    rw [exponent_succ]
    split
    · rename_i h
      rw [← (cycle_certificate i).1,← h,iter,ih,iter]
    · rw [iter,ih,iter]

private theorem jump_iter (i : Fin 94) (n : Nat) : jump i n = iter i n := by
  rw [← iter_exponent i n]
  have h := exponent_le i n
  unfold jump
  generalize exponent i n = k at *
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl <;> simp only [iter,start_left,compose_assoc]

theorem jump_rank (m : List Bool) (n : Nat) : jump (rank m) n = rank (copies m n) := by
  rw [jump_iter]
  induction n with
  | zero => rfl
  | succ n ih => rw [copies_add,rank_append,copies,copies,List.append_nil,iter,ih]

theorem jump_add (i : Fin 94) (m n : Nat) :
    jump i (m+n) = compose (jump i m) (jump i n) := by
  rw [← rank_reprMask i,jump_rank,copies_add,rank_append,jump_rank,jump_rank]

private theorem exponent_injective (i : Fin 94) (m n : Nat) (eq : jump i m = jump i n) :
    exponent i m = exponent i n := by
  let v := (List.range (preperiod i + period i)).map (iter i)
  have inside (k : Nat) : exponent i k < v.length := by
    simpa only [v,List.length_map,List.length_range] using exponent_lt i k
  have read (k : Nat) : v[exponent i k]'(inside k) = jump i k := by
    simp only [v,List.getElem_map,List.getElem_range,iter_exponent,jump_iter]
  have neq := List.pairwise_iff_getElem.mp (cycle_certificate i).2
  rcases Nat.lt_trichotomy (exponent i m) (exponent i n) with h|h|h
  · exact False.elim (neq _ _ (inside m) (inside n) h ((read m).trans (eq.trans (read n).symm)))
  · exact h
  · exact False.elim (neq _ _ (inside n) (inside m) h ((read n).trans (eq.symm.trans (read m).symm)))

/-- Exact equality of powers for each individual element, certifying both
    the minimal starting index and the minimal positive period. -/
theorem jump_iff (i : Fin 94) (m n : Nat) :
    jump i m = jump i n ↔ m = n ∨
      (preperiod i ≤ m ∧ preperiod i ≤ n ∧ m % period i = n % period i) := by
  have eq : jump i m = jump i n ↔ exponent i m = exponent i n :=
    ⟨exponent_injective i m n,fun h => by unfold jump; rw [h]⟩
  rw [eq]
  unfold exponent
  rcases (cycle_bounds i).2.1 with h|h|h <;> rw [h] <;> split <;> split <;> omega

/-- The masks 01 and 1 already force the common index and period. -/
theorem jump_uniform (m n : Nat) :
    (∀ i : Fin 94, jump i m = jump i n) ↔ m = n ∨ (3 ≤ m ∧ 3 ≤ n ∧ m % 6 = n % 6) := by
  simp only [jump_iff]
  constructor
  · intro h
    have a := h 4
    have b := h 2
    change m = n ∨ (3 ≤ m ∧ 3 ≤ n ∧ m % 2 = n % 2) at a
    change m = n ∨ (1 ≤ m ∧ 1 ≤ n ∧ m % 3 = n % 3) at b
    omega
  · intro h i
    obtain ⟨small,p,_⟩ := cycle_bounds i
    rcases p with p|p|p <;> rw [p] <;> omega

theorem uniform_period_iff (a p : Nat) (positive : 0 < p) :
    (∀ i : Fin 94, ∀ n : Nat, a ≤ n → jump i (n+p) = jump i n) ↔ 3 ≤ a ∧ 6 ∣ p := by
  constructor
  · intro h
    have eq := (jump_uniform (a+p) a).mp (fun i => h i a (Nat.le_refl a))
    omega
  · intro h i n hn
    exact (jump_uniform (n+p) n).mpr (by omega) i

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Priority.Code

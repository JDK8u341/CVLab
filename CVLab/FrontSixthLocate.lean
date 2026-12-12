import Std

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Locate

/-- Bisect a bracket `[lo, hi]` of cumulative counts. Each nonterminal
    step probes a single interior cut and increments the probe counter. -/
@[nospecialize] private def run (f : Nat → Nat) (z : Nat) :
    Nat → Nat → Nat → Nat → Nat × Nat
  | 0, lo, _, calls => (lo, calls)
  | fuel+1, lo, hi, calls =>
    if lo+1 < hi then
      let mid := (lo+hi)/2
      if f mid ≤ z then run f z fuel mid hi (calls+1)
      else run f z fuel lo mid (calls+1)
    else (lo, calls)

/-- Locate the bucket containing `z` among `M+1` consecutive buckets. -/
@[nospecialize] def find (f : Nat → Nat) (M z : Nat) : Nat :=
  (run f z ((M+1).log2+1) 0 (M+1) 0).1

/-- Number of calls to `f` by the same search, excluding the cost of
    computing any individual value of `f`. -/
@[nospecialize] def steps (f : Nat → Nat) (M z : Nat) : Nat :=
  (run f z ((M+1).log2+1) 0 (M+1) 0).2

private theorem run_bounds (f : Nat → Nat) (z fuel lo hi calls : Nat) (ord : lo < hi) :
    let out := run f z fuel lo hi calls
    lo ≤ out.1 ∧ out.1 < hi ∧ out.2 ≤ calls + fuel := by
  induction fuel generalizing lo hi calls with
  | zero => simp [run, ord]
  | succ fuel ih =>
    simp only [run]
    split
    · split
      · have h := ih ((lo+hi)/2) hi (calls+1) (by omega)
        omega
      · have h := ih lo ((lo+hi)/2) (calls+1) (by omega)
        omega
    · simp [ord]

theorem find_le (f : Nat → Nat) (M z : Nat) : find f M z ≤ M :=
  Nat.le_of_lt_succ (run_bounds f z ((M+1).log2+1) 0 (M+1) 0 (by omega)).2.1

theorem steps_le (f : Nat → Nat) (M z : Nat) :
    steps f M z ≤ (M+1).log2+1 := by
  simpa only [steps, Nat.zero_add] using
    (run_bounds f z ((M+1).log2+1) 0 (M+1) 0 (by omega)).2.2

private theorem run_congr (f g : Nat → Nat) (z fuel lo hi calls : Nat)
    (agree : ∀ i, lo < i → i < hi → f i = g i) :
    run f z fuel lo hi calls = run g z fuel lo hi calls := by
  induction fuel generalizing lo hi calls with
  | zero => rfl
  | succ fuel ih =>
    simp only [run]
    split
    · rw [agree ((lo+hi)/2) (by omega) (by omega)]
      split <;> exact ih _ _ _ (fun i l h => agree i (by omega) (by omega))
    · rfl

/-- Only cuts `1,...,M` are needed. The two end values serve as hypotheses
    for correctness and need not be computed in the search. -/
theorem interior (f g : Nat → Nat) (M z : Nat)
    (agree : ∀ i, 0 < i → i ≤ M → f i = g i) :
    find f M z = find g M z ∧ steps f M z = steps g M z := by
  have h := run_congr f g z ((M+1).log2+1) 0 (M+1) 0
    (fun i l r => agree i l (Nat.le_of_lt_succ r))
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

private theorem bracket (f : Nat → Nat) (z fuel lo hi calls : Nat)
    (strict : ∀ {a b}, a < b → f a < f b)
    (low : f lo ≤ z) (high : z < f hi) (width : hi-lo ≤ 2^fuel) :
    let i := (run f z fuel lo hi calls).1
    f i ≤ z ∧ z < f (i+1) := by
  have close : ∀ a b, z < f b → b ≤ a+1 → z < f (a+1) := by
    intro a b h tight
    rcases Nat.eq_or_lt_of_le tight with e | e
    · rwa [← e]
    · exact Nat.lt_trans h (strict e)
  induction fuel generalizing lo hi calls with
  | zero =>
    simp only [Nat.pow_zero] at width
    exact ⟨low, close lo hi high (by omega)⟩
  | succ fuel ih =>
    rw [Nat.pow_succ] at width
    simp only [run]
    split
    · split
      · exact ih _ _ _ (by assumption) high (by omega)
      · exact ih _ _ _ low (by omega) (by omega)
    · exact ⟨low, close lo hi high (by omega)⟩

theorem spec (f : Nat → Nat) (M z : Nat)
    (strict : ∀ {a b}, a < b → f a < f b) (low : f 0 ≤ z) (high : z < f (M+1)) :
    find f M z ≤ M ∧ f (find f M z) ≤ z ∧ z < f (find f M z+1) := by
  refine ⟨find_le f M z, bracket f z ((M+1).log2+1) 0 (M+1) 0 strict low high ?_⟩
  exact Nat.le_of_lt (Nat.lt_log2_self (n := M+1))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Dense.Locate

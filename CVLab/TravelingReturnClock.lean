import CVLab.Stack

namespace CVLab.TravelingReturnClock

def phase (period : Nat) (z : Int) : Nat := (z % (period : Int)).toNat

def displacement (drift : Point) (q : Int) : Point := (q*drift.1,q*drift.2)

/-- An integer clock is represented by whole signed translations and a
    nonnegative residual phase. The latter is strictly below a positive period. -/
def run (rule : Rule) (period : Nat) (drift : Point) (z : Int) (c : Config) : Config :=
  shift (displacement drift (z / (period : Int))) (evolve rule (phase period z) c)

private theorem phase_cast (period : Nat) (positive : 0 < period) (z : Int) :
    (phase period z : Int) = z % (period : Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem phase_lt (period : Nat) (positive : 0 < period) (z : Int) :
    phase period z < period := by
  have h := phase_cast period positive z
  have b := Int.emod_lt_of_pos z (show (0 : Int) < period by omega)
  omega

private theorem displacement_add (v : Point) (a b : Int) :
    add (displacement v a) (displacement v b) = displacement v (a+b) := by
  apply Prod.ext <;> simp [add,displacement,Int.add_mul]

private theorem returns_phase (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (cert : returns rule period drift c) (n : Nat) :
    returns rule period drift (evolve rule n c) := by
  unfold returns
  rw [← evolve_add,Nat.add_comm,repeat_return rule cert]

theorem run_returns (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (_positive : 0 < period) (cert : returns rule period drift c) (z : Int) :
    returns rule period drift (run rule period drift z c) := by
  unfold returns run
  rw [evolve_shift,returns_phase rule cert,← shift_add,← shift_add]
  have comm (a b : Point) : add a b = add b a := by apply Prod.ext <;> simp [add,Int.add_comm]
  rw [comm drift]

theorem run_zero (rule : Rule) (period : Nat) (drift : Point) (c : Config) :
    run rule period drift 0 c = c := by
  funext p; simp [run,phase,displacement,shift,sub,evolve]

/-- Negative components and negative cycle counts use the same Euclidean
    carry rule as positive ones. The only physical reduction in the proof
    replaces one complete residual period by its certified displacement. -/
theorem run_add (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (positive : 0 < period) (cert : returns rule period drift c) (s t : Int) :
    run rule period drift (s+t) c = run rule period drift t (run rule period drift s c) := by
  let p : Int := ↑period
  have hp : 0 < p := by dsimp [p]; omega
  have hs := phase_cast period positive s
  have ht := phase_cast period positive t
  have hst := phase_cast period positive (s+t)
  change (phase period s : Int) = s % p at hs
  change (phase period t : Int) = t % p at ht
  change (phase period (s+t) : Int) = (s+t) % p at hst
  have lo := Int.emod_nonneg s (Int.ne_of_gt hp)
  have lo' := Int.emod_nonneg t (Int.ne_of_gt hp)
  have hi := Int.emod_lt_of_pos s hp
  have hi' := Int.emod_lt_of_pos t hp
  have quot := Int.add_ediv_of_pos (a := s) (b := t) hp
  have rem := Int.add_emod s t p
  unfold run
  change shift (displacement drift ((s+t)/p)) _ =
    shift (displacement drift (t/p)) (evolve rule _ (shift (displacement drift (s/p)) _))
  rw [evolve_shift,← shift_add,displacement_add,← evolve_add]
  by_cases carry : p ≤ s%p + t%p
  · rw [if_pos carry] at quot
    have low : 0 ≤ s%p+t%p-p := by omega
    have high : s%p+t%p-p < p := by omega
    have normalized : (s%p+t%p)%p = s%p+t%p-p := by
      have h := Int.add_emod_self (a := s%p+t%p-p) (b := p)
      have cancel : s%p+t%p-p+p = s%p+t%p := by omega
      rwa [cancel,Int.emod_eq_of_lt low high] at h
    have relation : phase period s + phase period t = period + phase period (s+t) := by
      dsimp only [p] at *; omega
    rw [relation,repeat_return rule cert,← shift_add,quot]
    have step : drift = displacement drift 1 := by apply Prod.ext <;> simp [displacement]
    conv => rhs; arg 1; arg 2; rw [step]
    rw [displacement_add,Int.add_comm (t / p) (s / p)]
  · rw [if_neg carry,Int.add_zero] at quot
    rw [Int.emod_eq_of_lt (a := s%p+t%p) (by omega) (by omega)] at rem
    have relation : phase period s + phase period t = phase period (s+t) := by omega
    rw [quot,relation,Int.add_comm (t / p) (s / p)]

private theorem run_one (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (positive : 0 < period) (cert : returns rule period drift c) : run rule period drift 1 c = step rule c := by
  by_cases one : period = 1
  · subst period
    simpa [run,phase,displacement,evolve] using cert.symm
  · have lt : (1 : Int) < period := by omega
    funext p
    simp [run,phase,displacement,shift,sub,Int.ediv_eq_zero_of_lt (by decide) lt,
      Int.emod_eq_of_lt (by decide) lt,evolve]

theorem run_nat (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (positive : 0 < period) (cert : returns rule period drift c) (t : Nat) :
    run rule period drift (t : Int) c = evolve rule t c := by
  induction t with
  | zero => exact run_zero ..
  | succ t ih =>
    rw [Int.natCast_succ,run_add rule positive cert,run_one rule positive (run_returns rule positive cert _),ih]
    rfl

theorem run_reverse (rule : Rule) {period : Nat} {drift : Point} {c : Config}
    (positive : 0 < period) (cert : returns rule period drift c) (z : Int) :
    run rule period drift (-z) (run rule period drift z c) = c := by
  rw [← run_add rule positive cert,show z + -z = 0 by omega,run_zero]

end CVLab.TravelingReturnClock

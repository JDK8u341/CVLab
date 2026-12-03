import CVLab.MiddleRowInterface

namespace CVLab.MovingClockCapacity

/-- A bound on one coordinate and a single live cell suffice. The other
    coordinate and even the size of the support can be unbounded. -/
private def LeftEdge (f : Config) (v : Int) : Prop :=
  (∃ y, f (v,y) = true) ∧ ∀ p, f p = true → v ≤ p.1

private theorem leftmost (f : Config) (lo : Int) (bound : ∀ q, f q = true → lo ≤ q.1)
    (p : Point) (on : f p = true) : ∃ v, LeftEdge f v := by
  by_cases smaller : ∃ q, f q = true ∧ q.1 < p.1
  · obtain ⟨q,hq,lt⟩ := smaller
    exact leftmost f lo bound q hq
  · exact ⟨p.1,⟨p.2,on⟩,fun q hq => by
      apply Int.le_of_not_gt
      exact fun low => smaller ⟨q,hq,low⟩⟩
termination_by (p.1-lo).toNat
decreasing_by have := bound q hq; omega

private theorem edge_shift {f : Config} {v : Int} (h : LeftEdge f v) (d : Point) :
    LeftEdge (shift d f) (v+d.1) := by
  constructor
  · obtain ⟨y,lit⟩ := h.1
    exact ⟨y+d.2, by simpa [shift,sub] using lit⟩
  · intro p lit
    have b := h.2 (sub p d) lit
    simp only [sub] at b
    omega

private theorem edge_unique {f : Config} {u v : Int} (a : LeftEdge f u) (b : LeftEdge f v) : u=v := by
  obtain ⟨x,hx⟩ := a.1
  obtain ⟨y,hy⟩ := b.1
  exact Int.le_antisymm (a.2 (v,y) hy) (b.2 (u,x) hx)

private theorem edge_cycles (r : Rule) (seed : Config) (period : Nat) (d : Point)
    (move : evolve r period seed = shift d seed) {v : Int} (edge : LeftEdge seed v) (k : Nat) :
    LeftEdge (evolve r (k*period) seed) (v+k*d.1) := by
  induction k with
  | zero => simpa [evolve] using edge
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm,repeat_return r move]
    have next := edge_shift ih d
    simpa [Int.natCast_succ,Int.add_mul,Int.add_assoc] using next

/-- Equality at two times of one deterministic trajectory entails equality
    at any common integer multiple of those times. -/
theorem equal_at_multiples (r : Rule) (seed : Config) {s t : Nat}
    (same : evolve r s seed = evolve r t seed) (k : Nat) :
    evolve r (k*s) seed = evolve r (k*t) seed := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      evolve r ((k+1)*s) seed = evolve r (k*s) (evolve r s seed) := by
        rw [Nat.succ_mul,Nat.add_comm,evolve_add]
      _ = evolve r (k*s) (evolve r t seed) := congrArg _ same
      _ = evolve r t (evolve r (k*s) seed) := by rw [← evolve_add,← evolve_add,Nat.add_comm]
      _ = evolve r t (evolve r (k*t) seed) := congrArg _ ih
      _ = evolve r ((k+1)*t) seed := by rw [Nat.succ_mul,evolve_add]

/-- Exact absolute configurations distinguish every natural clock, including
    times lying in different phases of a translational return. -/
theorem time_injective (r : Rule) (seed : Config) (period : Nat) (d : Point)
    (move : evolve r period seed = shift d seed) (forward : 0 < d.1) (lower : Int)
    (bounded : ∀ p, seed p = true → lower ≤ p.1) (lit : ∃ p, seed p = true)
    {s t : Nat} (same : evolve r s seed = evolve r t seed) : s=t := by
  obtain ⟨p,hp⟩ := lit
  obtain ⟨v,h⟩ := leftmost seed lower bounded p hp
  have a := edge_cycles r seed period d move h s
  have b := edge_cycles r seed period d move h t
  have eq := equal_at_multiples r seed same period
  rw [Nat.mul_comm period s,Nat.mul_comm period t] at eq
  rw [eq] at a
  have e := edge_unique a b
  have times : (s : Int)*d.1 = (t : Int)*d.1 := by omega
  have cancel := (Int.mul_eq_mul_right_iff (Int.ne_of_gt forward)).mp times
  omega

/-- An arbitrary decoder of a fixed trajectory needs exactly one distinct
    label per possible time when times give distinguishable planes. -/
theorem clock_budget_iff (planes : Nat → Config) (injective : ∀ {s t}, planes s = planes t → s=t)
    (horizon labels : Nat) :
    (∃ (encode : Fin horizon → Fin labels) (answer : Fin labels → Config),
      ∀ t, answer (encode t) = planes t.val) ↔ horizon ≤ labels := by
  constructor
  · rintro ⟨encode,answer,ok⟩
    exact finCode_card_le encode fun a b e => Fin.ext (injective ((ok a).symm.trans ((congrArg answer e).trans (ok b))))
  · intro fits
    exact ⟨fun t => t.castLE fits,fun c => planes c.val,fun _ => rfl⟩

theorem no_finite_clock_code (planes : Nat → Config) (injective : ∀ {s t}, planes s = planes t → s=t)
    (labels : Nat) :
    ¬ ∃ (encode : Nat → Fin labels) (answer : Fin labels → Config), ∀ t, answer (encode t) = planes t := by
  rintro ⟨encode,answer,ok⟩
  have h := (clock_budget_iff planes injective (labels+1) labels).mp
    ⟨fun t => encode t.val,answer,fun t => ok t.val⟩
  omega

end CVLab.MovingClockCapacity

import CVLab.PlanarIndexFlight

namespace CVLab.PlanarIndex

open PlanarRaster

/-- Absent data bits are empty tiles. -/
def optional (on : Bool) (X : Config) := if on then X else emptyConfig

theorem optional_evolve (high on : Bool) (X : Config) (t : Nat) :
    evolve (rasterRule high) t (optional on X) =
      optional on (evolve (rasterRule high) t X) := by
  cases on
  · exact steady _ emptyConfig (step_empty _ (quiet high)) t
  · rfl

theorem optional_hit {on : Bool} {X : Config} {p : Point} (h : optional on X p = true) :
    X p = true := by cases on <;> simp [optional,emptyConfig] at h <;> exact h

def selector (high : Bool) (k : Nat) := merge (finitePattern (latch high)) (timer high k)

def reader (high on : Bool) (k : Nat) :=
  merge (optional on (packet high k)) (selector high k)

theorem latch_bounds (high : Bool) (p : Point) (hit : finitePattern (latch high) p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 3 ∧ 8 ≤ p.2 ∧ p.2 ≤ 11 := by
  rcases p with ⟨x,y⟩
  cases high <;> simp [latch,finitePattern] at hit <;> simp only [Prod.fst,Prod.snd] <;> omega

theorem settled_bounds (high on : Bool) (p : Point) (hit : finitePattern (settled high on) p = true) :
    0 ≤ p.1 ∧ p.1 ≤ 7 ∧ 9 ≤ p.2 ∧ p.2 ≤ 11 := by
  rcases p with ⟨x,y⟩
  cases high <;> cases on <;> simp [settled,finitePattern] at hit <;>
    simp only [Prod.fst,Prod.snd] <;> omega

theorem selector_early (high : Bool) (k t : Nat) (early : t ≤ 48*k) :
    evolve (rasterRule high) t (selector high k) =
      merge (finitePattern (latch high)) (evolve (rasterRule high) t (timer high k)) := by
  rw [selector,merge_evolve _ (quiet high),steady _ _ (latch_fixed high)]
  intro i lt
  rw [steady _ _ (latch_fixed high)]
  intro p q a b near
  have := latch_bounds high p a
  have := timer_bound high k i q b
  omega

theorem reader_early (high on : Bool) (k t : Nat) (early : t ≤ 48*k) :
    evolve (rasterRule high) t (reader high on k) =
      merge (optional on (evolve (rasterRule high) t (packet high k)))
        (merge (finitePattern (latch high)) (evolve (rasterRule high) t (timer high k))) := by
  rw [reader,merge_evolve _ (quiet high),selector_early high k t early,optional_evolve]
  intro i lt
  rw [selector_early high k i (by omega),optional_evolve]
  intro p q a b near
  have := packet_bound high k i p (optional_hit a)
  rcases Bool.or_eq_true_iff.mp b with latchLit|timerLit
  · have h := latch_bounds high q latchLit
    omega
  · have h := timer_bound high k i q timerLit
    omega

theorem rendezvous (high on : Bool) (k : Nat) :
    evolve (rasterRule high) (48*k) (reader high on k) =
      finitePattern (tile high on) := by
  rw [reader_early high on k _ (by omega),packet_arrives,timer_arrives,merge_lists]
  cases on
  · exact merge_lists [] _
  · exact merge_lists _ _

theorem reader_late (high on : Bool) (k t : Nat) (late : 48*k+26 ≤ t) :
    evolve (rasterRule high) t (reader high on k) = finitePattern (settled high on) := by
  rw [show t = 48*k+(26+(t-(48*k+26))) by omega,evolve_add,rendezvous,evolve_add,
    tile_settles,steady _ _ (settled_fixed high on)]

/-- Before the rendezvous only the addressed packet can occupy the
    lower strip. During the next 26 ticks the whole collision stays in
    a small box. Afterwards only still lifes above the strip can remain. -/
theorem reader_bounds (high on : Bool) (k t : Nat) (p : Point)
    (hit : evolve (rasterRule high) t (reader high on k) p = true) :
    0 ≤ p.2 ∧ p.2 ≤ 12 ∧
      (8 ≤ p.2 ∨
       (t ≤ 48*k ∧ 2*((t/4 : Nat) : Int)-24*(k : Int)-8 ≤ p.1 ∧
          p.1 ≤ 2*((t/4 : Nat) : Int)-24*(k : Int)+1) ∨
       (48*k ≤ t ∧ t ≤ 48*k+26 ∧ -8 ≤ p.1 ∧ p.1 ≤ 12)) := by
  by_cases early : t ≤ 48*k
  · rw [reader_early _ _ _ _ early] at hit
    rcases Bool.or_eq_true_iff.mp hit with a|b
    · have := packet_bound high k t p (optional_hit a)
      omega
    rcases Bool.or_eq_true_iff.mp b with c|d
    · have := latch_bounds high p c
      omega
    · have := timer_bound high k t p d
      omega
  by_cases late : 48*k+26 ≤ t
  · rw [reader_late high on k t late] at hit
    have := settled_bounds high on p hit
    omega
  · rw [show t = 48*k+(t-48*k) by omega,evolve_add,rendezvous] at hit
    have := tile_sweep high on (t-48*k) (by omega) p hit
    omega

/-- No other data packet, earlier or later, interferes with the addressed
    channel, even after the selected bit has already been recorded. -/
theorem reader_isolated (high on : Bool) (k i t : Nat) (different : i ≠ k) :
    Apart (evolve (rasterRule high) t (packet high i))
      (evolve (rasterRule high) t (reader high on k)) := by
  intro p q a b near
  have h := packet_bound high i t p a
  obtain ⟨_,_,above | flight | collision⟩ := reader_bounds high on k t q b <;> omega

end CVLab.PlanarIndex

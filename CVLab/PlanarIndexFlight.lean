import CVLab.PlanarIndexTile
import CVLab.Stack
import CVLab.Locality

namespace CVLab.PlanarIndex

open PlanarRaster

/-- Every radius-one update sees at most one of the two live sets. -/
def Apart (X Y : Config) : Prop :=
  ∀ p q, X p = true → Y q = true → ¬ within 2 p q

theorem Apart.flip {X Y : Config} (h : Apart X Y) : Apart Y X := by
  intro p q a b near
  exact h q p b a (by omega)

def merge (X Y : Config) : Config := fun p => X p || Y p

theorem merge_shift (d : Point) (X Y : Config) :
    shift d (merge X Y) = merge (shift d X) (shift d Y) := rfl

theorem merge_lists (xs ys : List Point) :
    merge (finitePattern xs) (finitePattern ys) = finitePattern (xs ++ ys) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [merge,finitePattern]

theorem quiet (high : Bool) : rasterRule high false 0 = false := by cases high <;> rfl

theorem vacuum (r : Rule) (q : r false 0 = false) (p : Point) (X : Config)
    (dark : ∀ u, within 1 p u → X u = false) : step r X p = false := by
  have same : agreeWithin 1 p X emptyConfig := dark
  rw [step_local r same,step_empty r q]
  rfl

theorem merge_step (r : Rule) (q : r false 0 = false) (X Y : Config) (sep : Apart X Y) :
    step r (merge X Y) = merge (step r X) (step r Y) := by
  funext p
  by_cases hit : ∃ u, within 1 p u ∧ X u = true
  · obtain ⟨u,near,live⟩ := hit
    have dark (v) (close : within 1 p v) : Y v = false := by
      exact Bool.eq_false_iff.mpr fun e => sep u v live e (by omega)
    have same : agreeWithin 1 p (merge X Y) X := by
      intro v close
      simp only [merge,dark _ close,Bool.or_false]
    simp only [step_local r same,merge,vacuum r q p Y dark,Bool.or_false]
  · have dark (v) (close : within 1 p v) : X v = false := by
      exact Bool.eq_false_iff.mpr fun e => hit ⟨v,close,e⟩
    have same : agreeWithin 1 p (merge X Y) Y := by
      intro v close
      simp only [merge,dark _ close,Bool.false_or]
    simp only [step_local r same,merge,vacuum r q p X dark,Bool.false_or]

theorem merge_evolve (r : Rule) (q : r false 0 = false) (X Y : Config) (n : Nat)
    (sep : ∀ t < n, Apart (evolve r t X) (evolve r t Y)) :
    evolve r n (merge X Y) = merge (evolve r n X) (evolve r n Y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [evolve,evolve,evolve,ih (fun t lt => sep t (by omega))]
    exact merge_step r q _ _ (sep n (by omega))

/-- Simultaneous disjoint evolution of any finite list of components.
    The support condition is needed at all proper prefixes, not just at
    the initial and final snapshots. -/
def layer {I : Type} (xs : List I) (F : I → Config) : Config :=
  fun p => xs.any fun i => F i p

theorem layer_iff {I : Type} (xs : List I) (F : I → Config) (p : Point) :
    layer xs F p = true ↔ ∃ i ∈ xs, F i p = true := List.any_eq_true

theorem layer_evolve {I : Type} (r : Rule) (q : r false 0 = false)
    (xs : List I) (nodup : xs.Nodup) (F : I → Config) (n : Nat)
    (sep : ∀ t < n, ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j →
      Apart (evolve r t (F i)) (evolve r t (F j))) :
    evolve r n (layer xs F) = layer xs (fun i => evolve r n (F i)) := by
  induction xs generalizing n with
  | nil =>
    change evolve r n emptyConfig = emptyConfig
    clear sep
    induction n with
    | zero => rfl
    | succ n ih => rw [evolve,ih,step_empty r q]
  | cons i xs ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp nodup
    have tail (t : Nat) (le : t ≤ n) :
        evolve r t (layer xs F) = layer xs (fun j => evolve r t (F j)) :=
      ih distinct t fun k lt a ha b hb ab => sep k (by omega) a (by simp [ha]) b (by simp [hb]) ab
    change evolve r n (merge (F i) (layer xs F)) =
      merge (evolve r n (F i)) (layer xs (fun j => evolve r n (F j)))
    rw [merge_evolve r q,tail n (by omega)]
    intro t lt
    rw [tail t (by omega)]
    intro p u a b
    obtain ⟨j,hj,h⟩ := (layer_iff ..).mp b
    exact sep t lt i (by simp) j (by simp [hj]) (by intro e; subst j; contradiction) p u a h

theorem steady (r : Rule) (X : Config) (fixed : step r X = X) (n : Nat) : evolve r n X = X := by
  induction n with
  | zero => rfl
  | succ n ih => rw [evolve,ih,fixed]

private theorem flight (r : Rule) (X : Config) (d : Int)
    (cycle : evolve r 4 X = shift (d,0) X) (n : Nat) :
    evolve r n X = shift (d*((n/4 : Nat) : Int),0) (evolve r (n%4) X) := by
  have loop (k : Nat) : evolve r (4*k) X = shift (d*(k : Int),0) X := by
    induction k with
    | zero =>
      funext p
      simp [evolve,shift,sub]
    | succ k ih =>
      rw [Nat.mul_succ,evolve_add,ih,evolve_shift,cycle,← shift_add]
      simp [add,Int.mul_add]
  have h := evolve_add r (4*(n/4)) (n%4) X
  rw [show 4*(n/4)+n%4 = n by omega,loop,evolve_shift] at h
  exact h

def packet (high : Bool) (i : Nat) := shift (-24*(i : Int),0) (finitePattern (data high))
def timer (high : Bool) (k : Nat) := shift (24*(k : Int),0) (finitePattern (clock high))

theorem packet_flight (high : Bool) (i t : Nat) :
    evolve (rasterRule high) t (packet high i) =
      shift (2*((t/4 : Nat) : Int)-24*(i : Int),0)
        (evolve (rasterRule high) (t%4) (finitePattern (data high))) := by
  rw [packet,evolve_shift,flight _ _ _ (data_cycle high),← shift_add]
  rw [show add (-24*(i : Int),0) (2*((t/4 : Nat) : Int),0) =
    (2*((t/4 : Nat) : Int)-24*(i : Int),0) by apply Prod.ext <;> simp only [add] <;> omega]

theorem timer_flight (high : Bool) (i t : Nat) :
    evolve (rasterRule high) t (timer high i) =
      shift (24*(i : Int)-2*((t/4 : Nat) : Int),0)
        (evolve (rasterRule high) (t%4) (finitePattern (clock high))) := by
  rw [timer,evolve_shift,flight _ _ _ (clock_cycle high),← shift_add]
  congr 1

theorem packet_bound (high : Bool) (i t : Nat) (p : Point)
    (hit : evolve (rasterRule high) t (packet high i) p = true) :
    2*((t/4 : Nat) : Int)-24*(i : Int)-8 ≤ p.1 ∧ p.1 ≤ 2*((t/4 : Nat) : Int)-24*(i : Int)+1 ∧
    1 ≤ p.2 ∧ p.2 ≤ 5 := by
  rw [packet_flight,shift] at hit
  have h := data_sweep high _ (by omega) _ hit
  simp only [sub] at h
  omega

theorem timer_bound (high : Bool) (i t : Nat) (p : Point)
    (hit : evolve (rasterRule high) t (timer high i) p = true) :
    24*(i : Int)-2*((t/4 : Nat) : Int)+6 ≤ p.1 ∧ p.1 ≤ 24*(i : Int)-2*((t/4 : Nat) : Int)+12 ∧
    8 ≤ p.2 ∧ p.2 ≤ 12 := by
  rw [timer_flight,shift] at hit
  have h := clock_sweep high _ (by omega) _ hit
  simp only [sub] at h
  omega

theorem packet_apart (high : Bool) {i j : Nat} (different : i ≠ j) (t : Nat) :
    Apart (evolve (rasterRule high) t (packet high i))
      (evolve (rasterRule high) t (packet high j)) := by
  intro p q a b near
  have hi := packet_bound high i t p a
  have hj := packet_bound high j t q b
  omega

theorem packet_arrives (high : Bool) (k : Nat) :
    evolve (rasterRule high) (48*k) (packet high k) = finitePattern (data high) := by
  rw [packet_flight,show 48*k%4 = 0 by omega,
    show 2*((48*k/4 : Nat) : Int)-24*(k : Int) = 0 by omega]
  funext p
  simp [shift,evolve,sub]

theorem timer_arrives (high : Bool) (k : Nat) :
    evolve (rasterRule high) (48*k) (timer high k) = finitePattern (clock high) := by
  rw [timer_flight,show 48*k%4 = 0 by omega,
    show 24*(k : Int)-2*((48*k/4 : Nat) : Int) = 0 by omega]
  funext p
  simp [shift,evolve,sub]

end CVLab.PlanarIndex

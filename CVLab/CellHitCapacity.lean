import CVLab.AdaptiveTranscriptCapacity
import CVLab.SlotInteraction

namespace CVLab.AdaptiveCellQueries

/-- The list is only used to state and prove the query bound. A policy receives
    one cell at a time and never needs to construct this list. -/
def hits (family : Fin n → Config) (q : Point) : List (Fin n) :=
  (List.finRange n).filter fun i => family i q

private theorem single_candidate (xs : List α) (distinct : xs.Nodup)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, x = y) : xs.length ≤ 1 := by
  match xs with
  | [] | [_] => simp
  | a :: b :: rest =>
    exact False.elim ((List.nodup_cons.mp distinct).1
      ((same a (by simp) b (by simp)) ▸ List.mem_cons_self))

private theorem split_length (xs : List α) (test : α → Bool) :
    (xs.filter test).length + (xs.filter fun i => !(test i)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : test x <;> simp [h,ih] <;> omega

/-- The false branch can use the full remaining capacity. The true branch
    can use at most that capacity and at most the cell's hit limit. -/
def hitCapacity (d : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => hitCapacity d k + min d (hitCapacity d k)

private theorem capacity_positive (d k : Nat) : 1 ≤ hitCapacity d k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (Nat.le_add_right ..)

theorem hitCapacity_linear (d k : Nat) : hitCapacity d k ≤ 1+d*k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have cap := Nat.min_le_left d (hitCapacity d k)
    simp only [hitCapacity,Nat.mul_succ]
    omega

private theorem per_state (p : Policy State Answer) (family : Fin n → Config)
    (answer : Fin n → Answer) (injective : ∀ i j, answer i = answer j → i = j)
    (limit : ∀ q, (hits family q).length ≤ d) (k : Nat) (s : State)
    (xs : List (Fin n)) (included : xs.Sublist (List.finRange n))
    (correct : ∀ i ∈ xs, (trace p (family i) s k).2 = some (answer i)) :
    xs.length ≤ hitCapacity d k := by
  have nodup := List.Nodup.sublist included (finRange_distinct n)
  induction k generalizing s xs with
  | zero =>
    apply single_candidate xs nodup
    intro i hi j hj
    apply injective i j
    apply Option.some.inj
    rw [← correct i hi,← correct j hj]
    cases e : p.next s <;> simp [trace,e]
  | succ k ih =>
    cases next : p.next s with
    | inl a =>
      have bound := single_candidate xs nodup (fun i hi j hj => by
        apply injective i j
        have li : a = answer i := by simpa [trace,next] using correct i hi
        have lj : a = answer j := by simpa [trace,next] using correct j hj
        exact li.symm.trans lj)
      exact Nat.le_trans bound (capacity_positive d (k+1))
    | inr pair =>
      obtain ⟨q,more⟩ := pair
      let light := xs.filter fun i => family i q
      let dark := xs.filter fun i => !family i q
      have branch (bit : Bool) (ys : List (Fin n)) (sub : ys.Sublist xs)
          (same : ∀ i ∈ ys, family i q = bit) :
          ys.length ≤ hitCapacity d k :=
        ih (more bit) ys (sub.trans included)
          (fun i hi => by simpa [trace,next,same i hi] using correct i (sub.subset hi))
          (nodup.sublist sub)
      have cap := Nat.le_min.mpr ⟨
        Nat.le_trans (included.filter (fun i => family i q)).length_le (limit q),
        branch true light List.filter_sublist (fun i hi => (List.mem_filter.mp hi).2)⟩
      have rest := branch false dark List.filter_sublist (fun i hi => by
        have bit := (List.mem_filter.mp hi).2
        simpa using bit)
      have sum := split_length xs (fun i => family i q)
      change light.length ≤ min d (hitCapacity d k) at cap
      change light.length + dark.length = xs.length at sum
      rw [hitCapacity]
      omega

theorem bounded_hits_capacity (p : Policy State Answer) (family : Fin n → Config)
    (answer : Fin n → Answer) (injective : ∀ i j, answer i = answer j → i=j)
    (d : Nat) (limit : ∀ q, (hits family q).length ≤ d) (budget : Nat)
    (correct : ∀ i, (trace p (family i) p.start budget).2 = some (answer i)) :
    n ≤ hitCapacity d budget := by
  simpa using per_state p family answer injective limit budget p.start (List.finRange n)
    (List.Sublist.refl _) (fun i _ => correct i)

theorem single_hit_bound (family : Fin n → Config)
    (disjoint : ∀ i j q, family i q = true → family j q = true → i = j) (q : Point) :
    (hits family q).length ≤ 1 := by
  apply single_candidate _ ((finRange_distinct n).sublist (List.filter_sublist))
  intro i hi j hj
  exact disjoint i j q (List.mem_filter.mp hi).2 (List.mem_filter.mp hj).2

/-- At a fixed queried cell, different translations give different
    candidate positions inside the finite seed's support. -/
theorem translated_hits (cells : List Point) (offset : Fin n → Point)
    (distinct : ∀ a b, offset a = offset b → a=b) (q : Point) :
    (hits (fun i => shift (offset i) (finitePattern cells)) q).length ≤ cells.length := by
  let on := hits (fun i => shift (offset i) (finitePattern cells)) q
  let localSite (i : Fin n) := sub q (offset i)
  have injective (a b : Fin n) (eq : localSite a = localSite b) : a=b := by
    apply distinct
    have x := congrArg Prod.fst eq
    have y := congrArg Prod.snd eq
    dsimp [localSite,sub] at x y
    exact Prod.ext (by omega) (by omega)
  have unique : (on.map localSite).Nodup :=
    List.pairwise_map.mpr ((List.filter_sublist.nodup (finRange_distinct n)).imp
      (fun ne eq => ne (injective _ _ eq)))
  have sublist : ∀ p ∈ on.map localSite, p ∈ cells := by
    intro p mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2
  simpa only [List.length_map] using nodup_length_of_subset (on.map localSite) cells unique sublist

end CVLab.AdaptiveCellQueries

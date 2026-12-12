import CVLab.FrontSixthHorizonForm

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

open FrontFifth.History (phaseOf)

/-- The first four ages and the changes of either capped offset
    relative to four generations earlier. Overlapping intervals are
    emitted once, in increasing order, with no loop across the gaps. -/
def ages (a b : Nat) : List Nat :=
  let lo := (min a b+1)/2
  let hi := (max a b+1)/2
  let left := max 64 (lo+1)
  let right := max (max 64 (lo+12)) (hi+1)
  List.range' 60 4 ++ List.range' left (lo+12-left) ++ List.range' right (hi+12-right)

theorem ages_length (a b : Nat) : (ages a b).length ≤ 26 := by
  simp only [ages,List.length_append,List.length_range']
  omega

private theorem mem_ages {a b s : Nat} :
    s ∈ ages a b ↔ 60 ≤ s ∧ (s < 64 ∨
      (a+1)/2 < s ∧ s ≤ (a+1)/2+11 ∨ (b+1)/2 < s ∧ s ≤ (b+1)/2+11) := by
  simp only [ages,List.mem_append,List.mem_range'_1]
  omega

theorem ages_late {a b s : Nat} (h : s ∈ ages a b) : 60 ≤ s := (mem_ages.mp h).1

private theorem constant_since (x t s : Nat) (early : s ≤ t)
    (lo : (x+1)/2 < t → min t ((x+1)/2+8) ≤ s) :
    min 15 (2*s-1-x) = min 15 (2*t-1-x) := by omega

/-- Choose a phase representative no earlier than the start of either
    current plateau. On a ramp the current age itself is retained. -/
theorem ages_cover (a b t : Nat) (late : 60 ≤ t) :
    ∃ s ∈ ages a b, phaseOf s = phaseOf t ∧
      min 15 (2*s-1-a) = min 15 (2*t-1-a) ∧ min 15 (2*s-1-b) = min 15 (2*t-1-b) := by
  let bound := fun x => if (x+1)/2 < t then min t ((x+1)/2+8) else 60
  let start := max 60 (max (bound a) (bound b))
  let s := start + (t-start)%4
  have start_le : start ≤ t := by
    unfold start bound
    split <;> split <;> omega
  have start_ge : 60 ≤ start := Nat.le_max_left _ _
  have within : start ≤ s ∧ s ≤ t ∧ s ≤ start+3 := by unfold s; omega
  have lower (x : Nat) (h : bound x ≤ start) (positive : (x+1)/2 < t) : min t ((x+1)/2+8) ≤ s := by
    rw [show bound x = min t ((x+1)/2+8) from if_pos positive] at h
    omega
  refine ⟨s,mem_ages.mpr ⟨by omega,?_⟩,?_,constant_since a t s within.2.1
    (lower a (by unfold start; omega)),constant_since b t s within.2.1 (lower b (by unfold start; omega))⟩
  · have eq : start = 60 ∨ start = bound a ∨ start = bound b := by unfold start; omega
    rcases eq with eq | eq | eq
    · omega
    · unfold bound at eq
      split at eq <;> omega
    · unfold bound at eq
      split at eq <;> omega
  · apply Fin.ext
    change (s-28)%4 = (t-28)%4
    unfold s
    omega

theorem ages_sorted (a b : Nat) : (ages a b).Pairwise (· < ·) := by
  simp only [ages,List.pairwise_append,List.mem_append,List.mem_range'_1]
  refine ⟨⟨List.pairwise_lt_range' 1,List.pairwise_lt_range' 1,?_⟩,List.pairwise_lt_range' 1,?_⟩
  · rintro i hi j hj
    omega
  · rintro i hi j hj
    omega

/-- The schedule contains precisely the first age in each class of the
    joint phase and two offsets. Distinct signatures here might still
    yield the same physical outputs. -/
theorem first_age_iff (a b s : Nat) (late : 60 ≤ s) :
    s ∈ ages a b ↔ ∀ t, 60 ≤ t → phaseOf s = phaseOf t →
      min 15 (2*s-1-a) = min 15 (2*t-1-a) →
      min 15 (2*s-1-b) = min 15 (2*t-1-b) → s ≤ t := by
  constructor
  · intro member t ht phase sa sb
    have same := congrArg Fin.val phase
    change (s-28)%4 = (t-28)%4 at same
    have first := (mem_ages.mp member).2
    omega
  · intro first
    obtain ⟨t,member,phase,sa,sb⟩ := ages_cover a b s late
    have st := first t (ages_late member) phase.symm sa.symm sb.symm
    have same := congrArg Fin.val phase
    change (t-28)%4 = (s-28)%4 at same
    have earlier := (mem_ages.mp member).2
    have ts : t ≤ s := by omega
    rwa [show s = t by omega]

/-- Minimality refers to preserving the three raw parameters, before
    any further identifications by a particular rule's response table. -/
theorem ages_minimal (a b : Nat) (other : List Nat)
    (covers : ∀ t, 60 ≤ t → ∃ s ∈ other, phaseOf s = phaseOf t ∧
      min 15 (2*s-1-a) = min 15 (2*t-1-a) ∧ min 15 (2*s-1-b) = min 15 (2*t-1-b)) :
    (ages a b).length ≤ other.length := by
  let triple (t : Nat) := (phaseOf t,min 15 (2*t-1-a),min 15 (2*t-1-b))
  have unique : ((ages a b).map triple).Nodup := by
    apply List.pairwise_map.mpr
    apply (ages_sorted a b).imp_of_mem
    intro s t hs ht lt eq
    change triple s = triple t at eq
    simp only [triple,Prod.mk.injEq] at eq
    have le := (first_age_iff a b t (ages_late ht)).mp ht s (ages_late hs)
      eq.1.symm eq.2.1.symm eq.2.2.symm
    exact Nat.not_le.mpr lt le
  have sub : ∀ x ∈ (ages a b).map triple, x ∈ other.map triple := by
    intro x hx
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨s,hs,phase,left,right⟩ := covers t (ages_late ht)
    exact List.mem_map.mpr ⟨s,hs,by simp only [triple,phase,left,right]⟩
  simpa only [List.length_map] using nodup_length_of_subset _ _ unique sub

theorem ages_length_sharp : (ages 128 160).length = 26 := by decide +kernel

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges

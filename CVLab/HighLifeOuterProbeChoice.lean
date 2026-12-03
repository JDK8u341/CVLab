import CVLab.HighLifeCertifiedProbeWidth
import CVLab.LeastScore

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

theorem Summary.HasSecondBatchBudget.mono_outer {s : Summary k} {small large : List (Fin k)} {b : Nat}
    (fits : s.HasSecondBatchBudget small b) (subset : ∀ i ∈ small, i ∈ large) :
    s.HasSecondBatchBudget large b := by
  intro v legal
  obtain ⟨key,budget,decodes⟩ := fits v legal
  have agrees {a : Fin k → Bool} (same : large.map a = large.map v) : small.map a = small.map v :=
    List.map_congr_left (fun i listed => List.map_inj_left.mp same i (subset i listed))
  exact ⟨key,budget,fun a c aa ac oa oc equal => decodes a c aa ac (agrees oa) (agrees oc) equal⟩

/-- Remove permanently fixed reads and use the canonical name of each remaining class. -/
def Summary.canonicalOuter (s : Summary k) (outer : List (Fin k)) : List (Fin k) :=
  (outer.filter fun i => !s.positive.get i && !s.negative.get i).map s.representative

theorem Summary.canonicalOuter_length (s : Summary k) (outer : List (Fin k)) :
    (s.canonicalOuter outer).length ≤ outer.length := by
  simpa [canonicalOuter] using List.length_filter_le (l := outer) (p := fun i => !s.positive.get i && !s.negative.get i)

theorem Summary.canonicalOuter_inside (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) :
    ∀ i ∈ s.canonicalOuter outer, i ∈ s.freeRepresentatives := by
  intro i appears
  obtain ⟨port,listed,rfl⟩ := List.mem_map.mp appears
  have free : s.Free port := by
    simpa [Free,Bool.and_eq_true_iff] using (List.mem_filter.mp listed).2
  exact (s.mem_freeRepresentatives _).mpr
    ⟨((s.representative_twin closed port).free_iff closed).mp free,s.representative_fixed closed port⟩

theorem Summary.canonicalOuter_exact (s : Summary k) (closed : s.Closed) (outer : List (Fin k))
    {a b : Fin k → Bool} (goodA : s.Accepts a) (goodB : s.Accepts b) :
    (s.canonicalOuter outer).map a = (s.canonicalOuter outer).map b ↔ outer.map a = outer.map b := by
  simp only [List.map_inj_left]
  constructor
  · intro agrees i listed
    cases positive : s.positive.get i with
    | true => exact (goodA.2.1 i positive).trans (goodB.2.1 i positive).symm
    | false =>
      cases negative : s.negative.get i with
      | true => exact (goodA.2.2.1 i negative).trans (goodB.2.2.1 i negative).symm
      | false =>
        have part : s.representative i ∈ s.canonicalOuter outer :=
          List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨listed,by simp [positive,negative]⟩,rfl⟩
        have same := s.representative_twin closed i
        exact (same.agrees goodA).trans ((agrees _ part).trans (same.agrees goodB).symm)
  · intro agrees i listed
    obtain ⟨original,part,rfl⟩ := List.mem_map.mp listed
    have current := agrees original (List.mem_filter.mp part).1
    have same := s.representative_twin closed original
    exact (same.agrees goodA).symm.trans (current.trans (same.agrees goodB))

theorem Summary.canonicalOuter_budget (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) (budget : Nat) :
    s.HasSecondBatchBudget (s.canonicalOuter outer) budget ↔ s.HasSecondBatchBudget outer budget := by
  constructor
  · intro enough v fits
    obtain ⟨key,limit,use⟩ := enough v fits
    exact ⟨key,limit,fun a b aa bb fa fb same =>
      use a b aa bb ((s.canonicalOuter_exact closed outer aa fits).mpr fa) ((s.canonicalOuter_exact closed outer bb fits).mpr fb) same⟩
  · intro enough v fits
    obtain ⟨key,limit,use⟩ := enough v fits
    exact ⟨key,limit,fun a b aa bb fa fb same =>
      use a b aa bb ((s.canonicalOuter_exact closed outer aa fits).mp fa) ((s.canonicalOuter_exact closed outer bb fits).mp fb) same⟩

/-- Select from a supplied finite family of first-batch plans. -/
def Summary.bestOuterAmong (s : Summary k) (closed : s.Closed) (family : List (List (Fin k))) :
    Option (List (Fin k) × Nat) :=
  LeastScore.select (family.map fun first => (first,(s.widthCertificate closed first).val.chains.length))

theorem Summary.bestOuterAmong_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (family : List (List (Fin k))) :
    match s.bestOuterAmong closed family with
    | none => family = []
    | some chosen => chosen.1 ∈ family ∧ s.HasSecondBatchBudget chosen.1 chosen.2 ∧
      ∀ first ∈ family, ∀ budget, s.HasSecondBatchBudget first budget → chosen.2 ≤ budget := by
  let entries := family.map fun first => (first,(s.widthCertificate closed first).val.chains.length)
  have optimal := LeastScore.select_exact entries
  change match LeastScore.select entries with
    | none => family = []
    | some chosen => chosen.1 ∈ family ∧ s.HasSecondBatchBudget chosen.1 chosen.2 ∧
      ∀ first ∈ family, ∀ budget, s.HasSecondBatchBudget first budget → chosen.2 ≤ budget
  cases result : LeastScore.select entries with
  | none =>
    rw [result] at optimal
    exact List.length_eq_zero_iff.mp (by simpa [entries] using congrArg List.length optimal)
  | some chosen =>
    rw [result] at optimal
    obtain ⟨first,part,rfl⟩ := List.mem_map.mp optimal.1
    refine ⟨part, (s.widthCertificate_budget closed legal _ _).mpr (Nat.le_refl _), ?_⟩
    intro alternative listed budget fits
    exact Nat.le_trans (optimal.2 _ (List.mem_map_of_mem listed))
      ((s.widthCertificate_budget closed legal alternative budget).mp fits)

theorem Summary.bestOuterAmong_present (s : Summary k) (closed : s.Closed) (family : List (List (Fin k)))
    (nonempty : family ≠ []) : (s.bestOuterAmong closed family).isSome := by
  unfold bestOuterAmong
  let entries := family.map fun first => (first,(s.widthCertificate closed first).val.chains.length)
  have spec := LeastScore.select_exact entries
  change (LeastScore.select entries).isSome
  cases result : LeastScore.select entries with
  | some chosen => rfl
  | none =>
    rw [result] at spec
    exact (nonempty (List.length_eq_zero_iff.mp (by simpa [entries] using congrArg List.length spec))).elim

def Summary.outerPairs (s : Summary k) : List (List (Fin k)) :=
  let reps := s.freeRepresentatives
  [] :: (reps.map (fun a => [a])) ++
    (reps.flatMap fun a => ((reps.filter fun b => a.val < b.val).map fun b => [a,b]))

private theorem Summary.outerPairs_size (s : Summary k) {key : List (Fin k)} (member : key ∈ s.outerPairs) :
    key.length ≤ 2 := by
  unfold outerPairs at member
  rcases List.mem_cons.mp member with rfl | listed
  · simp
  · rcases List.mem_append.mp listed with one | pair
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp one
      simp
    · obtain ⟨_,_,where_⟩ := List.mem_flatMap.mp pair
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp where_
      simp

private theorem Summary.outerPairs_covers (s : Summary k) (key : List (Fin k)) (short : key.length ≤ 2)
    (canonical : ∀ i ∈ key, i ∈ s.freeRepresentatives) :
    ∃ choice ∈ s.outerPairs, ∀ i ∈ key, i ∈ choice := by
  have singleton (i : Fin k) (member : i ∈ s.freeRepresentatives) : [i] ∈ s.outerPairs :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem member))
  have pairs (a b : Fin k) (first : a ∈ s.freeRepresentatives) (second : b ∈ s.freeRepresentatives) (asc : a.val < b.val) :
      [a,b] ∈ s.outerPairs :=
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨a,first,List.mem_map.mpr ⟨b,List.mem_filter.mpr ⟨second,decide_eq_true asc⟩,rfl⟩⟩))
  cases key with
  | nil => exact ⟨[],by simp [outerPairs],by simp⟩
  | cons a rest =>
    cases rest with
    | nil => exact ⟨[a],singleton a (canonical a (by simp)),fun _ h => h⟩
    | cons b tail =>
      have empty : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at short; omega)
      subst tail
      have aIn := canonical a (by simp)
      have bIn := canonical b (by simp)
      rcases Nat.lt_trichotomy a.val b.val with lt | eq | gt
      · exact ⟨[a,b],pairs a b aIn bIn lt,fun _ h => h⟩
      · have same := Fin.ext eq
        subst b
        exact ⟨[a],singleton a aIn,by simp⟩
      · exact ⟨[b,a],pairs b a bIn aIn gt,by simp [or_comm]⟩

/-- Best nonadaptive first batch of at most two reads. The family always includes the empty batch. -/
def Summary.bestTwoProbes (s : Summary k) (closed : s.Closed) : List (Fin k) × Nat :=
  (s.bestOuterAmong closed s.outerPairs).get (s.bestOuterAmong_present closed _ (by simp [outerPairs]))

theorem Summary.bestTwoProbes_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) :
    let chosen := s.bestTwoProbes closed
    chosen.1.length ≤ 2 ∧ s.HasSecondBatchBudget chosen.1 chosen.2 ∧
      ∀ first, first.length ≤ 2 → ∀ budget, s.HasSecondBatchBudget first budget → chosen.2 ≤ budget := by
  let chosen := s.bestTwoProbes closed
  have somePlan : s.bestOuterAmong closed s.outerPairs = some chosen := by
    unfold chosen bestTwoProbes
    exact (Option.some_get _).symm
  have exactness := s.bestOuterAmong_exact closed legal s.outerPairs
  rw [somePlan] at exactness
  obtain ⟨member,works,best⟩ := exactness
  refine ⟨s.outerPairs_size member,works, ?_⟩
  intro first cap budget fits
  obtain ⟨choice,listed,includes⟩ := s.outerPairs_covers (s.canonicalOuter first)
    (Nat.le_trans (s.canonicalOuter_length first) cap) (s.canonicalOuter_inside closed first)
  exact best choice listed budget (((s.canonicalOuter_budget closed first budget).mpr fits).mono_outer includes)

end CVLab.HighLifeRowBlocks.Clause

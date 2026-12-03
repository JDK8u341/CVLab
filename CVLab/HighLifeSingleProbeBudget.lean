import CVLab.HighLifeOuterProbeWidth

namespace CVLab.HighLifeRowBlocks.Clause
variable {k : Nat}

private theorem singleton_low (s : Summary k) (o i : Fin k) (v : Fin k → Bool) :
  (s.keyBounds [o] v).1 i = (s.positive.get i || (v o && s.reaches o i)) := by
  simp [Summary.keyBounds,Summary.choose,Summary.reaches,List.finRange_succ,Vector.get]

private theorem singleton_high (s : Summary k) (o i : Fin k) (v : Fin k → Bool) :
  (s.keyBounds [o] v).2 i = (!s.negative.get i && !( !v o && s.reaches i o)) := by
  cases bit : v o <;> simp [Summary.keyBounds,Summary.available,bit]


def Summary.keptAfterProbe (s : Summary k) (o : Fin k) (bit : Bool) (i : Fin k) : Bool :=
  !(if bit then s.reaches o i else s.reaches i o)

theorem Summary.fiber_single_representatives (s : Summary k) (o : Fin k) (v : Fin k → Bool) :
    (s.fiberSummary [o] v).freeRepresentatives = s.freeRepresentatives.filter (s.keptAfterProbe o (v o)) := by
  unfold Summary.freeRepresentatives
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true_iff,Bool.not_eq_true',beq_iff_eq]
  have pins := s.fiber_pins [o] v i
  have representative : (s.fiberSummary [o] v).representative i = s.representative i := rfl
  rw [representative]
  rw [pins.1,pins.2,singleton_low,singleton_high]
  cases bit : v o <;> simp [Summary.keptAfterProbe,bit,Bool.or_eq_false_iff,and_assoc,and_left_comm]

private def singleScore (s : Summary k) (reps : List (Fin k)) (o : Fin k) : Nat :=
  if s.positive.get o || s.negative.get o then reps.length else
    max (reps.filter (s.keptAfterProbe o false)).length (reps.filter (s.keptAfterProbe o true)).length

def Summary.worstSingleProbe (s : Summary k) (o : Fin k) : Nat := singleScore s s.freeRepresentatives o

theorem Summary.singleProbeBudget_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (o : Fin k) (budget : Nat) :
    s.HasSecondBatchBudget [o] budget ↔ s.worstSingleProbe o ≤ budget := by
  have rewriteBudget : s.HasSecondBatchBudget [o] budget ↔
      ∀ v, s.Accepts v → (s.freeRepresentatives.filter (s.keptAfterProbe o (v o))).length ≤ budget := by
    constructor
    · intro enough v fits
      obtain ⟨key,small,works⟩ := enough v fits
      rw [← s.fiber_single_representatives]
      exact Nat.le_trans ((s.fiberPortKey_minimal closed fits [o]).2 key works) small
    · intro enough v fits
      exact ⟨(s.fiberSummary [o] v).freeRepresentatives, by rw [s.fiber_single_representatives]; exact enough v fits,
        (s.fiberPortKey_minimal closed fits [o]).1⟩
  rw [rewriteBudget]
  unfold worstSingleProbe singleScore
  split
  · rename_i forced
    have all (v : Fin k → Bool) (fits : s.Accepts v) :
        s.freeRepresentatives.filter (s.keptAfterProbe o (v o)) = s.freeRepresentatives := by
      apply List.filter_eq_self.mpr
      intro i part
      have free := ((s.mem_freeRepresentatives i).mp part).1
      rcases Bool.or_eq_true_iff.mp forced with yes | no
      · have away : s.reaches o i = false := Bool.eq_false_iff.mpr fun reaches =>
          Bool.noConfusion (free.1.symm.trans (closed.propagateOn yes reaches))
        simp [Summary.keptAfterProbe,fits.2.1 o yes,away]
      · have away : s.reaches i o = false := Bool.eq_false_iff.mpr fun reaches =>
          Bool.noConfusion (free.2.symm.trans (closed.propagateOff no reaches))
        simp [Summary.keptAfterProbe,fits.2.2.1 o no,away]
    exact ⟨fun enough => by simpa only [all seed legal] using enough seed legal,
      fun enough v fits => by simpa only [all v fits] using enough⟩
  · rename_i unfixed
    have free := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr unfixed)
    constructor
    · intro enough
      have low := enough (s.lowerClass o) (closed.lower_accepts legal o free)
      have high := enough (s.raiseClass o) (closed.raise_accepts legal o free)
      exact Nat.max_le.mpr ⟨by simpa only [(closed.class_bits o).1] using low,
        by simpa only [(closed.class_bits o).2] using high⟩
    · intro enough v _
      cases v o
      · exact (Nat.max_le.mp enough).1
      · exact (Nat.max_le.mp enough).2

private def byLeastScore (prev : Option (Fin k × Nat)) (next : Fin k × Nat) : Option (Fin k × Nat) :=
  match prev with
  | none => some next
  | some prior => if prior.2 ≤ next.2 then some prior else some next

private theorem byLeastScore_exact (items : List (Fin k × Nat)) (initial : Option (Fin k × Nat)) :
    match items.foldl byLeastScore initial with
    | none => initial = none ∧ items = []
    | some chosen => (initial = some chosen ∨ chosen ∈ items) ∧
        (∀ i, initial = some i → chosen.2 ≤ i.2) ∧ ∀ i ∈ items, chosen.2 ≤ i.2 := by
  induction items generalizing initial with
  | nil => cases initial <;> simp
  | cons head tail ih =>
    cases initial with
    | none =>
      simp only [List.foldl_cons, byLeastScore]
      have h := ih (some head)
      cases result : tail.foldl byLeastScore (some head) with
      | none => simp [result] at h
      | some chosen =>
        rw [result] at h
        obtain ⟨kept,small,rest⟩ := h
        refine ⟨?_,by simp,?_⟩
        · rcases kept with eq | listed
          · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj eq).symm))
          · exact .inr (List.mem_cons_of_mem _ listed)
        · intro i listed
          rcases List.mem_cons.mp listed with rfl | list
          · exact small _ rfl
          · exact rest _ list
    | some prior =>
      let next := if prior.2 ≤ head.2 then prior else head
      have procedure : byLeastScore (some prior) head = some next := by
        change (if prior.2 ≤ head.2 then some prior else some head) = some next
        by_cases bound : prior.2 ≤ head.2 <;> simp [next,bound]
      have low : next.2 ≤ prior.2 ∧ next.2 ≤ head.2 := by
        unfold next
        split <;> rename_i pick
        · exact ⟨Nat.le_refl _,pick⟩
        · exact ⟨Nat.le_of_lt (Nat.lt_of_not_ge pick),Nat.le_refl _⟩
      rw [List.foldl_cons,procedure]
      have h := ih (some next)
      cases result : tail.foldl byLeastScore (some next) with
      | none => simp [result] at h
      | some chosen =>
        rw [result] at h
        obtain ⟨picked,small,rest⟩ := h
        refine ⟨?_,fun i eq => (Option.some.inj eq) ▸ Nat.le_trans (small _ rfl) low.1,?_⟩
        · rcases picked with eq | listed
          · have same := Option.some.inj eq
            by_cases bound : prior.2 ≤ head.2
            · exact .inl (congrArg some ((if_pos bound).symm.trans same))
            · exact .inr (List.mem_cons.mpr (.inl ((if_neg bound).symm.trans same).symm))
          · exact .inr (List.mem_cons_of_mem _ listed)
        · intro i listed
          rcases List.mem_cons.mp listed with rfl | list
          · exact Nat.le_trans (small _ rfl) low.2
          · exact rest _ list

def Summary.bestSingleProbe (s : Summary k) : Option (Fin k × Nat) :=
  let reps := s.freeRepresentatives
  ((List.finRange k).map fun o => (o,singleScore s reps o)).foldl byLeastScore none

theorem Summary.bestSingleProbe_exact (s : Summary k) :
    match s.bestSingleProbe with
    | none => k = 0
    | some (o,score) => score = s.worstSingleProbe o ∧ ∀ i, score ≤ s.worstSingleProbe i := by
  let items := (List.finRange k).map fun o => (o,singleScore s s.freeRepresentatives o)
  have selection := byLeastScore_exact items none
  change match items.foldl byLeastScore none with
    | none => k = 0
    | some (o,score) => score = s.worstSingleProbe o ∧ ∀ i, score ≤ s.worstSingleProbe i
  cases found : items.foldl byLeastScore none with
  | none =>
    rw [found] at selection
    have length := congrArg List.length selection.2
    simpa [items] using length
  | some result =>
    obtain ⟨o,score⟩ := result
    rw [found] at selection
    obtain ⟨listed,_,minimize⟩ := selection
    have inItems := listed.resolve_left (by simp)
    obtain ⟨p,_,same⟩ := List.mem_map.mp inItems
    have optimalAt : (p,s.worstSingleProbe p) = (o,score) := same
    exact ⟨by cases optimalAt; rfl, fun q => minimize _ (List.mem_map_of_mem (mem_finRange q))⟩

end CVLab.HighLifeRowBlocks.Clause

import CVLab.PeriodicSeamCounts
import CVLab.SeamCountWitness

namespace CVLab.ContiguousSeam.CountTransfer

structure RepeatingColumn where
  copies : Nat
  initial : Pair
  suffix : List Bool

def RepeatingColumn.line (witness : RepeatingColumn) : Int → Bool :=
  wrap witness.suffix.length (asColumn witness.initial witness.suffix)

private def cycleCandidates : List (Nat × Pair) :=
  [1,2,3].flatMap fun k => seedOptions.map (k, ·)

private def findCycle (table : Transfer) : Option (Nat × Pair) :=
  cycleCandidates.find? fun (n,p) => read (power table n) p p

private theorem pair_listed (p : Pair) : p ∈ seedOptions := by
  rcases p with ⟨a,b⟩
  cases a <;> cases b <;> decide

private theorem cycle_listed (n : Nat) (p : Pair) :
    (n,p) ∈ cycleCandidates ↔ 1 ≤ n ∧ n ≤ 3 := by
  constructor
  · intro listed
    obtain ⟨j,small,visit⟩ := List.mem_flatMap.mp listed
    obtain ⟨q,_,eq⟩ := List.mem_map.mp visit
    have same : j = n := congrArg Prod.fst eq
    subst j
    simp only [List.mem_cons,List.not_mem_nil,or_false] at small
    omega
  · rintro ⟨lo,hi⟩
    apply List.mem_flatMap.mpr
    refine ⟨n,?_,List.mem_map.mpr ⟨p,pair_listed p,rfl⟩⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega

private theorem found_cycle {t : Transfer} {n : Nat} {p : Pair} (found : findCycle t = some (n,p)) :
    1 ≤ n ∧ n ≤ 3 ∧ read (power t n) p p = true := by
  have bounds := (cycle_listed n p).mp (List.mem_of_find?_eq_some found)
  let check (choice : Nat × Pair) := read (power t choice.1) choice.2 choice.2
  have passed : check (n,p) = true := List.find?_some found
  exact ⟨bounds.1,bounds.2,passed⟩

/-- Produce a repeatable physical column. Only the small relation is
    used to choose a repetition count and a starting two-bit state. -/
def synthesizePeriod (checks : List CountSpec) : Option RepeatingColumn :=
  (findCycle (scan checks)).bind fun (copies,initial) =>
    (restore (repeatRows checks copies) initial initial).map (RepeatingColumn.mk copies initial)

theorem synthesis_sound (checks : List CountSpec) (positive : 0 < checks.length) (witness : RepeatingColumn)
    (built : synthesizePeriod checks = some witness) :
    1 ≤ witness.copies ∧ witness.copies ≤ 3 ∧ witness.suffix.length = witness.copies*checks.length ∧
      PeriodicLine witness.suffix.length witness.line ∧ FitsPeriod checks positive witness.line := by
  unfold synthesizePeriod at built
  cases selected : findCycle (scan checks) with
  | none => simp [selected] at built
  | some pick =>
    rcases pick with ⟨n,p⟩
    obtain ⟨lo,hi,_⟩ := found_cycle selected
    let block := repeatRows checks n
    cases made : restore block p p with
    | none =>
      change restore (repeatRows checks n) p p = none at made
      simp [selected,made] at built
    | some suffix =>
      have good := restore_sound block p p suffix made
      obtain ⟨size,start,finish,allowed⟩ := valid_suffix_reads block p p suffix good
      have same : RepeatingColumn.mk n p suffix = witness := by
        change restore (repeatRows checks n) p p = some suffix at made
        simpa [selected,made] using built
      subst witness
      have nPos : 0 < n := by omega
      have blockPos : 0 < block.length := by simp [block]; exact Nat.mul_pos nPos positive
      have literal := wrap_block block blockPos (asColumn p suffix) (finish.trans start.symm) allowed
      refine ⟨lo,hi,by simpa [block] using size,?_,?_⟩
      · simpa only [RepeatingColumn.line,size] using literal.1
      · simpa only [RepeatingColumn.line,size] using (repeated_period_agrees checks positive n nPos _).mp literal.2

theorem synthesis_complete (checks : List CountSpec) (possible : periodFeasible checks = true) :
    ∃ witness, synthesizePeriod checks = some witness := by
  have existsLoop : ∃ n p, 1 ≤ n ∧ n ≤ 3 ∧ read (power (scan checks) n) p p = true := by
    rcases (periodFeasible_cycles checks).mp possible with h | h | h
    · obtain ⟨p,h⟩ := h
      exact ⟨1,p,by decide,by decide,h⟩
    · obtain ⟨p,h⟩ := h
      exact ⟨2,p,by decide,by decide,h⟩
    · obtain ⟨p,h⟩ := h
      exact ⟨3,p,by decide,by decide,h⟩
  obtain ⟨n,p,nLo,nHi,edge⟩ := existsLoop
  unfold synthesizePeriod
  cases chosen : findCycle (scan checks) with
  | none =>
    have no := List.find?_eq_none.mp chosen (n,p) ((cycle_listed n p).mpr ⟨nLo,nHi⟩)
    exact (no edge).elim
  | some opts =>
    rcases opts with ⟨copyCount,initial⟩
    have ok := (found_cycle chosen).2.2
    have readBlock : read (scan (repeatRows checks copyCount)) initial initial = true := by
      rwa [scan_repeatRows]
    obtain ⟨suffix,assembled⟩ := restore_complete _ _ _ readBlock
    exact ⟨⟨copyCount,initial,suffix⟩,by simp [chosen,assembled]⟩

/-- A finite certificate with at most three copies exists exactly when
    the periodic constraints have any doubly infinite realization. -/
theorem synthesis_iff (checks : List CountSpec) (positive : 0 < checks.length) :
    (synthesizePeriod checks).isSome = true ↔ ∃ line, FitsPeriod checks positive line := by
  constructor
  · intro has
    cases built : synthesizePeriod checks with
    | none => simp [built] at has
    | some witness =>
      exact ⟨witness.line,(synthesis_sound checks positive witness built).2.2.2.2⟩
  · intro witness
    obtain ⟨_,built⟩ := synthesis_complete checks ((periodFeasible_exact checks positive).mpr witness)
    simp [built]

end CVLab.ContiguousSeam.CountTransfer

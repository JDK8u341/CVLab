import CVLab.HighLifeSparseWitnessSpecialize

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

theorem Summary.Twin.free_iff {s : Summary k} {a b : Fin k} (twins : s.Twin a b) (closed : s.Closed) :
    s.Free a ↔ s.Free b := by
  constructor
  · intro free
    exact ⟨Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (free.1.symm.trans (closed.propagateOn yes twins.2))),
      Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (free.2.symm.trans (closed.propagateOff yes twins.1)))⟩
  · intro free
    exact ⟨Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (free.1.symm.trans (closed.propagateOn yes twins.1))),
      Bool.eq_false_iff.mpr (fun yes => Bool.noConfusion (free.2.symm.trans (closed.propagateOff yes twins.2)))⟩

theorem Summary.representative_fixed (s : Summary k) (closed : s.Closed) (i : Fin k) :
    s.representative (s.representative i) = s.representative i :=
  (s.representative_eq closed _ _).mpr (s.representative_twin closed i).symm

def Summary.freeRepresentatives (s : Summary k) : List (Fin k) :=
  (List.finRange k).filter fun i => (!s.positive.get i && !s.negative.get i) && (s.representative i == i)

theorem Summary.mem_freeRepresentatives (s : Summary k) (i : Fin k) :
    i ∈ s.freeRepresentatives ↔ s.Free i ∧ s.representative i = i := by
  simp [freeRepresentatives, mem_finRange, Free, Bool.and_eq_true_iff, beq_iff_eq]

def Summary.DeterminesPorts (s : Summary k) (key : List (Fin k)) : Prop :=
  ∀ a b, s.Accepts a → s.Accepts b → key.map a = key.map b → a = b

/-- A fixed key determines every port exactly when it meets each unforced mutual-reachability class. -/
theorem Summary.determinesPorts_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (key : List (Fin k)) :
    s.DeterminesPorts key ↔ ∀ i, s.Free i → ∃ j ∈ key, s.Twin i j := by
  constructor
  · intro determines i free
    apply Classical.byContradiction
    intro absent
    have equal := determines (s.lowerClass i) (s.raiseClass i)
      (closed.lower_accepts legal i free) (closed.raise_accepts legal i free)
      (List.map_congr_left fun j listed => closed.class_agrees i free j (fun twins => absent ⟨j,listed,twins⟩))
    have different := closed.class_bits i
    exact Bool.noConfusion (different.1.symm.trans ((congrFun equal i).trans different.2))
  · intro covers a b goodA goodB same
    funext i
    cases on : s.positive.get i with
    | true => exact (goodA.2.1 i on).trans (goodB.2.1 i on).symm
    | false =>
      cases off : s.negative.get i with
      | true => exact (goodA.2.2.1 i off).trans (goodB.2.2.1 i off).symm
      | false =>
        obtain ⟨j,listed,twins⟩ := covers i ⟨on,off⟩
        exact (twins.agrees goodA).trans ((List.map_inj_left.mp same j listed).trans (twins.agrees goodB).symm)

theorem Summary.freeRepresentatives_minimal (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) :
    s.DeterminesPorts s.freeRepresentatives ∧
      ∀ other, s.DeterminesPorts other → s.freeRepresentatives.length ≤ other.length := by
  refine ⟨(s.determinesPorts_exact closed legal _).mpr ?_, ?_⟩
  · intro i free
    have twin := s.representative_twin closed i
    exact ⟨s.representative i,(s.mem_freeRepresentatives _).mpr
      ⟨(twin.free_iff closed).mp free,s.representative_fixed closed i⟩,twin⟩
  · intro other works
    have cover := (s.determinesPorts_exact closed legal other).mp works
    have subset : ∀ i ∈ s.freeRepresentatives, i ∈ other.map s.representative := by
      intro i listed
      obtain ⟨free,canonical⟩ := (s.mem_freeRepresentatives i).mp listed
      obtain ⟨j,part,twin⟩ := cover i free
      exact List.mem_map.mpr ⟨j,part,((s.representative_eq closed i j).mpr twin).symm.trans canonical⟩
    simpa only [List.length_map] using nodup_length_of_subset _ _ ((finRange_distinct k).filter _) subset

def Summary.FiberDeterminesPorts (s : Summary k) (outer : List (Fin k)) (v : Fin k → Bool)
    (key : List (Fin k)) : Prop :=
  ∀ a b, s.Accepts a → s.Accepts b → outer.map a = outer.map v → outer.map b = outer.map v →
    key.map a = key.map b → a = b

theorem Summary.fiberDeterminesPorts_exact (s : Summary k) (closed : s.Closed) {v : Fin k → Bool}
    (legal : s.Accepts v) (outer key : List (Fin k)) :
    s.FiberDeterminesPorts outer v key ↔ (s.fiberSummary outer v).DeterminesPorts key := by
  constructor
  · intro determines a b aFits bFits same
    obtain ⟨aLegal,aOuter⟩ := (s.fiberSummary_exact closed outer v legal a).mp aFits
    obtain ⟨bLegal,bOuter⟩ := (s.fiberSummary_exact closed outer v legal b).mp bFits
    exact determines a b aLegal bLegal aOuter bOuter same
  · intro determines a b aLegal bLegal aOuter bOuter same
    exact determines a b ((s.fiberSummary_exact closed outer v legal a).mpr ⟨aLegal,aOuter⟩)
      ((s.fiberSummary_exact closed outer v legal b).mpr ⟨bLegal,bOuter⟩) same

theorem Summary.fiberPortKey_minimal (s : Summary k) (closed : s.Closed) {v : Fin k → Bool}
    (legal : s.Accepts v) (outer : List (Fin k)) :
    let key := (s.fiberSummary outer v).freeRepresentatives
    s.FiberDeterminesPorts outer v key ∧ ∀ other, s.FiberDeterminesPorts outer v other → key.length ≤ other.length := by
  have inFiber := (s.fiberSummary_exact closed outer v legal v).mpr ⟨legal,rfl⟩
  have best := (s.fiberSummary outer v).freeRepresentatives_minimal (s.fiberSummary_closed closed outer v legal) inFiber
  exact ⟨(s.fiberDeterminesPorts_exact closed legal outer _).mpr best.1,
    fun other works => best.2 other ((s.fiberDeterminesPorts_exact closed legal outer other).mp works)⟩

/-- The quotient count gives the key length for any exact all-ports sparse readout, then specialized. -/
theorem ProjectedWitness.specialize_allPorts_length (plan : ProjectedWitness k) (s : Summary k) (closed : s.Closed)
    (reads : ∀ a, s.Accepts a → plan.read (plan.input a) = (List.finRange k).map a)
    (outer : List (Fin k)) {v : Fin k → Bool} (legal : s.Accepts v) :
    (plan.specialize s outer v).key.length = (s.fiberSummary outer v).freeRepresentatives.length := by
  have agrees (key : List (Fin k)) : plan.DeterminesFiber s outer v key ↔ s.FiberDeterminesPorts outer v key := by
    constructor
    · intro determines a b aLegal bLegal aOuter bOuter same
      have equal := determines a b aLegal bLegal aOuter bOuter (List.map_inj_left.mp same)
      rw [reads a aLegal,reads b bLegal] at equal
      exact funext fun i => List.map_inj_left.mp equal i (mem_finRange i)
    · intro determines a b aLegal bLegal aOuter bOuter same
      rw [determines a b aLegal bLegal aOuter bOuter (List.map_congr_left same)]
  have specialized := plan.specialize_minimal s closed outer v legal
  have quotient := s.fiberPortKey_minimal closed legal outer
  exact Nat.le_antisymm (specialized.2 _ ((agrees _).mpr quotient.1)) (quotient.2 _ ((agrees _).mp specialized.1))

end CVLab.HighLifeRowBlocks.Clause

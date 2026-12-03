import CVLab.HighLifeConditionalPortClasses

namespace CVLab.HighLifeRowBlocks.Clause

variable {k : Nat}

def Summary.viaOuter (s : Summary k) (outer : List (Fin k)) (a b : Fin k) : Bool :=
  outer.any fun o => s.reaches a o && s.reaches o b

theorem Summary.viaOuter_exact (s : Summary k) (outer : List (Fin k)) (a b : Fin k) :
    s.viaOuter outer a b = true ↔ ∃ o ∈ outer, s.reaches a o = true ∧ s.reaches o b = true := by
  simp [viaOuter,List.any_eq_true,Bool.and_eq_true]

theorem Summary.viaOuter_trans {s : Summary k} (closed : s.Closed) {outer : List (Fin k)} {a b c : Fin k}
    (ab : s.viaOuter outer a b = true) (bc : s.viaOuter outer b c = true) :
    s.viaOuter outer a c = true := by
  obtain ⟨o,listed,fromA,toB⟩ := (s.viaOuter_exact ..).mp ab
  obtain ⟨p,_,fromB,toC⟩ := (s.viaOuter_exact ..).mp bc
  exact (s.viaOuter_exact ..).mpr ⟨o,listed,fromA,closed.trans toB (closed.trans fromB toC)⟩

def Summary.residualCandidates (s : Summary k) (outer : List (Fin k)) : List (Fin k) :=
  s.freeRepresentatives.filter fun i => !s.viaOuter outer i i

theorem Summary.mem_residualCandidates (s : Summary k) (outer : List (Fin k)) (i : Fin k) :
    i ∈ s.residualCandidates outer ↔ i ∈ s.freeRepresentatives ∧ s.viaOuter outer i i = false := by
  simp [residualCandidates]

theorem Summary.viaOuter_irrefl (s : Summary k) {outer : List (Fin k)} {i : Fin k}
    (member : i ∈ s.residualCandidates outer) : s.viaOuter outer i i = false :=
  ((s.mem_residualCandidates ..).mp member).2

/-- An antichain in the strict order obtained by requiring a path through the first-batch key. -/
def Summary.ResidualAntichain (s : Summary k) (outer representatives : List (Fin k)) : Prop :=
  representatives.Nodup ∧ (∀ i ∈ representatives, i ∈ s.residualCandidates outer) ∧
    ∀ a ∈ representatives, ∀ b ∈ representatives, s.viaOuter outer a b = false

private theorem Summary.fiber_rep (s : Summary k) (outer : List (Fin k)) (v : Fin k → Bool) (i : Fin k) :
    (s.fiberSummary outer v).representative i = s.representative i := by
  unfold fiberSummary
  rfl

private theorem Summary.fiber_not_separated (s : Summary k) (closed : s.Closed) (outer : List (Fin k))
    {v : Fin k → Bool} (legal : s.Accepts v) {a b : Fin k}
    (freeA : (s.fiberSummary outer v).Free a) (freeB : (s.fiberSummary outer v).Free b) :
    s.viaOuter outer a b = false := by
  obtain ⟨low, high, _⟩ := s.keyBounds_exact closed outer v legal
  have pinsA := s.fiber_pins outer v a
  have pinsB := s.fiber_pins outer v b
  have on : (s.keyBounds outer v).2 a = true := by simpa using pinsA.2.symm.trans freeA.2
  have off := pinsB.1.symm.trans freeB.1
  apply Bool.eq_false_iff.mpr
  intro between
  obtain ⟨o,listed,fromA,toB⟩ := (s.viaOuter_exact ..).mp between
  have highAt := high.1.follow fromA on
  have vAt := (List.map_inj_left.mp high.2 o listed).symm ▸ highAt
  have lowAt := (List.map_inj_left.mp low.2 o listed).trans vAt
  exact Bool.noConfusion (off.symm.trans (low.1.follow toB lowAt))

theorem Summary.fiber_free_subset (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) {v : Fin k → Bool}
    (legal : s.Accepts v) {i : Fin k} (known : (s.fiberSummary outer v).Free i) :
    s.Free i := by
  obtain ⟨lo, hi, _⟩ := s.keyBounds_exact closed outer v legal
  have pins := s.fiber_pins outer v i
  have small := pins.1.symm.trans known.1
  have large : (s.keyBounds outer v).2 i = true := by simpa using pins.2.symm.trans known.2
  exact ⟨Bool.eq_false_iff.mpr (fun on => Bool.noConfusion (small.symm.trans (lo.1.2.1 i on))),
    Bool.eq_false_iff.mpr (fun off => Bool.noConfusion (large.symm.trans (hi.1.2.2.1 i off)))⟩

theorem Summary.fiber_is_antichain (s : Summary k) (closed : s.Closed) (outer : List (Fin k)) {v : Fin k → Bool}
    (legal : s.Accepts v) : s.ResidualAntichain outer (s.fiberSummary outer v).freeRepresentatives := by
  have free (i : Fin k) (mem : i ∈ (s.fiberSummary outer v).freeRepresentatives) :
      (s.fiberSummary outer v).Free i := ((Summary.mem_freeRepresentatives ..).mp mem).1
  refine ⟨(finRange_distinct k).filter _, ?_, fun a partA b partB => s.fiber_not_separated closed outer legal (free a partA) (free b partB)⟩
  intro i mem
  have canonical := ((Summary.mem_freeRepresentatives ..).mp mem).2
  rw [s.fiber_rep] at canonical
  exact (s.mem_residualCandidates ..).mpr ⟨(s.mem_freeRepresentatives ..).mpr
    ⟨s.fiber_free_subset closed outer legal (free i mem),canonical⟩,
    s.fiber_not_separated closed outer legal (free i mem) (free i mem)⟩

/-- The upward closure of the requested classes gives one first-batch answer. -/
def Summary.residualWitness (s : Summary k) (classes : List (Fin k)) (i : Fin k) : Bool :=
  s.positive.get i || classes.any fun a => s.reaches a i

theorem Summary.residualWitness_accepts (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (classes : List (Fin k)) (free : ∀ i ∈ classes, s.Free i) :
    s.Accepts (s.residualWitness classes) := by
  refine ⟨legal.1, fun i on => by simp [residualWitness,on], ?_, ?_⟩
  · intro i neg
    apply Bool.eq_false_iff.mpr
    intro fired
    simp only [residualWitness,Bool.or_eq_true_iff,List.any_eq_true] at fired
    rcases fired with pos | ⟨j,used,reaches⟩
    · exact Bool.noConfusion ((legal.2.2.1 _ neg).symm.trans (legal.2.1 _ pos))
    · exact Bool.noConfusion ((free j used).2.symm.trans (closed.propagateOff neg reaches))
  · intro i j reaches fired
    simp only [residualWitness,Bool.or_eq_true_iff,List.any_eq_true] at fired ⊢
    rcases fired with pos | ⟨a,used,along⟩
    · exact .inl (closed.propagateOn pos reaches)
    · exact .inr ⟨a,used,closed.trans along reaches⟩

private def dropPredecessors (s : Summary k) (v : Fin k → Bool) (q i : Fin k) : Bool :=
  v i && !s.reaches i q

private theorem dropPredecessors_accepts (s : Summary k) (closed : s.Closed)
    {v : Fin k → Bool} (legal : s.Accepts v) (q : Fin k) (unforced : s.positive.get q = false) :
    s.Accepts (dropPredecessors s v q) := by
  refine ⟨legal.1, ?_, fun i neg => by simp [dropPredecessors, legal.2.2.1 i neg], ?_⟩
  · intro i pos
    have noPath : s.reaches i q = false := Bool.eq_false_iff.mpr fun reaches =>
      Bool.noConfusion (unforced.symm.trans (closed.propagateOn pos reaches))
    simp [dropPredecessors,legal.2.1 i pos,noPath]
  · intro i j reaches on
    obtain ⟨was,notBefore⟩ := Bool.and_eq_true_iff.mp on
    simp only [Bool.not_eq_true'] at notBefore
    have noPath : s.reaches j q = false := Bool.eq_false_iff.mpr fun path =>
      Bool.noConfusion (notBefore.symm.trans (closed.trans reaches path))
    simp [dropPredecessors,legal.follow reaches was,noPath]

/-- Every proposed antichain is simultaneously unforced in a constructible first-batch fiber. -/
theorem Summary.antichain_witness (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (outer classes : List (Fin k)) (compatible : s.ResidualAntichain outer classes) :
    let v := s.residualWitness classes
    s.Accepts v ∧ ∀ q ∈ classes, q ∈ (s.fiberSummary outer v).freeRepresentatives := by
  let v := s.residualWitness classes
  have validClass (i : Fin k) (used : i ∈ classes) : s.Free i ∧ s.representative i = i :=
    (s.mem_freeRepresentatives i).mp ((s.mem_residualCandidates ..).mp (compatible.2.1 i used)).1
  have admitted := s.residualWitness_accepts closed legal classes (fun i used => (validClass i used).1)
  refine ⟨admitted, ?_⟩
  intro q allowed
  have qTrue : v q = true := Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨q,allowed,closed.refl q⟩))
  let low := dropPredecessors s v q
  have lowFits := dropPredecessors_accepts s closed admitted q (validClass q allowed).1.1
  have same : outer.map low = outer.map v := by
    apply List.map_congr_left
    intro o listed
    by_cases toQ : s.reaches o q = true
    · have off : v o = false := by
        apply Bool.eq_false_iff.mpr
        intro on
        simp only [v,residualWitness,Bool.or_eq_true_iff,List.any_eq_true] at on
        rcases on with fixed | ⟨a,member,fromA⟩
        · exact Bool.noConfusion ((validClass q allowed).1.1.symm.trans (closed.propagateOn fixed toQ))
        · exact Bool.noConfusion ((compatible.2.2 a member q allowed).symm.trans
            ((s.viaOuter_exact ..).mpr ⟨o,listed,fromA,toQ⟩))
      simp [low,dropPredecessors,off]
    · simp [low,dropPredecessors,Bool.eq_false_iff.mpr toQ]
  have loAdmitted := (s.fiberSummary_exact closed outer v admitted low).mpr ⟨lowFits,same⟩
  have hiAdmitted := (s.fiberSummary_exact closed outer v admitted v).mpr ⟨admitted,rfl⟩
  have qFalse : low q = false := by simp [low,dropPredecessors,closed.refl]
  refine ((s.fiberSummary outer v).mem_freeRepresentatives q).mpr ⟨⟨?_,?_⟩,?_⟩
  · exact Bool.eq_false_iff.mpr (fun on => Bool.noConfusion (qFalse.symm.trans (loAdmitted.2.1 q on)))
  · exact Bool.eq_false_iff.mpr (fun off => Bool.noConfusion (qTrue.symm.trans (hiAdmitted.2.2.1 q off)))
  · rw [s.fiber_rep]
    exact (validClass q allowed).2

def Summary.HasSecondBatchBudget (s : Summary k) (outer : List (Fin k)) (budget : Nat) : Prop :=
  ∀ v, s.Accepts v → ∃ key : List (Fin k), key.length ≤ budget ∧ s.FiberDeterminesPorts outer v key

/-- Moving one binary probe to the second batch costs at most that probe and
one key for each of its possible answers. -/
theorem Summary.HasSecondBatchBudget.defer_probe {s : Summary k} {outer : List (Fin k)} {p : Fin k} {b : Nat}
    (enough : s.HasSecondBatchBudget (p::outer) b) : s.HasSecondBatchBudget outer (2*b+1) := by
  intro v legal
  have chooseKey (bit : Bool) : ∃ key : List (Fin k), key.length ≤ b ∧
      ∀ a c, s.Accepts a → s.Accepts c → outer.map a = outer.map v → outer.map c = outer.map v →
        a p = bit → c p = bit → key.map a = key.map c → a = c := by
    by_cases existsAnswer : ∃ witness : Fin k → Bool,
        s.Accepts witness ∧ outer.map witness = outer.map v ∧ witness p = bit
    · obtain ⟨witness,legalWitness,agrees,answer⟩ := existsAnswer
      obtain ⟨key,small,determines⟩ := enough witness legalWitness
      refine ⟨key,small,fun a c legalA legalC firstA firstC bitA bitC selected => ?_⟩
      have branchA : (p::outer).map a = (p::outer).map witness := by
        simp only [List.map_cons,bitA,answer,firstA,agrees]
      have branchC : (p::outer).map c = (p::outer).map witness := by
        simp only [List.map_cons,bitC,answer,firstC,agrees]
      exact determines a c legalA legalC branchA branchC selected
    · exact ⟨[],Nat.zero_le _,fun a _ legalA _ firstA _ bitA _ _ => (existsAnswer ⟨a,legalA,firstA,bitA⟩).elim⟩
  obtain ⟨low,smallLow,lowDecodes⟩ := chooseKey false
  obtain ⟨high,smallHigh,highDecodes⟩ := chooseKey true
  let plan := p::(low++high)
  refine ⟨plan,by simp [plan]; omega,fun a c legalA legalC firstA firstC same => ?_⟩
  have sameAt (i : Fin k) (used : i ∈ plan) : a i = c i := List.map_inj_left.mp same i used
  have sameBit := sameAt p List.mem_cons_self
  cases bitA : a p with
  | false =>
    exact lowDecodes a c legalA legalC firstA firstC bitA (sameBit.symm.trans bitA)
      (List.map_congr_left fun i used => sameAt i (List.mem_cons_of_mem _ (List.mem_append_left _ used)))
  | true =>
    exact highDecodes a c legalA legalC firstA firstC bitA (sameBit.symm.trans bitA)
      (List.map_congr_left fun i used => sameAt i (List.mem_cons_of_mem _ (List.mem_append_right _ used)))

/-- Worst second-batch cost is exactly the width of the first-batch-induced strict order. -/
theorem Summary.secondBatchBudget_exact (s : Summary k) (closed : s.Closed) {seed : Fin k → Bool}
    (legal : s.Accepts seed) (outer : List (Fin k)) (budget : Nat) :
    s.HasSecondBatchBudget outer budget ↔
      ∀ candidates, s.ResidualAntichain outer candidates → candidates.length ≤ budget := by
  constructor
  · intro enough candidates compatible
    obtain ⟨valid,subset⟩ := s.antichain_witness closed legal outer candidates compatible
    obtain ⟨key,small,determines⟩ := enough _ valid
    exact Nat.le_trans (nodup_length_of_subset _ _ compatible.1 subset)
      (Nat.le_trans ((s.fiberPortKey_minimal closed valid outer).2 _ determines) small)
  · intro bound v valid
    exact ⟨(s.fiberSummary outer v).freeRepresentatives,
      bound _ (s.fiber_is_antichain closed outer valid), (s.fiberPortKey_minimal closed valid outer).1⟩

end CVLab.HighLifeRowBlocks.Clause

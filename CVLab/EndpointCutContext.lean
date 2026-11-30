import CVLab.CutContextCode
import CVLab.PackedEndpoint

namespace CVLab

open BoundaryMachine

private abbrev endpointRun (ports : Nat) (table : PortTable) (pool : Nat) (word : List (Fin 128)) : Nat :=
  (packedEndpointMachine ports table 0).run pool word

private theorem endpointRun_irrelevant_left (ports : Nat) (table : PortTable) (left pool : Nat) (word : List (Fin 128)) :
    (packedEndpointMachine ports table left).run pool word = endpointRun ports table pool word := by
  induction word generalizing pool with
  | nil => rfl
  | cons label rest ih => exact ih _

private theorem endpointRun_union (ports : Nat) (table : PortTable) (pool : Nat)
    (word : List (Fin 128)) (bit : Fin ports) :
    (endpointRun ports table pool word).testBit bit.val = true ↔
      ∃ initial : Fin ports, pool.testBit initial.val = true ∧
        (endpointRun ports table (2 ^ initial.val) word).testBit bit.val = true := by
  induction word generalizing pool with
  | nil =>
    change pool.testBit bit.val = true ↔ ∃ initial : Fin ports,
      pool.testBit initial.val = true ∧ (2 ^ initial.val).testBit bit.val = true
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun found => ⟨bit, found, rfl⟩, fun ⟨i, found, eq⟩ => eq ▸ found⟩
  | cons label rest ih =>
    let next (start : Nat) := readLabelMask (packedEndpointTransfers ports table start) label
    change (endpointRun ports table (next pool) rest).testBit bit.val = true ↔ ∃ initial : Fin ports,
      pool.testBit initial.val = true ∧ (endpointRun ports table (next (2 ^ initial.val)) rest).testBit bit.val = true
    rw [ih]
    constructor
    · rintro ⟨middle, reached, covers⟩
      obtain ⟨initial, chosen, travels⟩ := (packedEndpointTransfers_member ports table pool label middle.val).mp reached
      refine ⟨initial, chosen, (ih _).mpr ⟨middle, ?_, covers⟩⟩
      exact (packedEndpointTransfers_member _ _ _ _ _).mpr ⟨initial, by simp [Nat.testBit_two_pow], travels⟩
    · rintro ⟨initial, chosen, final⟩
      obtain ⟨middle, reached, covers⟩ := (ih _).mp final
      obtain ⟨source, inPool, moves⟩ :=
        (packedEndpointTransfers_member ports table (2 ^ initial.val) label middle.val).mp reached
      have same : initial = source := Fin.ext (by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using inPool)
      refine ⟨middle, (packedEndpointTransfers_member _ _ _ _ _).mpr ⟨initial, chosen, ?_⟩, covers⟩
      rwa [same]

def EndpointRightContext {ports : Nat} (table : PortTable) (east : Fin ports → Bool) (word : List (Fin 128))
    (cut : Fin ports) : Prop :=
  (endpointRun ports table (packedEndpointBoundary ports east) word).testBit cut.val = true

def EndpointLeftContext {ports : Nat} (table : PortTable) (west : Fin ports → Bool) (word : List (Fin 128))
    (cut : Fin ports) : Prop :=
  ∃ out : Fin ports, west out = true ∧ (endpointRun ports table (2 ^ cut.val) word).testBit out.val = true

theorem endpointLeftContext_nil {ports : Nat} (table : PortTable) (west : Fin ports → Bool) (p : Fin ports) :
    EndpointLeftContext table west [] p ↔ west p = true := by
  unfold EndpointLeftContext
  simp only [run, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun ⟨_,good,equal⟩ => Fin.ext equal ▸ good, fun good => ⟨p,good,rfl⟩⟩

theorem endpointLeftContext_cons {ports : Nat} (table : PortTable) (west : Fin ports → Bool)
    (label : Fin 128) (rest : List (Fin 128)) (p : Fin ports) :
    EndpointLeftContext table west (label :: rest) p ↔
      ∃ q : Fin ports, (readLabelMask (labelMasks (portColumn table p)) label).testBit q.val = true ∧
        EndpointLeftContext table west rest q := by
  unfold EndpointLeftContext
  change (∃ out : Fin ports, west out = true ∧
    (endpointRun ports table (readLabelMask (packedEndpointTransfers ports table (2 ^ p.val)) label)
      rest).testBit out.val = true) ↔ _
  let moved := readLabelMask (packedEndpointTransfers ports table (2 ^ p.val)) label
  have step (q : Fin ports) :
      moved.testBit q.val = true ↔ (readLabelMask (labelMasks (portColumn table p)) label).testBit q.val = true := by
    change (readLabelMask (packedEndpointTransfers ports table (2 ^ p.val)) label).testBit q.val = true ↔ _
    simp only [packedEndpointTransfers_member, Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨source,same,edge⟩
      have eq : p = source := Fin.ext same
      exact eq.symm ▸ edge
    · intro edge
      exact ⟨p,rfl,edge⟩
  constructor
  · rintro ⟨out,atWest,found⟩
    obtain ⟨q,reached,tail⟩ := (endpointRun_union ports table moved rest out).mp found
    exact ⟨q,(step q).mp reached,out,atWest,tail⟩
  · rintro ⟨q,edge,out,atWest,tail⟩
    exact ⟨out,atWest,(endpointRun_union ports table moved rest out).mpr ⟨q,(step q).mpr edge,tail⟩⟩

private theorem cutRun_accepts {ports : Nat} (west : Fin ports → Bool) (pool : Nat) :
    packedBoundaryAccepts (packedEndpointBoundary ports west) pool = true ↔
      ∃ out : Fin ports, west out = true ∧ pool.testBit out.val = true := by
  unfold packedBoundaryAccepts
  rw [bne_iff_ne]
  constructor
  · intro accepted
    apply Classical.byContradiction
    intro none
    apply accepted
    apply Nat.eq_of_testBit_eq
    intro bit
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases allowed : (packedEndpointBoundary ports west).testBit bit
    · rfl
    · obtain ⟨p, equal, yes⟩ := (packedEndpointBoundary_member ports west bit).mp allowed
      cases live : pool.testBit bit
      · rfl
      · exact (none ⟨p, yes, equal.symm ▸ live⟩).elim
  · rintro ⟨p, yes, found⟩ no
    have enabled := (packedEndpointBoundary_member ports west p.val).mpr ⟨p, rfl, yes⟩
    have contradictionAt := congrArg (fun bits : Nat => bits.testBit p.val) no
    simp only [Nat.testBit_and, Nat.zero_testBit, enabled, found, Bool.true_and] at contradictionAt
    contradiction

/-- An arbitrary split of a recognized word is equivalent to an exact join of its local contexts. -/
theorem endpointContexts_exact {ports : Nat} (table : PortTable) (west east : Fin ports → Bool)
    (right left : List (Fin 128)) :
    let machine := packedEndpointMachine ports table (packedEndpointBoundary ports west)
    machine.emit (machine.run (packedEndpointBoundary ports east) (right ++ left)) = true ↔
      SharedPort (EndpointLeftContext table west) (EndpointRightContext table east) left right := by
  dsimp only
  unfold EndpointLeftContext EndpointRightContext SharedPort
  rw [(packedEndpointMachine ports table (packedEndpointBoundary ports west)).run_append]
  rw [endpointRun_irrelevant_left, endpointRun_irrelevant_left]
  change packedBoundaryAccepts (packedEndpointBoundary ports west)
    (endpointRun ports table (endpointRun ports table (packedEndpointBoundary ports east) right) left) = true ↔ _
  rw [cutRun_accepts]
  constructor
  · rintro ⟨out, fits, found⟩
    obtain ⟨cut, reaches, ends⟩ := (endpointRun_union ports table _ left out).mp found
    exact ⟨cut, ⟨out,fits,ends⟩, reaches⟩
  · rintro ⟨cut, ⟨out,fits,ends⟩, reaches⟩
    exact ⟨out, fits, (endpointRun_union ports table _ left out).mpr ⟨cut,reaches,ends⟩⟩

end CVLab

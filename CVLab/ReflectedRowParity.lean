import CVLab.PackedRowParity

namespace CVLab.UniformRows.PackedParity

open OddSupport

/-- A selector joins exactly the two mirror images of each retained
    coordinate. Entries with no selector value are fixed at zero. -/
structure ReflectionSlots (time dim : Nat) where
  select : Fin (2*time+1) → Option (Fin dim)
  mirror : ∀ i, select i.rev = select i
  reaches : ∀ slot, ∃ i, select i = some slot
  fibres : ∀ i j slot, select i = some slot → select j = some slot → i = j ∨ i.rev = j

def omitted {time dim : Nat} (select : Fin (2*time+1) → Option (Fin dim)) : List (Fin (2*time+1)) :=
  (List.finRange (2*time+1)).filter fun i => (select i).isNone

def keepsZeros {time dim : Nat} (select : Fin (2*time+1) → Option (Fin dim)) (bits : Fin (2*time+1) → Bool) : Bool :=
  (omitted select).all fun i => !bits i

private theorem keepsZeros_iff {time dim : Nat} (select : Fin (2*time+1) → Option (Fin dim))
    (bits : Fin (2*time+1) → Bool) :
    keepsZeros select bits = true ↔ ∀ i, select i = none → bits i = false := by
  simp only [keepsZeros,List.all_eq_true,omitted,List.mem_filter,mem_finRange,true_and,Option.isNone_iff_eq_none,
    Bool.not_eq_true']

private theorem finRange_vals (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_finRange,Fin.val_mk,List.getElem_range]
    rfl

def acceptsWithZeros {time dim : Nat} (select : Fin (2*time+1) → Option (Fin dim))
    (w : BitVec (2*time+1)) : Bool :=
  windowWord true time w && keepsZeros select (readBits w)

/-- The reflection parity can be computed on one slot per mirror orbit. -/
theorem symmetric_certificate {time dim : Nat} (codec : ReflectionSlots time dim) :
    certificate time dim codec.select =
      decide ((acceptingInputs (acceptsWithZeros codec.select)).length%2 = 1) := by
  let n := 2*time+1
  let points := acceptingInputs (acceptsWithZeros codec.select)
  let reflectBits (a : Fin (2^n)) : Fin (2^n) := (writeBits (fun i => readBits (BitVec.ofFin a) i.rev)).toFin
  have reflectRead (a : Fin (2^n)) (i : Fin n) :
      readBits (BitVec.ofFin (reflectBits a)) i = readBits (BitVec.ofFin a) i.rev := by
    simp [reflectBits,BitVec.ofFin_toFin,readBits_writeBits]
  have bits_injective (a b : Fin (2^n))
      (agrees : ∀ i : Fin n, readBits (BitVec.ofFin a) i = readBits (BitVec.ofFin b) i) : a = b := by
    have h := congrArg writeBits (funext agrees)
    simp only [writeBits_readBits] at h
    exact congrArg BitVec.toFin h
  have involutive (a : Fin (2^n)) : reflectBits (reflectBits a) = a :=
    bits_injective _ _ (fun i => by rw [reflectRead,reflectRead,Fin.rev_rev])
  have preserves (a : Fin (2^n)) (seen : a ∈ points) : reflectBits a ∈ points := by
    have accepted : acceptsWithZeros codec.select (BitVec.ofFin a) = true := (List.mem_filter.mp seen).2
    obtain ⟨live,vacant⟩ := Bool.and_eq_true_iff.mp accepted
    apply List.mem_filter.mpr
    refine ⟨mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
    · unfold windowWord windowReadout at live ⊢
      rw [show readBits (BitVec.ofFin (reflectBits a)) = _ from funext (reflectRead a),
        fromWindow_reflect,replay_reflect]
      exact live
    · apply (keepsZeros_iff ..).mpr
      intro i blank
      rw [reflectRead]
      exact (keepsZeros_iff ..).mp vacant i.rev ((codec.mirror i).trans blank)
  have distinct : points.Nodup := (finRange_distinct _).filter _
  have parity := parity_fixed_points reflectBits involutive points distinct preserves
  let fixed := points.filter fun a => decide (reflectBits a = a)
  let build (seed : Fin (2^dim)) : Fin (2^n) :=
    (writeBits (assignment codec.select seed.val)).toFin
  have buildRead (seed : Fin (2^dim)) (i : Fin n) :
      readBits (BitVec.ofFin (build seed)) i = assignment codec.select seed.val i := by
    simp only [build,BitVec.ofFin_toFin,readBits_writeBits]
  have seed_injective (a b : Fin (2^dim)) (same : build a = build b) : a = b := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases fits : j < dim
    · let slot : Fin dim := ⟨j,fits⟩
      obtain ⟨i,source⟩ := codec.reaches slot
      have eq := (buildRead a i).symm.trans ((congrArg (fun x => readBits (BitVec.ofFin x) i) same).trans (buildRead b i))
      simpa only [assignment,source,Option.elim_some,slot,Fin.val_mk] using eq
    · have bound := Nat.pow_le_pow_right (by decide : 0 < 2) (show dim ≤ j by omega)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt bound),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt bound)]
  let accepted (seed : Fin (2^dim)) := windowReadout true time (assignment codec.select seed.val)
  let seeds := (List.finRange (2^dim)).filter accepted
  have images (seed : Fin (2^dim)) (live : accepted seed = true) : build seed ∈ fixed := by
    apply List.mem_filter.mpr
    constructor
    · apply List.mem_filter.mpr
      refine ⟨mem_finRange _,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩⟩
      · change windowReadout true time (readBits (BitVec.ofFin (build seed))) = true
        rw [show readBits (BitVec.ofFin (build seed)) = _ from funext (buildRead seed)]
        exact live
      · apply (keepsZeros_iff ..).mpr
        intro i blank
        simp only [buildRead,assignment,blank,Option.elim_none]
    · apply decide_eq_true
      apply bits_injective
      intro i
      simp only [reflectRead,buildRead,assignment,codec.mirror]
  have preimage (a : Fin (2^n)) (seen : a ∈ fixed) : ∃ seed ∈ seeds, build seed = a := by
    obtain ⟨inSupport,stays⟩ := List.mem_filter.mp seen
    have fixedBy : reflectBits a = a := of_decide_eq_true stays
    have acceptedA : acceptsWithZeros codec.select (BitVec.ofFin a) = true := (List.mem_filter.mp inSupport).2
    obtain ⟨live,blank⟩ := Bool.and_eq_true_iff.mp acceptedA
    let representative (slot : Fin dim) := Classical.choose (codec.reaches slot)
    let compressed := writeBits (fun slot => readBits (BitVec.ofFin a) (representative slot))
    let seed := compressed.toFin
    have restoration : build seed = a := by
      apply bits_injective
      intro i
      rw [buildRead]
      cases pick : codec.select i with
      | none =>
        simpa only [assignment,pick,Option.elim_none] using ((keepsZeros_iff ..).mp blank i pick).symm
      | some slot =>
        have sampled : seed.val.testBit slot.val = readBits (BitVec.ofFin a) (representative slot) := by
          calc
            _ = readBits (BitVec.ofFin seed) slot := (BitVec.getLsbD_ofFin seed slot.val).symm
            _ = _ := by simp only [seed,BitVec.ofFin_toFin,compressed,readBits_writeBits]
        simp only [assignment,pick,Option.elim_some,sampled]
        rcases codec.fibres i (representative slot) slot pick (Classical.choose_spec (codec.reaches slot)) with same | reverse
        · rw [← same]
        · rw [← reverse,← reflectRead,fixedBy]
    refine ⟨seed,List.mem_filter.mpr ⟨mem_finRange _,?_⟩,restoration⟩
    change windowReadout true time (assignment codec.select seed.val) = true
    rw [← show readBits (BitVec.ofFin (build seed)) = _ from funext (buildRead seed),restoration]
    exact live
  have mappedDistinct : (seeds.map build).Nodup := by
    apply List.pairwise_map.mpr
    exact ((finRange_distinct _).filter _).imp fun different eq => different (seed_injective _ _ eq)
  have equal : seeds.length = fixed.length := by
    rw [← List.length_map (f := build)]
    exact Nat.le_antisymm
      (nodup_length_of_subset _ _ mappedDistinct (fun a seen => by
        obtain ⟨seed,listed,rfl⟩ := List.mem_map.mp seen
        exact images seed (List.mem_filter.mp listed).2))
      (nodup_length_of_subset _ _ (distinct.filter _) (fun a seen => by
        obtain ⟨seed,listed,same⟩ := preimage a seen
        exact List.mem_map.mpr ⟨seed,listed,same⟩))
  have count : ((List.range (2^dim)).filter
      (fun seed => windowReadout true time (assignment codec.select seed))).length = seeds.length := by
    rw [← finRange_vals,List.filter_map,List.length_map]
    rfl
  rw [certificate_semantics,seedParity_count,count,equal,← parity]

theorem lower_of_symmetric_certificate {time dim : Nat} (codec : ReflectionSlots time dim)
    (odd : certificate time dim codec.select = true) (degree : Nat)
    (short : degree+(omitted codec.select).length < 2*time+1) :
    ¬ SlotDegree (State := fun _ : Fin (2*time+1) => Bool) degree (windowReadout true time) := by
  intro small
  have mask : SlotDegree (State := fun _ : Fin (2*time+1) => Bool) (omitted codec.select).length
      (keepsZeros codec.select) := by
    refine .generator ⟨omitted codec.select,Nat.le_refl _,?_⟩
    intro a b agree
    apply Bool.eq_iff_iff.mpr
    simp only [keepsZeros,List.all_eq_true]
    constructor
    · intro yes i listed
      rw [← agree i listed]
      exact yes i listed
    · intro yes i listed
      rw [agree i listed]
      exact yes i listed
  have product := BooleanInteraction.degree_product small mask
  rw [symmetric_certificate codec] at odd
  have impossible := odd_support_degree_lower (acceptsWithZeros codec.select) (of_decide_eq_true odd) short
  apply impossible
  have bits (input : Fin (2*time+1) → Bool) : readBits (writeBits input) = input := funext (readBits_writeBits input)
  simpa only [acceptsWithZeros,windowWord,bits] using product

end CVLab.UniformRows.PackedParity

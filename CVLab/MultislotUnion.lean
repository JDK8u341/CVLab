import CVLab.EndpointUnionSpan

namespace CVLab

def setUnionInput {slots : Nat} (inputs : Fin slots → Nat) (slot : Fin slots) (pool : Nat) : Fin slots → Nat :=
  fun i => if i = slot then pool else inputs i

/-- All local alternatives are existential. Fixing the other inputs,
an empty input gives no endpoint and a union is evaluated by union. -/
structure MultislotUnionLaw {slots : Nat} (join : (Fin slots → Nat) → Nat) : Prop where
  empty : ∀ inputs slot, join (setUnionInput inputs slot 0) = 0
  combine : ∀ inputs slot a b, join (setUnionInput inputs slot (a ||| b)) =
    join (setUnionInput inputs slot a) ||| join (setUnionInput inputs slot b)

private theorem setUnionInput_head {slots : Nat} (tail : Fin slots → Nat) (head value : Nat) :
    setUnionInput (Fin.cases head tail) 0 value = Fin.cases value tail := by
  funext i
  cases i using Fin.cases with
  | zero => simp [setUnionInput]
  | succ i => simp [setUnionInput, Fin.succ_ne_zero]

private theorem setUnionInput_tail {slots : Nat} (tail : Fin slots → Nat)
    (slot : Fin slots) (head value : Nat) :
    setUnionInput (Fin.cases head tail) slot.succ value = Fin.cases head (setUnionInput tail slot value) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [setUnionInput, (Fin.succ_ne_zero slot).symm]
  | succ i => simp [setUnionInput]

/-- A multislot operation can be checked on the product of generator families,
provided it distributes over candidate union separately at every input. -/
theorem multislotUnion_agree {slots : Nat} (raw coded : (Fin slots → Nat) → Nat)
    (rawLaw : MultislotUnionLaw raw) (codedLaw : MultislotUnionLaw coded)
    (basis : Fin slots → List Nat)
    (generators : ∀ values, (∀ i, values i ∈ basis i) → coded values = raw values)
    (inputs : Fin slots → Nat) (spanned : ∀ i, UnionSpan (basis i) (inputs i)) :
    coded inputs = raw inputs := by
  induction slots with
  | zero => exact generators inputs (fun i => Fin.elim0 i)
  | succ n ih =>
    let tail : Fin n → Nat := fun i => inputs i.succ
    have allHead (head : Nat) (range : UnionSpan (basis 0) head) : coded (Fin.cases head tail) = raw (Fin.cases head tail) := by
      induction range with
      | empty =>
        rw [← setUnionInput_head tail 0 0, rawLaw.empty, codedLaw.empty]
      | @generator choice present =>
        let nextRaw (values : Fin n → Nat) := raw (Fin.cases choice values)
        let nextCoded (values : Fin n → Nat) := coded (Fin.cases choice values)
        have law {f : (Fin (n + 1) → Nat) → Nat} (old : MultislotUnionLaw f) :
            MultislotUnionLaw (fun values => f (Fin.cases choice values)) := by
          constructor
          · intro values i
            simpa only [← setUnionInput_tail] using old.empty (Fin.cases choice values) i.succ
          · intro values i a b
            simpa only [← setUnionInput_tail] using old.combine (Fin.cases choice values) i.succ a b
        have check (values : Fin n → Nat) (selected : ∀ j, values j ∈ basis j.succ) :
            nextCoded values = nextRaw values := by
          apply generators
          intro j
          cases j using Fin.cases with
          | zero => exact present
          | succ j => exact selected j
        exact ih nextRaw nextCoded (law rawLaw) (law codedLaw) (fun i => basis i.succ)
          check tail (fun i => spanned i.succ)
      | @join a b _ _ ha hb =>
        have r := rawLaw.combine (Fin.cases 0 tail) 0 a b
        have c := codedLaw.combine (Fin.cases 0 tail) 0 a b
        simp only [setUnionInput_head] at r c
        rw [r, c, ha, hb]
    have recovered : Fin.cases (inputs 0) tail = inputs := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [← recovered]
    exact allHead _ (spanned 0)

structure UnionMap (encode : Nat → Nat) : Prop where
  empty : encode 0 = 0
  combine : ∀ a b, encode (a ||| b) = encode a ||| encode b

theorem colorImage_unionMap (classes : Array Nat) : UnionMap (colorImage classes) :=
  ⟨colorImage_empty classes,colorImage_union classes⟩

structure MultislotSample {slots : Nat} (ports : Fin slots → Nat) (outputs : Nat) where
  input : (i : Fin slots) → Fin (ports i)
  output : Fin outputs

open BoundaryMachine in
def multislotTable {slots outputs : Nat} {ports : Fin slots → Nat}
    (rows : List (MultislotSample ports outputs)) (values : Fin slots → Nat) : Nat :=
  packStateSet ((rows.filter fun row =>
    (List.finRange slots).all fun i => (values i).testBit (row.input i).val).map MultislotSample.output)

theorem multislotTable_member {slots outputs : Nat} {ports : Fin slots → Nat}
    (rows : List (MultislotSample ports outputs)) (values : Fin slots → Nat) (bit : Nat) :
    (multislotTable rows values).testBit bit = true ↔
      ∃ row ∈ rows, (∀ i, (values i).testBit (row.input i).val = true) ∧ row.output.val = bit := by
  simp only [multislotTable, BoundaryMachine.packStateSet_bit, List.mem_map, List.mem_filter,
    List.all_eq_true, mem_finRange, forall_const]
  constructor
  · rintro ⟨_,⟨row,⟨present,uses⟩,rfl⟩,value⟩
    exact ⟨row,present,uses,value⟩
  · rintro ⟨row,present,uses,value⟩
    exact ⟨row.output,⟨row,⟨present,uses⟩,rfl⟩,value⟩

/-- Existential local certificates, with different input widths at different slots,
automatically satisfy the separate union laws. -/
theorem multislotTable_unionLaw {slots outputs : Nat} {ports : Fin slots → Nat}
    (rows : List (MultislotSample ports outputs)) : MultislotUnionLaw (multislotTable rows) := by
  constructor
  · intro values slot
    apply Nat.eq_of_testBit_eq
    intro bit
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.zero_testBit, multislotTable_member, Bool.false_eq_true, iff_false]
    rintro ⟨row,_,uses,_⟩
    have used := uses slot
    simp [setUnionInput] at used
  · intro values slot a b
    apply Nat.eq_of_testBit_eq
    intro bit
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_or, Bool.or_eq_true, multislotTable_member]
    constructor
    · rintro ⟨row,present,uses,out⟩
      have selected := uses slot
      simp only [setUnionInput, if_pos rfl, if_true, Nat.testBit_or, Bool.or_eq_true] at selected
      have witness (part : Nat) (hit : part.testBit (row.input slot).val = true) :
          ∃ row ∈ rows, (∀ i, (setUnionInput values slot part i).testBit (row.input i).val = true) ∧
            row.output.val = bit := by
        refine ⟨row,present,fun i => ?_,out⟩
        by_cases same : i = slot
        · subst i
          simpa [setUnionInput] using hit
        · simpa only [setUnionInput, if_neg same] using uses i
      exact selected.imp (witness a) (witness b)
    · have witness (part : Nat) (larger : ∀ k, part.testBit k = true → (a ||| b).testBit k = true)
          (row : MultislotSample ports outputs)
          (uses : ∀ i, (setUnionInput values slot part i).testBit (row.input i).val = true) :
          ∀ i, (setUnionInput values slot (a ||| b) i).testBit (row.input i).val = true := by
        intro i
        by_cases same : i = slot
        · subst i
          simpa only [setUnionInput, if_pos rfl] using larger _ (by simpa [setUnionInput] using uses slot)
        · simpa only [setUnionInput, if_neg same] using uses i
      rintro (⟨row,present,uses,out⟩ | ⟨row,present,uses,out⟩)
      · exact ⟨row,present,witness a (fun k hit => by simp [Nat.testBit_or,hit]) row uses,out⟩
      · exact ⟨row,present,witness b (fun k hit => by simp [Nat.testBit_or,hit]) row uses,out⟩

/-- Propagate an independently typed family of seam codes through a local join. -/
theorem multislot_recode_of_generators {slots : Nat} (raw coded : (Fin slots → Nat) → Nat)
    (rawLaw : MultislotUnionLaw raw) (codedLaw : MultislotUnionLaw coded)
    (encode : Fin slots → Nat → Nat) (output : Nat → Nat)
    (inputLaws : ∀ i, UnionMap (encode i)) (outputLaw : UnionMap output)
    (basis : Fin slots → List Nat)
    (verified : ∀ values, (∀ i, values i ∈ basis i) →
      coded (fun i => encode i (values i)) = output (raw values))
    (inputs : Fin slots → Nat) (spanned : ∀ i, UnionSpan (basis i) (inputs i)) :
    coded (fun i => encode i (inputs i)) = output (raw inputs) := by
  have commute (values : Fin slots → Nat) (slot : Fin slots) (pool : Nat) :
      (fun i => encode i (setUnionInput values slot pool i)) =
        setUnionInput (fun i => encode i (values i)) slot (encode slot pool) := by
    funext i
    by_cases same : i = slot
    · subst i; simp [setUnionInput]
    · simp [setUnionInput, same]
  have outputSide : MultislotUnionLaw (fun inputs => output (raw inputs)) := by
    constructor
    · intro values i
      rw [rawLaw.empty, outputLaw.empty]
    · intro values i a b
      rw [rawLaw.combine, outputLaw.combine]
  have inputSide : MultislotUnionLaw (fun values => coded (fun i => encode i (values i))) := by
    constructor
    · intro values i
      rw [commute, (inputLaws i).empty, codedLaw.empty]
    · intro values i a b
      rw [commute, (inputLaws i).combine, codedLaw.combine, commute, commute]
  exact multislotUnion_agree _ _ outputSide inputSide basis verified inputs spanned

end CVLab

import CVLab.MultislotUnion

namespace CVLab

open BoundaryMachine

def multislotInputs : (slots : Nat) → (ports : Fin slots → Nat) → List ((i : Fin slots) → Fin (ports i))
  | 0, _ => [fun i => Fin.elim0 i]
  | n + 1, ports => (List.finRange (ports 0)).flatMap fun head =>
    (multislotInputs n (fun i => ports i.succ)).map fun tail => Fin.cases head tail

theorem multislotInputs_complete {slots : Nat} (ports : Fin slots → Nat) (input : (i : Fin slots) → Fin (ports i)) :
    input ∈ multislotInputs slots ports := by
  induction slots with
  | zero =>
    have eq : input = fun i => Fin.elim0 i := by funext i; exact Fin.elim0 i
    simp [multislotInputs, eq]
  | succ n ih =>
    unfold multislotInputs
    refine List.mem_flatMap.mpr ⟨input 0,mem_finRange _,List.mem_map.mpr ⟨fun i => input i.succ,ih _ _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> rfl

/-- Substitute a deterministic local rule into the finite product of typed input histories. -/
def tabulateMultislot {slots outputs : Nat} {ports : Fin slots → Nat}
    (eval : ((i : Fin slots) → Fin (ports i)) → Fin outputs) : List (MultislotSample ports outputs) :=
  (multislotInputs slots ports).map fun input => ⟨input,eval input⟩

theorem tabulateMultislot_singleton {slots outputs : Nat} {ports : Fin slots → Nat}
    (eval : ((i : Fin slots) → Fin (ports i)) → Fin outputs) (input : (i : Fin slots) → Fin (ports i)) :
    multislotTable (tabulateMultislot eval) (fun i => 2 ^ (input i).val) = 2 ^ (eval input).val := by
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  simp only [multislotTable_member, tabulateMultislot, List.mem_map, Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨row,⟨chosen,_,rfl⟩,equal,reaches⟩
    have same : input = chosen := funext (fun i => Fin.ext (equal i))
    exact same.symm ▸ reaches
  · intro reaches
    exact ⟨⟨input,eval input⟩,⟨input,multislotInputs_complete ports input,rfl⟩,fun _ => rfl,reaches⟩

def singletonMasks (width : Nat) : List Nat := (List.finRange width).map fun p => 2 ^ p.val

theorem singletonMasks_span (width pool : Nat) (bounded : pool < 2 ^ width) :
    UnionSpan (singletonMasks width) pool := by
  let members := (List.finRange width).filter fun p => pool.testBit p.val
  have packed : pool = packStateSet members := by
    apply Nat.eq_of_testBit_eq
    intro bit
    apply Bool.eq_iff_iff.mpr
    simp only [members, packStateSet_bit, List.mem_filter, mem_finRange, true_and]
    constructor
    · intro yes
      have inside : bit < width := by
        apply Classical.byContradiction
        intro high
        have bound := Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt high))
        exact Bool.noConfusion ((Nat.testBit_lt_two_pow bound).symm.trans yes)
      exact ⟨⟨bit,inside⟩,yes,rfl⟩
    · rintro ⟨p,hit,rfl⟩
      exact hit
  have fromList (selected : List (Fin width)) : UnionSpan (singletonMasks width) (packStateSet selected) := by
    induction selected with
    | nil => exact .empty
    | cons p rest ih =>
      exact .join (.generator (List.mem_map.mpr ⟨p,mem_finRange p,rfl⟩)) ih
  exact packed.symm ▸ fromList members

def imagePorts {width classes : Nat} (code : Fin width → Fin classes) (pool : Nat) : Nat :=
  packStateSet (((List.finRange width).filter fun p => pool.testBit p.val).map code)

theorem imagePorts_member {width classes : Nat} (code : Fin width → Fin classes) (pool bit : Nat) :
    (imagePorts code pool).testBit bit = true ↔ ∃ p : Fin width, pool.testBit p.val = true ∧ (code p).val = bit := by
  simp only [imagePorts, packStateSet_bit, List.mem_map, List.mem_filter, mem_finRange, true_and]
  exact ⟨fun ⟨_,⟨p,hit,rfl⟩,eq⟩ => ⟨p,hit,eq⟩,fun ⟨p,hit,eq⟩ => ⟨code p,⟨p,hit,rfl⟩,eq⟩⟩

theorem imagePorts_unionMap {width classes : Nat} (code : Fin width → Fin classes) : UnionMap (imagePorts code) := by
  constructor
  · apply Nat.eq_of_testBit_eq
    intro bit
    apply Bool.eq_iff_iff.mpr
    simp only [imagePorts_member, Nat.zero_testBit, Bool.false_eq_true, false_and, exists_false]
  · intro a b
    apply Nat.eq_of_testBit_eq
    intro bit
    apply Bool.eq_iff_iff.mpr
    simp only [Nat.testBit_or, Bool.or_eq_true, imagePorts_member]
    constructor
    · rintro ⟨p,one | two,eq⟩
      · exact .inl ⟨p,one,eq⟩
      · exact .inr ⟨p,two,eq⟩
    · rintro (⟨p,one,eq⟩ | ⟨p,two,eq⟩)
      · exact ⟨p,.inl one,eq⟩
      · exact ⟨p,.inr two,eq⟩

theorem imagePorts_singleton {width classes : Nat} (code : Fin width → Fin classes) (p : Fin width) :
    imagePorts code (2 ^ p.val) = 2 ^ (code p).val := by
  apply Nat.eq_of_testBit_eq
  intro bit
  apply Bool.eq_iff_iff.mpr
  simp only [imagePorts_member, Nat.testBit_two_pow, decide_eq_true_eq]
  exact ⟨fun ⟨q,same,ok⟩ => (show q = p from Fin.ext same.symm) ▸ ok,
    fun ok => ⟨p,rfl,ok⟩⟩

/-- A pointwise commuting rule induces exact recombination of arbitrary bounded candidate sets. -/
theorem tabulateMultislot_recode {slots outputs codedOutputs : Nat} {ports codes : Fin slots → Nat}
    (raw : ((i : Fin slots) → Fin (ports i)) → Fin outputs)
    (coded : ((i : Fin slots) → Fin (codes i)) → Fin codedOutputs)
    (encode : (i : Fin slots) → Fin (ports i) → Fin (codes i)) (output : Fin outputs → Fin codedOutputs)
    (pointwise : ∀ inputs, coded (fun i => encode i (inputs i)) = output (raw inputs))
    (pool : Fin slots → Nat) (bounded : ∀ i, pool i < 2 ^ ports i) :
    multislotTable (tabulateMultislot coded) (fun i => imagePorts (encode i) (pool i)) =
      imagePorts output (multislotTable (tabulateMultislot raw) pool) := by
  apply multislot_recode_of_generators _ _ (multislotTable_unionLaw _) (multislotTable_unionLaw _)
    (fun i => imagePorts (encode i)) (imagePorts output) (fun i => imagePorts_unionMap (encode i))
    (imagePorts_unionMap output) (fun i => singletonMasks (ports i)) _ pool
    (fun i => singletonMasks_span _ _ (bounded i))
  intro values builds
  have singletons (i : Fin slots) : ∃ p : Fin (ports i), 2 ^ p.val = values i := by
    obtain ⟨p,_,singleton⟩ := List.mem_map.mp (builds i)
    exact ⟨p,singleton⟩
  let input (i : Fin slots) := (singletons i).choose
  have same : values = fun i => 2 ^ (input i).val := funext (fun i => (singletons i).choose_spec.symm)
  rw [same]
  simp only [imagePorts_singleton, tabulateMultislot_singleton, pointwise]

end CVLab

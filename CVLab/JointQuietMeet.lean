import CVLab.JointQuietTransitions

namespace CVLab

def meetSuffixCheck (rear : JointPoolLayer) (incidence : Fin 64 → Nat) (j : Nat) : Bool :=
  rear.pool j == packBits (fun k => if h : k < 64 then (incidence ⟨k,h⟩).testBit j else false) 0 64

def meetPrefixCheck (front rear : JointPoolLayer) (incidence : Fin 64 → Nat) (i : Nat) : Bool :=
  selectMaskUnion (List.finRange 64) (front.pool i) (incidence ∘ jointReflection) == 2^rear.size-1

/-- An incidence row records the suffix pools containing one interface. Its
    union over a prefix pool describes exactly the suffixes meeting that pool. -/
theorem meetChecks_sound (front rear : JointPoolLayer) (incidence : Fin 64 → Nat)
    (suffixes : CheckRange (meetSuffixCheck rear incidence) 0 rear.size)
    (prefixes : CheckRange (meetPrefixCheck front rear incidence) 0 front.size) :
    front.Meets rear := by
  intro i hi j hj
  have hv := prefixes i hi
  rw [Nat.zero_add] at hv
  have matching := beq_iff_eq.mp hv
  have all : (2^rear.size-1).testBit j = true := by simp [Nat.testBit_two_pow_sub_one,hj]
  rw [← matching] at all
  obtain ⟨k,_,active,present⟩ := (selectMaskUnion_bit _ _ _ _).mp all
  refine ⟨k,active,?_⟩
  have sv := suffixes j hj
  rw [Nat.zero_add] at sv
  have bits := congrArg (fun n : Nat => n.testBit (jointReflection k).val) (beq_iff_eq.mp sv)
  dsimp only at bits
  rw [bits,testBit_packBits]
  simpa only [Nat.zero_le,true_and,Nat.zero_add,(jointReflection k).isLt,if_true,dif_pos] using present

theorem jointWindowAccepts_at {depth : Nat} (layers : Nat → JointPoolLayer)
    (initial : (layers 0).Covers jointPoolFull)
    (closure : ∀ n < depth, (layers n).Follows (layers (n+1)))
    (checked : (layers depth).Meets (layers depth))
    (word : List JointQuietLabel) (length : word.length ≤ 2*depth) : JointWindowAccepts word := by
  let extra := List.replicate (2*depth-word.length) (0 : JointQuietLabel)
  let padded := word ++ extra
  have full : padded.length = 2*depth := by simp [padded,extra]; omega
  let left := padded.take depth
  let right := padded.drop depth
  have leftLength : left.length = depth := by simp [left,full]; omega
  have rightLength : right.reverse.length = depth := by simp [right,full]; omega
  have cover := JointPoolLayer.covers_prefixes layers depth initial closure
  have accepted := JointPoolLayer.accepts_of_covers checked left right (cover left leftLength)
    (cover right.reverse rightLength)
  have whole : left ++ right = padded := List.take_append_drop depth padded
  rw [whole] at accepted
  exact jointWindowAccepts_of_prefix word extra accepted

end CVLab

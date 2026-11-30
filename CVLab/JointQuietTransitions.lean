import CVLab.JointQuietCertificate

namespace CVLab

def jointNibbleSource (block : Fin 16) (bit : Fin 4) : Fin 64 :=
  ⟨4*block.val + bit.val, by have a := block.isLt; have b := bit.isLt; omega⟩

def jointNibbleMask (label : JointQuietLabel) (block digit : Fin 16) : Nat :=
  selectMaskUnion (List.finRange 4) digit.val (fun bit => jointEdgeMask label (jointNibbleSource block bit))

def jointNibbleDigit (mask : Nat) (block : Fin 16) : Fin 16 :=
  ⟨(mask >>> (4*block.val)) &&& 15, Nat.and_lt_two_pow _ (show 15 < 2^4 by decide)⟩

private theorem jointNibbleDigit_bit (mask : Nat) (block : Fin 16) (bit : Fin 4) :
    (jointNibbleDigit mask block).val.testBit bit.val =
      mask.testBit (jointNibbleSource block bit).val := by
  have ones : (15 : Nat).testBit bit.val = true := (by decide : ∀ i : Fin 4, (15 : Nat).testBit i.val = true) bit
  simp [jointNibbleDigit,jointNibbleSource,Nat.testBit_and,Nat.testBit_shiftRight,ones,Nat.add_comm]

def jointAdvanceFromTable (table : JointQuietLabel → Fin 16 → Fin 16 → Nat)
    (state : Nat) (label : JointQuietLabel) : Nat :=
  selectMaskUnion (List.finRange 16) (2^16-1) (fun block => table label block (jointNibbleDigit state block))

theorem jointAdvanceFromTable_eq (table : JointQuietLabel → Fin 16 → Fin 16 → Nat)
    (agrees : ∀ label block digit, table label block digit = jointNibbleMask label block digit)
    (state : Nat) (label : JointQuietLabel) :
    jointAdvanceFromTable table state label = jointPackedAdvance state label := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  simp only [jointAdvanceFromTable,jointPackedAdvance,windowPackedAdvance,selectMaskUnion_bit,agrees,jointNibbleMask,
    mem_finRange,true_and,jointNibbleDigit_bit,Nat.testBit_two_pow_sub_one]
  constructor
  · rintro ⟨block,_,bit,hits,on⟩
    exact ⟨jointNibbleSource block bit,hits,on⟩
  · rintro ⟨source,hit,on⟩
    let block : Fin 16 := ⟨source.val/4, by have h := source.isLt; omega⟩
    let bit : Fin 4 := ⟨source.val%4, Nat.mod_lt _ (by decide)⟩
    have same : jointNibbleSource block bit = source := by
      apply Fin.ext
      change 4*(source.val/4) + source.val%4 = source.val
      omega
    exact ⟨block,decide_eq_true block.isLt,bit,by rwa [same],by rwa [same]⟩

end CVLab

namespace CVLab

/-- The indexing of a numerical certificate is independent of the chunking used to store it. -/
def packedCell (bits width : Nat) (data : Nat → Nat) (i : Nat) : Nat :=
  (data (i/width) >>> (bits*(i%width))) &&& (2^bits-1)

def stepPoolCheck (advance : Nat → JointQuietLabel → Nat) (before after : JointPoolLayer)
    (next : Nat → Nat) (i : Nat) : Bool :=
  (List.finRange 4).all fun letter =>
    let j := next (4*i+letter.val)
    let required := after.pool j
    (j < after.size) && (required &&& advance (before.pool i) letter == required)

abbrev CheckRange (check : Nat → Bool) (start length : Nat) : Prop :=
  ∀ i < length, check (start+i) = true

theorem checkRange_of_bool {check : Nat → Bool} {start length : Nat}
    (checked : ((List.range length).all fun i => check (start+i)) = true) : CheckRange check start length :=
  fun i inside => List.all_eq_true.mp checked i (List.mem_range.mpr inside)

theorem checkRange_join {check : Nat → Bool} {start a b : Nat}
    (first : CheckRange check start a) (second : CheckRange check (start+a) b) :
    CheckRange check start (a+b) := by
  intro i bound
  by_cases early : i < a
  · exact first i early
  · have later := second (i-a) (by omega)
    rwa [show start+a+(i-a) = start+i by omega] at later

theorem stepPoolCheck_sound (advance : Nat → JointQuietLabel → Nat)
    (agrees : ∀ state label, advance state label = jointPackedAdvance state label)
    (before after : JointPoolLayer) (next : Nat → Nat)
    (checked : CheckRange (stepPoolCheck advance before after next) 0 before.size) : before.Follows after := by
  intro i inside label
  have ver := checked i inside
  rw [Nat.zero_add] at ver
  have result := List.all_eq_true.mp ver label (mem_finRange label)
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq, agrees] at result
  exact ⟨_,result.1,fun p => maskSubset_bits result.2 (jointPairIndex p).val⟩

theorem JointPoolLayer.covers_prefixes (layer : Nat → JointPoolLayer) (depth : Nat)
    (initial : (layer 0).Covers jointPoolFull)
    (closure : ∀ n < depth, (layer n).Follows (layer (n+1))) :
    ∀ word : List JointQuietLabel, word.length = depth →
      (layer depth).Covers (jointPackedRun jointPoolFull word) := by
  induction depth with
  | zero =>
    intro word length
    simp only [List.length_eq_zero_iff.mp length]
    exact initial
  | succ depth ih =>
    intro word length
    have nonempty : word ≠ [] := by rintro rfl; simp at length
    have ends := List.dropLast_concat_getLast nonempty
    have shorter : word.dropLast.length = depth := by
      simp [length]
    have covered := ih (fun n h => closure n (Nat.lt_succ_of_lt h)) word.dropLast shorter
    have next := JointPoolLayer.follow_covers (closure depth (Nat.lt_succ_self _)) _ covered (word.getLast nonempty)
    have together : (layer (depth+1)).Covers
        (jointPackedRun jointPoolFull (word.dropLast ++ [word.getLast nonempty])) := by
      simpa only [jointPackedRun,windowPackedRun,List.foldl_append,List.foldl_cons,List.foldl_nil] using next
    rwa [ends] at together

end CVLab

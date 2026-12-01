import CVLab.WestProfileContext

open CVLab CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

#guard size 0 7 == 1
#guard size 5 0 == 32
#guard size 12 6 == 79

private def lengthFive : Word 5 := fun i => i.val == 0 || i.val == 4
private def lengthFour : Word 4 := fun i => i.val == 0 || i.val == 3

#guard accepts 2 5 none lengthFive
#guard !(accepts 2 4 none lengthFour)
#guard (List.finRange 5).map (profile (preimage 1 lengthFive)) == [true,false,false,false,true]
#guard (List.finRange 4).map (profile (preimage 1 lengthFour)) == [true,true,true,true]

private def observed : Fin (size 12 6) := ⟨54,by decide +kernel⟩
#guard encodeProfile (codeWitness observed) == observed

example : ¬ (∃ code : Port 12 6 → Fin (2^6), ExactCutCode leftProfile rightRow code) := by
  intro uses
  have h := (exact_code_size 12 6 (2^6)).mp uses
  rw [size_short 12 6 (by decide)] at h
  omega

example : ∃ code : Port 12 6 → Fin (2^7), ExactCutCode leftProfile rightRow code :=
  (exact_code_size 12 6 (2^7)).mpr (by decide +kernel)

example : ¬ (∃ code : Port 12 6 → Fin (2^23), KeepsCompletions life 5 code) := by
  intro uses
  have h := (completion_bits_exact life (.inl rfl) 12 5 23 (by decide)).mp uses
  change 24 ≤ 23 at h
  omega

example : ∃ code : Port 12 6 → Fin (2^24), KeepsCompletions highLife 5 code :=
  (completion_bits_exact highLife (.inr rfl) 12 5 24 (by decide)).mpr (by decide)

section NarrowEasternContext

open CVLab.CausalColumnSeam CVLab.CausalColumnSeam.ExteriorCut

private def westA : Word 5 := fun i => i.val == 0
private def westB : Word 5 := fun i => i.val == 0 || i.val == 1

private def oneColumn (mask : BitVec 5) (i : Fin 5) : Row 1 :=
  if mask.getLsbD i.val then 1 else 0

private def oneRead (high : Bool) (line : Word 5) (rows : Fin 5 → Row 1) : Bool :=
  (evaluate (probeRule high) 2 line rows).get 0

private theorem all_one_column (high : Bool) (mask : BitVec 5) :
    oneRead high westA (oneColumn mask) = oneRead high westB (oneColumn mask) := by
  revert high mask
  decide +kernel

private theorem window_stretch (port : Word 5) : window 2 (stretch port (-2)) 0 = port := by
  funext j
  exact stretch_at port (-2) j

theorem one_column_same_at_two (high : Bool) (rows : Int → Row 1) :
    evolve (probeRule high) 2 (seed (stretch westA (-2)) rows) (2,0) =
      evolve (probeRule high) 2 (seed (stretch westB (-2)) rows) (2,0) := by
  let sampled := window 2 rows 0
  let mask : BitVec 5 := (BitVec.ofBoolListLE (List.ofFn fun i => (sampled i).val.testBit 0)).cast (by simp)
  have reads (i : Fin 5) : mask.getLsbD i.val = (sampled i).val.testBit 0 := by
    simp only [mask,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]
  have takes : oneColumn mask = sampled := by
    funext i
    have fits := (sampled i).isLt
    have small : (sampled i).val = 0 ∨ (sampled i).val = 1 := by omega
    apply Fin.ext
    rw [oneColumn,reads]
    rcases small with zero|one
    · rw [zero] <;> rfl
    · rw [one] <;> rfl
  have same (port : Word 5) :
      evolve (probeRule high) 2 (seed (stretch port (-2)) rows) (2,0) =
        oneRead high port (oneColumn mask) := by
    unfold oneRead
    rw [takes,← window_stretch port]
    exact (evaluate_exact (probeRule high) 2 (stretch port (-2)) rows 0 (0 : Fin 2)).symm
  rw [same,same,all_one_column]

private def twoColumns (y : Int) : Row 2 := if y = -1 then 3 else if y = 1 then 1 else 0

theorem two_columns_split_at_two (high : Bool) :
    evolve (probeRule high) 2 (seed (stretch westA (-2)) twoColumns) (2,0) = true ∧
      evolve (probeRule high) 2 (seed (stretch westB (-2)) twoColumns) (2,0) = false := by
  cases high <;> decide +kernel

#print axioms one_column_same_at_two
#print axioms two_columns_split_at_two

end NarrowEasternContext

#print axioms erosion_image
#print axioms dilate_le_preimage
#print axioms accepts_iff
#print axioms counts_free_short
#print axioms rankWithTable_eq
#print axioms unrank_valid
#print axioms unrank_rank
#print axioms physical_profile_local
#print axioms decoded_local_slot
#print axioms exact_code_size
#print axioms shared_east_distinguishes
#print axioms completion_bits_exact

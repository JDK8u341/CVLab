import CVLab.ShortGapWords
import CVLab.PeriodicErodedInput

namespace CVLab.PeriodicColumns

/-- The existing finite-state gap grammar supplies a deterministic
lookup table. Unused indices decode to an entirely blank word. -/
def gapLaneWord (width rank : Nat) : List Bool :=
  (gapWords .clear width).getD rank []

private def erodedWord (row : Int → Bool) (a : Int) (width : Nat) : List Bool :=
  List.ofFn fun i : Fin width => rowErode row (a+i.val)

private theorem erodedWord_legal (row : Int → Bool) (a : Int) (width : Nat) :
    gapWordCheck .clear (erodedWord row a width) = true := by
  apply (gapWordCheck_iff _ 0).mpr
  let word := erodedWord row a width
  let padded := finiteRowWord word 0 false
  have length : word.length = width := List.length_ofFn
  have active (x : Int) (live : padded x = true) : 0 ≤ x ∧ x < width := by
    by_cases inside : 0 ≤ x ∧ x < width
    · exact inside
    · have blank := finiteRowWord_supported word x (by rw [length]; omega)
      exact False.elim (Bool.noConfusion (blank.symm.trans live))
  have value (x : Int) (lo : 0 ≤ x) (hi : x < width) : padded x = rowErode row (a+x) := by
    simp only [padded,finiteRowWord,if_pos lo,Int.sub_zero,word,erodedWord,List.getElem?_ofFn,
      dif_pos (show x.toNat < width by omega),Option.getD_some,Fin.val_mk,
      Int.toNat_of_nonneg lo]
  intro x living empty
  have bounds := active (x+1) living
  have caseAt (delta : Int) (first : delta = 1 ∨ delta = 2) : padded (x-delta) = false := by
    apply Bool.eq_false_iff.mpr
    intro earlier
    have boundsEarlier := active (x-delta) earlier
    have xEmpty : rowErode row (a+x) = false := (value x (by omega) (by omega)).symm.trans empty
    have right := (value (x+1) bounds.1 bounds.2).symm.trans living
    have left := (value (x-delta) boundsEarlier.1 boundsEarlier.2).symm.trans earlier
    have filled : rowErode row (a+x) = true := by
      rcases first with eq | eq
      · exact erode_fill row (a+x)
          (by simpa only [eq,Int.add_sub_assoc] using left)
          (by simpa only [Int.add_assoc] using right)
      · have atLeft : rowErode row (a+x-1-1) = true := by
          simpa only [eq,show a+(x-2) = a+x-1-1 by omega] using left
        have atRight : rowErode row (a+x-1+2) = true := by
          simpa only [show a+(x+1) = a+x-1+2 by omega] using right
        simpa only [Int.sub_add_cancel] using (erode_fill_two row (a+x-1) atLeft atRight).2
    exact Bool.noConfusion (xEmpty.symm.trans filled)
  exact ⟨caseAt 1 (.inl rfl),caseAt 2 (.inr rfl)⟩

theorem gapLane_sample (row : Int → Bool) (a : Int) (width : Nat) :
    ∃ rank < gapCount .clear width, ∀ i < width,
      (gapLaneWord width rank).getD i false = rowErode row (a+i) := by
  let word := erodedWord row a width
  have member : word ∈ gapWords .clear width :=
    (gapWords_mem _ _ _).mpr ⟨List.length_ofFn,erodedWord_legal row a width⟩
  obtain ⟨rank,fit,eq⟩ := List.mem_iff_getElem.mp member
  refine ⟨rank,by simpa only [gapWords_length] using fit,?_⟩
  intro i inside
  simp only [gapLaneWord,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fit,Option.getD_some,
    eq,word,erodedWord,List.getElem?_ofFn,dif_pos inside,Fin.val_mk]

/-- Pack the same coordinate from each legal word into a bit column. -/
private def gapBitColumn (width i : Nat) : BitVec ((gapWords .clear width).length) :=
  (BitVec.ofBoolListLE ((gapWords .clear width).map fun word => word.getD i false)).cast (List.length_map _)

private theorem gapBitColumn_read (width i j : Nat) :
    (gapBitColumn width i).getLsbD j = (gapLaneWord width j).getD i false := by
  simp only [gapBitColumn,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,gapLaneWord,
    List.getD_eq_getElem?_getD,List.getElem?_map]
  cases (gapWords .clear width)[j]? <;> rfl

/-- One rectangle of rank pairs. Each side can use a distinct block
size, and the selected blocks need not start at rank zero. -/
def gapInputBlock (width bit leftBits rightBits offset : Nat) (left : Bool) :
    BitVec (2^rightBits * 2^leftBits) :=
  let word := gapBitColumn width bit
  if left then repeatLanes (word.extractLsb' offset (2^leftBits)) rightBits
  else tabulateBlocks word.getLsbD offset (2^leftBits) rightBits

theorem gapInputBlock_read (width bit leftBits rightBits offset : Nat) (left : Bool) (lane : Nat)
    (fit : lane < 2^rightBits * 2^leftBits) :
    (gapInputBlock width bit leftBits rightBits offset left).getLsbD lane =
      (gapLaneWord width (offset + if left then lane % 2^leftBits else lane / 2^leftBits)).getD bit false := by
  have positive : 0 < 2^leftBits := Nat.two_pow_pos _
  cases left
  · change (tabulateBlocks (gapBitColumn width bit).getLsbD offset (2^leftBits) rightBits).getLsbD lane = _
    rw [tabulateBlocks_read _ _ _ _ _ positive fit,gapBitColumn_read]
    rfl
  · change (repeatLanes ((gapBitColumn width bit).extractLsb' offset (2^leftBits)) rightBits).getLsbD lane = _
    rw [repeatLanes_read _ _ _ fit]
    simp only [BitVec.getLsbD_extractLsb',decide_eq_true (Nat.mod_lt lane positive),Bool.true_and,
      gapBitColumn_read,if_true]

end CVLab.PeriodicColumns

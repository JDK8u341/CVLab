import CVLab.PeriodicFifthFacts

namespace CVLab.PeriodicColumns

def erodedInputValid (w : BitVec 13) : Bool :=
  (List.range 11).all (fun i => !(w.getLsbD i && !w.getLsbD (i+1) && w.getLsbD (i+2))) &&
  (List.range 10).all (fun i =>
    !(w.getLsbD i && !w.getLsbD (i+1) && !w.getLsbD (i+2) && w.getLsbD (i+3)))

theorem erode_fill_two (row : Int → Bool) (z : Int)
    (left : rowErode row (z-1) = true) (right : rowErode row (z+2) = true) :
    rowErode row z = true ∧ rowErode row (z+1) = true := by
  simp only [rowErode,Bool.and_eq_true] at left right ⊢
  rw [show z+1-1 = z by omega,show z+1+1 = z+2 by omega]
  rw [show z-1+1 = z by omega] at left
  rw [show z+2-1 = z+1 by omega] at right
  exact ⟨⟨⟨left.1.2,left.2⟩,right.1.1⟩,⟨⟨left.2,right.1.1⟩,right.1.2⟩⟩

private def rowDilate (row : Int → Bool) (x : Int) : Bool :=
  (row (x-1) || row x) || row (x+1)

/-- The first erosion has an exact description by its forbidden gaps.
Dilating the signal supplies a deterministic preimage. -/
theorem eroded_range_iff (row : Int → Bool) :
    (∃ seed, rowErode seed = row) ↔
      (∀ x, row (x-1) = true → row (x+1) = true → row x = true) ∧
      (∀ x, row (x-1) = true → row (x+2) = true → row x = true ∧ row (x+1) = true) := by
  constructor
  · rintro ⟨seed,rfl⟩
    exact ⟨erode_fill seed,erode_fill_two seed⟩
  · rintro ⟨single,double⟩
    refine ⟨rowDilate row,funext ?_⟩
    intro x
    cases old : row x
    · apply Bool.eq_false_iff.mpr
      intro alive
      have clear : (rowDilate row (x-1) = true ∧ rowDilate row x = true) ∧
          rowDilate row (x+1) = true := by
        simpa only [rowErode,Bool.and_eq_true] using alive
      obtain ⟨⟨left,middle⟩,right⟩ := clear
      have neighbor : row (x-1) = true ∨ row (x+1) = true := by
        simpa only [rowDilate,old,Bool.or_false,Bool.or_eq_true] using middle
      rcases neighbor with a | b
      · have atRight : row (x+1) = true ∨ row (x+2) = true := by
          simpa only [rowDilate,show x+1-1 = x by omega,show x+1+1 = x+2 by omega,
            old,Bool.false_or,Bool.or_eq_true] using right
        have filled := atRight.elim (single x a) (fun c => (double x a c).1)
        rw [old] at filled
        contradiction
      · have atLeft : row (x-2) = true ∨ row (x-1) = true := by
          simpa only [rowDilate,show x-1+1 = x by omega,show x-1-1 = x-2 by omega,
            old,Bool.or_false,Bool.or_eq_true] using left
        have filled : row x = true := atLeft.elim (fun c => by
          have h := (double (x-1) (by simpa only [show x-1-1 = x-2 by omega] using c)
            (by simpa only [show x-1+2 = x+1 by omega] using b)).2
          simpa only [show x-1+1 = x by omega] using h) (fun c => single x c b)
        rw [old] at filled
        contradiction
    · simp [rowErode,rowDilate,old,show x-1+1 = x by omega,show x+1-1 = x by omega]

theorem eroded_sample_single (row : Int → Bool) (a : Int) (width i : Nat) (room : i+2 < width) :
    let w := sampleWord (rowErode row) a width
    (w.getLsbD i && !(w.getLsbD (i+1)) && w.getLsbD (i+2)) = false := by
  dsimp only
  rw [sampleWord_bit _ _ (⟨i,by omega⟩ : Fin width),sampleWord_bit _ _ (⟨i+1,by omega⟩ : Fin width),
    sampleWord_bit _ _ (⟨i+2,room⟩ : Fin width)]
  simp only [Fin.val_mk,Int.natCast_add]
  cases left : rowErode row (a+i) <;> cases right : rowErode row (a+(i+2 : Int)) <;> simp [left,right]
  have center := erode_fill row (a+i+1)
    (by simpa only [show a+(i : Int)+1-1 = a+i by omega] using left)
    (by simpa only [show a+(i : Int)+1+1 = a+(i+2 : Int) by omega] using right)
  simp [← Int.add_assoc,center]

theorem eroded_sample_double (row : Int → Bool) (a : Int) (width i : Nat) (room : i+3 < width) :
    let w := sampleWord (rowErode row) a width
    (w.getLsbD i && !(w.getLsbD (i+1)) && !(w.getLsbD (i+2)) && w.getLsbD (i+3)) = false := by
  dsimp only
  rw [sampleWord_bit _ _ (⟨i,by omega⟩ : Fin width),sampleWord_bit _ _ (⟨i+1,by omega⟩ : Fin width),
    sampleWord_bit _ _ (⟨i+2,by omega⟩ : Fin width),sampleWord_bit _ _ (⟨i+3,room⟩ : Fin width)]
  simp only [Fin.val_mk,Int.natCast_add]
  cases left : rowErode row (a+i) <;> cases right : rowErode row (a+(i+3 : Int)) <;> simp [left,right]
  have centers := erode_fill_two row (a+i+1)
    (by simpa only [show a+(i : Int)+1-1 = a+i by omega] using left)
    (by simpa only [show a+(i : Int)+1+2 = a+(i+3 : Int) by omega] using right)
  simp [← Int.add_assoc,centers.1]

theorem erodedInput_sample_valid (row : Int → Bool) (a : Int) :
    erodedInputValid (sampleWord (rowErode row) a 13) = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply List.all_eq_true.mpr <;> intro i member
  · have bound := List.mem_range.mp member
    simp only [eroded_sample_single row a 13 i (by omega),Bool.not_false]
  · have bound := List.mem_range.mp member
    simp only [eroded_sample_double row a 13 i (by omega),Bool.not_false]

private def candidates : List (BitVec 13) :=
  ((List.range 8192).map (BitVec.ofNat 13)).filter erodedInputValid

set_option maxRecDepth 30000 in
set_option maxHeartbeats 7000000 in
theorem erodedInput_count : candidates.length = 798 := by
  decide +kernel

def erodedInputAt (i : Nat) : BitVec 13 := candidates.getD i 0

theorem erodedInput_has_index (w : BitVec 13) (valid : erodedInputValid w = true) :
    ∃ i : Nat, i < 798 ∧ erodedInputAt i = w := by
  have member : w ∈ candidates := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_map.mpr ⟨w.toNat,List.mem_range.mpr w.isLt,?_⟩,valid⟩
    simp
  obtain ⟨i,h,entry⟩ := List.mem_iff_getElem.mp member
  refine ⟨i,erodedInput_count ▸ h,?_⟩
  simpa only [erodedInputAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some] using entry

private def joinBlocks (low high : BitVec (2^n*w)) : BitVec (2^(n+1)*w) :=
  (high ++ low).cast (by rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul])

private theorem joinBlocks_read (low high : BitVec (2^n*w)) (i : Nat) :
    (joinBlocks low high).getLsbD i =
      if i < 2^n*w then low.getLsbD i else high.getLsbD (i-2^n*w) := by
  simp only [joinBlocks,BitVec.getLsbD_cast,BitVec.getLsbD_append]

/-- One Boolean per block, so each lookup is shared by every lane in its block. -/
private def tabulateBlocks (f : Nat → Bool) (start w : Nat) : (n : Nat) → BitVec (2^n*w)
  | 0 => if f start then ~~~0 else 0
  | n+1 => joinBlocks (tabulateBlocks f start w n) (tabulateBlocks f (start+2^n) w n)

private theorem tabulateBlocks_read (f : Nat → Bool) (start w n i : Nat) (positive : 0 < w)
    (fits : i < 2^n*w) :
    (tabulateBlocks f start w n).getLsbD i = f (start+i/w) := by
  induction n generalizing start i with
  | zero =>
    have small : i < w := by simpa only [Nat.pow_zero,Nat.one_mul] using fits
    have zero : (0 : BitVec (2^0*w)).getLsbD i = false := BitVec.getLsbD_zero
    rw [Nat.div_eq_of_lt small,Nat.add_zero,tabulateBlocks]
    cases f start <;>
      simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_not,zero,
        decide_eq_true fits,Bool.true_and,Bool.not_false]
  | succ n ih =>
    rw [tabulateBlocks,joinBlocks_read]
    split
    · exact ih start i ‹i < 2^n*w›
    · rename_i large
      have upper : i-2^n*w < 2^n*w := by
        rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul] at fits
        omega
      have form : i-2^n*w + 2^n*w = i := Nat.sub_add_cancel (by omega)
      have div := Nat.add_mul_div_right (i-2^n*w) (2^n) positive
      rw [form] at div
      rw [ih _ _ upper,div]
      congr 1
      ac_rfl

private def repeatLanes (word : BitVec w) : (n : Nat) → BitVec (2^n*w)
  | 0 => word.cast (Nat.one_mul w).symm
  | n+1 =>
    let prior := repeatLanes word n
    joinBlocks prior prior

private theorem repeatLanes_read (word : BitVec w) (n i : Nat) (fits : i < 2^n*w) :
    (repeatLanes word n).getLsbD i = word.getLsbD (i%w) := by
  induction n generalizing i with
  | zero =>
    have small : i < w := by simpa only [Nat.pow_zero,Nat.one_mul] using fits
    simp only [repeatLanes,BitVec.getLsbD_cast,Nat.mod_eq_of_lt small]
  | succ n ih =>
    rw [repeatLanes,joinBlocks_read]
    split
    · exact ih i ‹i < 2^n*w›
    · rename_i large
      have upper : i-2^n*w < 2^n*w := by
        rw [Nat.pow_succ,Nat.mul_comm (2^n) 2,Nat.mul_assoc,Nat.two_mul] at fits
        omega
      have form : i-2^n*w + 2^n*w = i := Nat.sub_add_cancel (by omega)
      have rem : (i-2^n*w + 2^n*w)%w = (i-2^n*w)%w := Nat.add_mul_mod_self_right ..
      rw [form] at rem
      rw [ih _ upper,rem]

private def erodedColumn (i : Nat) : BitVec 1024 :=
  (BitVec.ofBoolListLE (candidates.map (fun w => w.getLsbD i))).setWidth 1024

private theorem erodedColumn_read (i j : Nat) (fits : j < 1024) :
    (erodedColumn i).getLsbD j = (erodedInputAt j).getLsbD i := by
  simp only [erodedColumn,BitVec.getLsbD_setWidth,decide_eq_true fits,Bool.true_and,
    BitVec.getLsb_ofBoolListLE,erodedInputAt,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases candidates[j]?
  · have zero : (0 : BitVec 13).getLsbD i = false := BitVec.getLsbD_zero
    exact zero.symm
  · rfl

/-- The index pair is arranged as 1024 blocks of 512 lanes. The two
tables select a lower or upper half of the left index. -/
def erodedInputLanes (upper : Bool) (left : Bool) (i : Nat) : BitVec (2^19) :=
  let column := erodedColumn i
  if left then repeatLanes (column.extractLsb' (if upper then 512 else 0) 512) 10
  else tabulateBlocks column.getLsbD 0 512 10

theorem erodedInputLanes_read (upper left : Bool) (i j : Nat) (fits : j < 2^19) :
    (erodedInputLanes upper left i).getLsbD j =
      (erodedInputAt (if left then (if upper then 512 else 0)+j%512 else j/512)).getLsbD i := by
  cases left
  · have divBound : j/512 < 1024 := by omega
    have read := tabulateBlocks_read (erodedColumn i).getLsbD 0 512 10 j (by decide) fits
    rw [Nat.zero_add,erodedColumn_read i _ divBound] at read
    exact read
  · let a := if upper then 512 else 0
    let word := (erodedColumn i).extractLsb' a 512
    change (repeatLanes word 10).getLsbD j = (erodedInputAt (a+j%512)).getLsbD i
    rw [repeatLanes_read word 10 j fits]
    have inside : j%512 < 512 := Nat.mod_lt j (by decide)
    have bound : a+j%512 < 1024 := by dsimp [a]; split <;> omega
    simp only [word,BitVec.getLsbD_extractLsb',decide_eq_true inside,Bool.true_and,
      erodedColumn_read i _ bound]

end CVLab.PeriodicColumns

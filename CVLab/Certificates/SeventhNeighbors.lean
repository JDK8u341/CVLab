import CVLab.PeriodicPackedSixth

namespace CVLab.PeriodicColumns

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000
set_option Elab.async false

private theorem life_checked : seventhRightLifeBlock = 0 := by decide +kernel

theorem seventh_right_at_eleven_check (l : BitVec 8) (r : BitVec 10) :
    (checkSeventhGap false 10 8 10 rfl l r).seventh = false :=
  seventh_right_at_eleven_of_block life_checked l r

/- A single 2^22-lane HighLife term exceeds the memory of small builders.
   Split off the high three bits of r. Each bank still checks every setting
   of the other 19 bits by kernel reduction. -/
namespace NeighborBank

open PlanarRaster (packedLifeLike packedLifeLike_bit)
open UniformRows.PackedParity (inputWord inputWord_bit)

private abbrev Layer := BitVec (2^19)

private structure Column where
  low : PackedSixth (2^19)
  top : Layer

private def read (i : Nat) (c : Column) : SeventhColumn :=
  ⟨c.low.read i,c.top.getLsbD i⟩

private def next (l m r : Column) : Column :=
  ⟨PackedSixth.next true l.low m.low r.low,
   packedLifeLike true m.low.sixth
      [l.low.fifth,m.low.fifth,r.low.fifth,l.low.sixth,r.low.sixth,l.top,m.top,r.top]⟩

private theorem sum_bits (bs : List Bool) : bs.countP id = (bs.map bit).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [List.countP_cons,bit,ih,Nat.add_comm]

private theorem commute (i : Nat) (bound : i < 2^19) (l m r : Column) :
    read i (next l m r) =
      SeventhColumn.next (planarRule true) (read i l) (read i m) (read i r) := by
  simp only [next,read,SeventhColumn.next,PackedSixth.next_read true i bound]
  have exactBit (center : Layer) (ns : List Layer) (short : ns.length ≤ 8) :=
    packedLifeLike_bit true center ns short i bound
  simp (disch := (simp only [List.length_cons,List.length_nil]; decide)) only
    [exactBit,PackedSixth.read,planarRule,List.map_cons,List.map_nil,sum_bits,List.sum_cons,
     List.sum_nil,Nat.add_zero,Nat.add_assoc]

private def variableWord (bank slot : Nat) : Layer :=
  if slot < 19 then BitVec.ofNat _ (inputWord 19 slot)
  else if bank.testBit (slot-19) then ~~~0 else 0

private def low (x : BitVec 22) : Nat := x.toNat % 2^19
private def high (x : BitVec 22) : Nat := x.toNat >>> 19
private theorem low_lt (x : BitVec 22) : low x < 2^19 :=
  Nat.mod_lt _ (by decide)

private theorem high_lt (x : BitVec 22) : high x < 8 := by
  rw [high,Nat.shiftRight_eq_div_pow]
  have h : x.toNat < 4194304 := x.isLt
  omega

private theorem variableBit (x : BitVec 22) (slot : Nat) :
    (variableWord (high x) slot).getLsbD (low x) = x.getLsbD slot := by
  have fit := low_lt x
  unfold variableWord
  by_cases small : slot < 19
  · simp only [if_pos small,BitVec.getLsbD_ofNat,decide_eq_true fit,Bool.true_and,
      inputWord_bit 19 slot (low x) small fit]
    simp only [low,Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,BitVec.testBit_toNat]
  · have h : (high x).testBit (slot-19) = x.getLsbD slot := by
      rw [high,Nat.testBit_shiftRight,show 19+(slot-19) = slot by omega,BitVec.testBit_toNat]
    rw [if_neg small,h]
    have zero : (0 : Layer).getLsbD (low x) = false := BitVec.getLsbD_zero
    cases x.getLsbD slot <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_not,
      zero,decide_eq_true fit,Bool.not_false,Bool.true_and]

private def seed (bank : Nat) : Vector Column 25 :=
  Vector.ofFn fun i =>
    let b : Layer := if i.val < 10 then variableWord bank i.val
      else if 13 ≤ i.val then variableWord bank (i.val-3)
      else 0
    ⟨⟨b,b,b,0,0,0⟩,0⟩

private theorem seed_exact (l : BitVec 10) (r : BitVec 12) :
    (seed (high (r ++ l))).map (read (low (r ++ l))) = erodedGapSeventh l r := by
  have zero : (0 : Layer).getLsbD (low (r ++ l)) = false := BitVec.getLsbD_zero
  apply Vector.ext
  intro i within
  simp only [seed,erodedGapSeventh,erodedGapSixth,Vector.getElem_map,Vector.getElem_ofFn,
    read,PackedSixth.read,SixthColumn.eroded,FifthColumn.eroded,zero]
  by_cases left : i < 10
  · simp only [if_pos left,variableBit,BitVec.getLsbD_append]
  · by_cases right : 13 ≤ i
    · simp only [if_neg left,if_pos right,variableBit,BitVec.getLsbD_append,
        if_neg (show ¬ i-3 < 10 by omega),show i-3-10 = i-(10+3) by omega]
    · simp only [if_neg left,if_neg right,zero]

private def block (bank : Nat) : Layer :=
  (runColumnCone next 12 (seed bank)).top

private theorem exactAt (l : BitVec 10) (r : BitVec 12) :
    (block (high (r ++ l))).getLsbD (low (r ++ l)) =
      (checkSeventhGap true 12 10 12 rfl l r).seventh := by
  have h := runColumnCone_map next (SeventhColumn.next (planarRule true))
    (read (low (r ++ l))) (commute _ (low_lt (r ++ l))) 12 (seed (high (r ++ l)))
  have a := congrArg (runColumnCone (SeventhColumn.next (planarRule true)) 12) (seed_exact l r)
  unfold checkSeventhGap
  rw [Vector.cast_rfl]
  exact congrArg SeventhColumn.seventh (h.trans a)

private theorem bank0 : block 0 = 0 := by decide +kernel
private theorem bank1 : block 1 = 0 := by decide +kernel
private theorem bank2 : block 2 = 0 := by decide +kernel
private theorem bank3 : block 3 = 0 := by decide +kernel
private theorem bank4 : block 4 = 0 := by decide +kernel
private theorem bank5 : block 5 = 0 := by decide +kernel
private theorem bank6 : block 6 = 0 := by decide +kernel
private theorem bank7 : block 7 = 0 := by decide +kernel

private theorem checked (k : Nat) (small : k < 8) : block k = 0 := by
  have split : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact bank0
  · exact bank1
  · exact bank2
  · exact bank3
  · exact bank4
  · exact bank5
  · exact bank6
  · exact bank7

end NeighborBank

open NeighborBank in
theorem seventh_right_at_thirteen_check (l : BitVec 10) (r : BitVec 12) :
    (checkSeventhGap true 12 10 12 rfl l r).seventh = false := by
  have h := congrArg (fun v : Layer => v.getLsbD (low (r ++ l)))
    (checked _ (high_lt (r ++ l)))
  exact (exactAt l r).symm.trans (h.trans BitVec.getLsbD_zero)

end CVLab.PeriodicColumns

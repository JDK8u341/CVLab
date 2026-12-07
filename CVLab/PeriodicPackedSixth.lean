import CVLab.PeriodicSixthBand
import CVLab.PackedPlanarReplay
import CVLab.PackedRowParity

namespace CVLab.PeriodicColumns

open PlanarRaster (packedLifeLike packedLifeLike_bit)
open UniformRows.PackedParity (inputWord inputWord_bit)

private structure PackedSixth (w : Nat) where
  front : BitVec w
  second : BitVec w
  third : BitVec w
  fourth : BitVec w
  fifth : BitVec w
  sixth : BitVec w

private def PackedSixth.read (i : Nat) (column : PackedSixth w) : SixthColumn :=
  ⟨⟨column.front.getLsbD i,column.second.getLsbD i,column.third.getLsbD i,
    column.fourth.getLsbD i,column.fifth.getLsbD i⟩,column.sixth.getLsbD i⟩

def SixthColumn.eroded (b : Bool) : SixthColumn := ⟨FifthColumn.eroded b,false⟩

private def PackedSixth.eroded (b : BitVec w) : PackedSixth w := ⟨b,b,b,0,0,0⟩

private def PackedSixth.next (high : Bool) (l m r : PackedSixth w) : PackedSixth w :=
  ⟨l.front &&& m.front &&& r.front,
    packedLifeLike false m.front [l.front,r.front,l.second,m.second,r.second],
    packedLifeLike high m.second [l.front,m.front,r.front,l.second,r.second,l.third,m.third,r.third],
    packedLifeLike high m.third [l.second,m.second,r.second,l.third,r.third,l.fourth,m.fourth,r.fourth],
    packedLifeLike high m.fourth [l.third,m.third,r.third,l.fourth,r.fourth,l.fifth,m.fifth,r.fifth],
    packedLifeLike high m.fifth [l.fourth,m.fourth,r.fourth,l.fifth,r.fifth,l.sixth,m.sixth,r.sixth]⟩

private theorem countP_bits (bs : List Bool) : bs.countP id = (bs.map bit).sum := by
  induction bs with
  | nil => rfl
  | cons b rest ih => cases b <;> simp [List.countP_cons,bit,ih,Nat.add_comm]

private theorem PackedSixth.next_read (high : Bool) (i : Nat) (bound : i < w) (l m r : PackedSixth w) :
    PackedSixth.read i (PackedSixth.next high l m r) =
      SixthColumn.next (planarRule high) (PackedSixth.read i l) (PackedSixth.read i m)
        (PackedSixth.read i r) := by
  simp only [PackedSixth.next,PackedSixth.read,SixthColumn.next,FifthColumn.next,BitVec.getLsbD_and]
  have read (flag : Bool) (center : BitVec w) (neighbors : List (BitVec w)) (short : neighbors.length ≤ 8) :=
    packedLifeLike_bit flag center neighbors short i bound
  simp (disch := (simp only [List.length_cons,List.length_nil]; decide)) only
    [read,planarRule,List.map_cons,List.map_nil,
    countP_bits,List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc,if_false,Bool.false_eq_true]

private def gapSlot (l r : Nat) (i : Fin (l+3+r)) : Option (Fin (l+r)) :=
  if before : i.val < l then some ⟨i.val,by omega⟩
  else if after : l+3 ≤ i.val then some ⟨i.val-3,by have := i.isLt; omega⟩
  else none

def erodedGapSixth (left : BitVec l) (right : BitVec r) : Vector SixthColumn (l+3+r) :=
  Vector.ofFn fun i => SixthColumn.eroded
    (if i.val < l then left.getLsbD i.val
      else if l+3 ≤ i.val then right.getLsbD (i.val-(l+3))
      else false)

private def packedGapColumns (l r : Nat) : Vector (PackedSixth (2^(l+r))) (l+3+r) :=
  Vector.ofFn fun i => PackedSixth.eroded
    ((gapSlot l r i).elim 0 (fun slot => BitVec.ofNat _ (inputWord (l+r) slot.val)))

private theorem packedGapColumns_at (left : BitVec l) (right : BitVec r) :
    (packedGapColumns l r).map (PackedSixth.read ((right ++ left).toNat)) =
      erodedGapSixth left right := by
  let sample := right ++ left
  have corner : sample.toNat < 2^(l+r) := by simpa only [Nat.add_comm] using sample.isLt
  have bitOfInput (slot : Nat) (valid : slot < l+r) :
      (BitVec.ofNat (2^(l+r)) (inputWord (l+r) slot)).getLsbD (right ++ left).toNat =
        (right ++ left).getLsbD slot := by
    change (BitVec.ofNat (2^(l+r)) (inputWord (l+r) slot)).getLsbD sample.toNat = sample.getLsbD slot
    simp only [BitVec.getLsbD_ofNat,decide_eq_true corner,Bool.true_and,
      inputWord_bit _ _ _ valid corner,BitVec.testBit_toNat]
  have zero : (0 : BitVec (2^(l+r))).getLsbD (right ++ left).toNat = false :=
    BitVec.getLsbD_zero
  apply Vector.ext
  intro j fits
  simp only [packedGapColumns,erodedGapSixth,Vector.getElem_map,Vector.getElem_ofFn,gapSlot]
  by_cases before : j < l
  · simp only [dif_pos before,if_pos before,Fin.val_mk,Option.elim,PackedSixth.read,PackedSixth.eroded,
      SixthColumn.eroded,FifthColumn.eroded]
    rw [bitOfInput j (by omega)]
    simp only [BitVec.getLsbD_append,if_pos before,zero]
  · by_cases after : l+3 ≤ j
    · simp only [dif_neg before,dif_pos after,if_neg before,if_pos after,Fin.val_mk,Option.elim,
        PackedSixth.read,PackedSixth.eroded,SixthColumn.eroded,FifthColumn.eroded]
      rw [bitOfInput (j-3) (by omega)]
      simp only [BitVec.getLsbD_append,if_neg (show ¬ j-3 < l by omega),
        show j-3-l = j-(l+3) by omega,zero]
    · simp only [dif_neg before,dif_neg after,if_neg before,if_neg after,Option.elim,
        PackedSixth.read,PackedSixth.eroded,SixthColumn.eroded,FifthColumn.eroded,zero]

private def gapAtThird (high : Bool) : BitVec (2^6) :=
  (runColumnCone (PackedSixth.next high) 4 (packedGapColumns 1 5)).third

private def gapAtFifth (high : Bool) : BitVec (2^10) :=
  (runColumnCone (PackedSixth.next high) 6 (packedGapColumns 4 6)).fifth

private theorem gapAtThird_zero (high : Bool) : gapAtThird high = 0 := by
  cases high <;> decide +kernel

private theorem gapAtFifth_zero (high : Bool) : gapAtFifth high = 0 := by
  cases high <;> decide +kernel

private theorem lanes_match (high : Bool) (time l r : Nat) (shape : l+3+r = 2*time+1)
    (left : BitVec l) (right : BitVec r) :
    PackedSixth.read (right ++ left).toNat
      (runColumnCone (PackedSixth.next high) time ((packedGapColumns l r).cast shape)) =
      runColumnCone (SixthColumn.next (planarRule high)) time ((erodedGapSixth left right).cast shape) := by
  have fit : (right ++ left).toNat < 2^(l+r) :=
    by simpa only [Nat.add_comm] using (right ++ left).isLt
  rw [runColumnCone_map _ _ _ (PackedSixth.next_read high _ fit)]
  congr 1
  apply Vector.ext
  intro i fits
  simp only [Vector.getElem_cast,Vector.getElem_map]
  have same := packedGapColumns_at left right
  have cell := congrArg (fun v : Vector SixthColumn (l+3+r) => v[i]'(by omega)) same
  simpa only [Vector.getElem_map] using cell

theorem gap_at_five_third_zero (high : Bool) (left : BitVec 1) (right : BitVec 5) :
    (runColumnCone (SixthColumn.next (planarRule high)) 4
      (erodedGapSixth (l := 1) (r := 5) left right)).outer.third = false := by
  have result := congrArg (fun c : SixthColumn => c.outer.third) (lanes_match high 4 1 5 rfl left right)
  change (gapAtThird high).getLsbD (right ++ left).toNat = _ at result
  rw [gapAtThird_zero] at result
  exact result.symm.trans BitVec.getLsbD_zero

theorem gap_at_seven_fifth_zero (high : Bool) (left : BitVec 4) (right : BitVec 6) :
    (runColumnCone (SixthColumn.next (planarRule high)) 6
      (erodedGapSixth (l := 4) (r := 6) left right)).outer.fifth = false := by
  have result := congrArg (fun c : SixthColumn => c.outer.fifth) (lanes_match high 6 4 6 rfl left right)
  change (gapAtFifth high).getLsbD (right ++ left).toNat = _ at result
  rw [gapAtFifth_zero] at result
  exact result.symm.trans BitVec.getLsbD_zero

private def gapAtNineLife : BitVec (2^14) :=
  (runColumnCone (PackedSixth.next false) 8 (packedGapColumns 7 7)).sixth

private theorem gapAtNineLife_zero : gapAtNineLife = 0 := by decide +kernel

theorem sixth_at_nine_life_check (left right : BitVec 7) :
    (runColumnCone (SixthColumn.next (planarRule false)) 8
      (erodedGapSixth (l := 7) (r := 7) left right)).sixth = false := by
  have result := congrArg SixthColumn.sixth (lanes_match false 8 7 7 rfl left right)
  change gapAtNineLife.getLsbD (right ++ left).toNat = _ at result
  rw [gapAtNineLife_zero] at result
  exact result.symm.trans BitVec.getLsbD_zero

private def gapAfterTen (high : Bool) : BitVec (2^16) :=
  (runColumnCone (PackedSixth.next high) 9 (packedGapColumns 8 8)).sixth

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem gapAfterTen_zero (high : Bool) : gapAfterTen high = 0 := by
  cases high <;> decide +kernel

theorem sixth_at_ten_check (high : Bool) (left right : BitVec 8) :
    (runColumnCone (SixthColumn.next (planarRule high)) 9
      (erodedGapSixth (l := 8) (r := 8) left right)).sixth = false := by
  have fits := (right ++ left).isLt
  have lanes := runColumnCone_map (PackedSixth.next high) (SixthColumn.next (planarRule high))
    (PackedSixth.read (right ++ left).toNat) (PackedSixth.next_read high _ fits) 9 (packedGapColumns 8 8)
  rw [packedGapColumns_at left right] at lanes
  have result := congrArg SixthColumn.sixth lanes
  change (gapAfterTen high).getLsbD (right ++ left).toNat = _ at result
  rw [gapAfterTen_zero] at result
  exact result.symm.trans BitVec.getLsbD_zero

/-- A fixed 30-column window with a dead guard at index nine and
arbitrary bits on its outside. Mirroring also checks the right guard. -/
def sixthEdgeSeed (right : Bool) (word : BitVec 9) (i : Fin 30) : Bool :=
  let d := if right then 29-i.val else i.val
  if d < 9 then word.getLsbD d else decide (10 ≤ d)

private def PackedSixth.seed (b : BitVec w) : PackedSixth w := ⟨b,0,0,0,0,0⟩

private theorem PackedSixth.seed_read (i : Nat) (b : BitVec w) :
    PackedSixth.read i (PackedSixth.seed b) = ⟨FifthColumn.seed (b.getLsbD i),false⟩ := by
  have zero : (0 : BitVec w).getLsbD i = false := BitVec.getLsbD_zero
  simp only [PackedSixth.seed,PackedSixth.read,FifthColumn.seed,zero]

private def packedEdge (right : Bool) : Vector (PackedSixth (2^9)) 30 :=
  Vector.ofFn fun i =>
    let d := if right then 29-i.val else i.val
    PackedSixth.seed (if d < 9 then BitVec.ofNat _ (inputWord 9 d) else if 10 ≤ d then ~~~0 else 0)

private def PackedSixth.broadcast (column : SixthColumn) : PackedSixth w :=
  let asWord (b : Bool) : BitVec w := if b then ~~~0 else 0
  ⟨asWord column.outer.front,asWord column.outer.second,asWord column.outer.third,
    asWord column.outer.fourth,asWord column.outer.fifth,asWord column.sixth⟩

private theorem broadcast_read (column : SixthColumn) (i : Nat) (fits : i < w) :
    PackedSixth.read i (PackedSixth.broadcast (w := w) column) = column := by
  have zero : (0 : BitVec w).getLsbD i = false := BitVec.getLsbD_zero
  have reads (b : Bool) : ((if b then ~~~0 else 0) : BitVec w).getLsbD i = b := by
    cases b <;> simp only [if_false,if_true,Bool.false_eq_true,BitVec.getLsbD_not,zero,
      Bool.not_false,decide_eq_true fits,Bool.and_true]
  obtain ⟨⟨a,b,c,d,e⟩,f⟩ := column
  simp only [PackedSixth.broadcast,PackedSixth.read,reads]

private instance : DecidableEq (PackedSixth w) := fun a b =>
  if all : a.front = b.front ∧ a.second = b.second ∧ a.third = b.third ∧
    a.fourth = b.fourth ∧ a.fifth = b.fifth ∧ a.sixth = b.sixth then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (fun h => all (by cases h; simp))

private def packedEdgeAfterTen (high right : Bool) : Vector (PackedSixth (2^9)) 10 :=
  runColumnWindow (PackedSixth.next high) 10 10 (packedEdge right)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem packedEdge_constant (high right : Bool) :
    packedEdgeAfterTen high right =
      (packedEdgeAfterTen high right).map (fun c => PackedSixth.broadcast (c.read 0)) := by
  cases high <;> cases right <;> decide +kernel

private theorem packedEdge_sample (right : Bool) (word : BitVec 9) :
    (packedEdge right).map (PackedSixth.read word.toNat) =
      Vector.ofFn (fun i => ⟨FifthColumn.seed (sixthEdgeSeed right word i),false⟩) := by
  apply Vector.ext
  intro i fits
  simp only [Vector.getElem_map,Vector.getElem_ofFn,packedEdge,PackedSixth.seed_read,sixthEdgeSeed,Fin.val_mk]
  let d := if right then 29-i else i
  have inside := word.isLt
  have zero : (0 : BitVec (2^9)).getLsbD word.toNat = false := BitVec.getLsbD_zero
  by_cases unknown : d < 9
  · have eq : (BitVec.ofNat (2^9) (inputWord 9 d)).getLsbD word.toNat = word.getLsbD d := by
      simp only [BitVec.getLsbD_ofNat,decide_eq_true inside,Bool.true_and,
        inputWord_bit _ _ _ unknown inside,BitVec.testBit_toNat]
    change (⟨FifthColumn.seed ((if d < 9 then BitVec.ofNat _ (inputWord 9 d)
      else if 10 ≤ d then ~~~(0 : BitVec (2^9)) else 0).getLsbD word.toNat),false⟩ : SixthColumn) =
      ⟨FifthColumn.seed (if d < 9 then word.getLsbD d else decide (10 ≤ d)),false⟩
    rw [if_pos unknown,if_pos unknown,eq]
  · change (⟨FifthColumn.seed ((if d < 9 then BitVec.ofNat _ (inputWord 9 d)
      else if 10 ≤ d then ~~~(0 : BitVec (2^9)) else 0).getLsbD word.toNat),false⟩ : SixthColumn) =
      ⟨FifthColumn.seed (if d < 9 then word.getLsbD d else decide (10 ≤ d)),false⟩
    by_cases live : 10 ≤ d
    · simp only [if_neg unknown,if_pos live,decide_eq_true live,zero,BitVec.getLsbD_not,
        decide_eq_true inside,Bool.not_false,Bool.true_and]
    · simp only [if_neg unknown,if_neg live,decide_eq_false live,zero]

private def sixthEdgeAfterTen (high right : Bool) (word : BitVec 9) : Vector SixthColumn 10 :=
  runColumnWindow (SixthColumn.next (planarRule high)) 10 10
    (Vector.ofFn fun i => ⟨FifthColumn.seed (sixthEdgeSeed right word i),false⟩)

private theorem packedEdgeAfterTen_at (high right : Bool) (word : BitVec 9) :
    (packedEdgeAfterTen high right).map (PackedSixth.read word.toNat) =
      sixthEdgeAfterTen high right word := by
  unfold packedEdgeAfterTen sixthEdgeAfterTen
  rw [runColumnWindow_map _ _ _ (PackedSixth.next_read high _ word.isLt), packedEdge_sample]

theorem sixthEdgeAfterTen_exact (high right : Bool) (word : BitVec 9) :
    runColumnWindow (SixthColumn.next (planarRule high)) 10 10
        (Vector.ofFn fun i => ⟨FifthColumn.seed (sixthEdgeSeed right word i),false⟩) =
      runColumnWindow (SixthColumn.next (planarRule high)) 10 10
        (Vector.ofFn fun i => ⟨FifthColumn.seed (sixthEdgeSeed right 0 i),false⟩) := by
  change sixthEdgeAfterTen high right word = sixthEdgeAfterTen high right 0
  rw [← packedEdgeAfterTen_at,← packedEdgeAfterTen_at]
  apply Vector.ext
  intro j fits
  simp only [Vector.getElem_map]
  have constant (i : Nat) (inside : i < 2^9) :
      ((packedEdgeAfterTen high right)[j]).read i = ((packedEdgeAfterTen high right)[j]).read 0 := by
    let col := (packedEdgeAfterTen high right)[j]
    have eq : col = PackedSixth.broadcast (col.read 0) := by
      have equality := congrArg (fun v : Vector (PackedSixth (2^9)) 10 => v[j]) (packedEdge_constant high right)
      simpa only [Vector.getElem_map] using equality
    exact (congrArg (PackedSixth.read i) eq).trans (broadcast_read _ _ inside)
  exact constant word.toNat word.isLt

end CVLab.PeriodicColumns

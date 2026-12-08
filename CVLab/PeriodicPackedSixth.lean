import CVLab.PeriodicEighthBand
import CVLab.PeriodicErodedInput
import CVLab.PackedPlanarReplay
import CVLab.PackedRowParity

namespace CVLab.PeriodicColumns

open PlanarRaster (packedLifeLike packedLifeLike_bit)
open UniformRows.PackedParity (inputWord inputWord_bit)

/-- The six moving-line bits stored in parallel at each lane. -/
structure PackedSixth (w : Nat) where
  front : BitVec w
  second : BitVec w
  third : BitVec w
  fourth : BitVec w
  fifth : BitVec w
  sixth : BitVec w

def PackedSixth.read (i : Nat) (column : PackedSixth w) : SixthColumn :=
  ⟨⟨column.front.getLsbD i,column.second.getLsbD i,column.third.getLsbD i,
    column.fourth.getLsbD i,column.fifth.getLsbD i⟩,column.sixth.getLsbD i⟩

def SixthColumn.eroded (b : Bool) : SixthColumn := ⟨FifthColumn.eroded b,false⟩

private def PackedSixth.eroded (b : BitVec w) : PackedSixth w := ⟨b,b,b,0,0,0⟩

def PackedSixth.next (high : Bool) (l m r : PackedSixth w) : PackedSixth w :=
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

theorem PackedSixth.next_read (high : Bool) (i : Nat) (bound : i < w) (l m r : PackedSixth w) :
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

/-- A seed window for the first or last `clock` columns of a live run.
The one guard is fixed at zero and the outside word supplies the rest. -/
def runEdgeSeed (clock : Nat) (right : Bool) (word : BitVec (clock-1)) (i : Fin (clock+2*clock)) : Bool :=
  let d := if right then 3*clock-1-i.val else i.val
  if d < clock-1 then word.getLsbD d else decide (clock ≤ d)

def sixthEdgeSeed := runEdgeSeed 10

private def PackedSixth.seed (b : BitVec w) : PackedSixth w := ⟨b,0,0,0,0,0⟩

private theorem PackedSixth.seed_read (i : Nat) (b : BitVec w) :
    PackedSixth.read i (PackedSixth.seed b) = ⟨FifthColumn.seed (b.getLsbD i),false⟩ := by
  have zero : (0 : BitVec w).getLsbD i = false := BitVec.getLsbD_zero
  simp only [PackedSixth.seed,PackedSixth.read,FifthColumn.seed,zero]

private def packedEdge (clock : Nat) (right : Bool) :
    Vector (PackedSixth (2^(clock-1))) (clock+2*clock) :=
  Vector.ofFn fun i =>
    let d := if right then 3*clock-1-i.val else i.val
    PackedSixth.seed (if d < clock-1 then BitVec.ofNat _ (inputWord (clock-1) d)
      else if clock ≤ d then ~~~0 else 0)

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
  runColumnWindow (PackedSixth.next high) 10 10 (packedEdge 10 right)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem packedEdge_constant (high right : Bool) :
    packedEdgeAfterTen high right =
      (packedEdgeAfterTen high right).map (fun c => PackedSixth.broadcast (c.read 0)) := by
  cases high <;> cases right <;> decide +kernel

private theorem packedEdge_sample (clock : Nat) (right : Bool) (word : BitVec (clock-1)) :
    (packedEdge clock right).map (PackedSixth.read word.toNat) =
      Vector.ofFn (fun i => ⟨FifthColumn.seed (runEdgeSeed clock right word i),false⟩) := by
  apply Vector.ext
  intro i fits
  simp only [Vector.getElem_map,Vector.getElem_ofFn,packedEdge,PackedSixth.seed_read,runEdgeSeed,Fin.val_mk]
  let d := if right then 3*clock-1-i else i
  have inside := word.isLt
  have zero : (0 : BitVec (2^(clock-1))).getLsbD word.toNat = false := BitVec.getLsbD_zero
  by_cases unknown : d < clock-1
  · have eq : (BitVec.ofNat (2^(clock-1)) (inputWord (clock-1) d)).getLsbD word.toNat = word.getLsbD d := by
      simp only [BitVec.getLsbD_ofNat,decide_eq_true inside,Bool.true_and,
        inputWord_bit _ _ _ unknown inside,BitVec.testBit_toNat]
    change (⟨FifthColumn.seed ((if d < clock-1 then BitVec.ofNat _ (inputWord (clock-1) d)
      else if clock ≤ d then ~~~(0 : BitVec (2^(clock-1))) else 0).getLsbD word.toNat),false⟩ : SixthColumn) =
      ⟨FifthColumn.seed (if d < clock-1 then word.getLsbD d else decide (clock ≤ d)),false⟩
    rw [if_pos unknown,if_pos unknown,eq]
  · change (⟨FifthColumn.seed ((if d < clock-1 then BitVec.ofNat _ (inputWord (clock-1) d)
      else if clock ≤ d then ~~~(0 : BitVec (2^(clock-1))) else 0).getLsbD word.toNat),false⟩ : SixthColumn) =
      ⟨FifthColumn.seed (if d < clock-1 then word.getLsbD d else decide (clock ≤ d)),false⟩
    by_cases live : clock ≤ d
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
  rw [runColumnWindow_map _ _ _ (PackedSixth.next_read high _ word.isLt)]
  exact congrArg (runColumnWindow (SixthColumn.next (planarRule high)) 10 10)
    (packedEdge_sample 10 right word)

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

private structure PackedSeventh (w : Nat) where
  outer : PackedSixth w
  seventh : BitVec w

private def PackedSeventh.read (i : Nat) (c : PackedSeventh w) : SeventhColumn :=
  ⟨c.outer.read i, c.seventh.getLsbD i⟩

private def PackedSeventh.next (high : Bool) (l m r : PackedSeventh w) : PackedSeventh w :=
  ⟨PackedSixth.next high l.outer m.outer r.outer,
    packedLifeLike high m.outer.sixth
      [l.outer.fifth,m.outer.fifth,r.outer.fifth,l.outer.sixth,r.outer.sixth,l.seventh,m.seventh,r.seventh]⟩

private theorem PackedSeventh.next_read (high : Bool) (i : Nat) (bound : i < w)
    (l m r : PackedSeventh w) :
    PackedSeventh.read i (PackedSeventh.next high l m r) =
      SeventhColumn.next (planarRule high) (PackedSeventh.read i l) (PackedSeventh.read i m)
        (PackedSeventh.read i r) := by
  simp only [PackedSeventh.next,PackedSeventh.read,SeventhColumn.next,PackedSixth.next_read high i bound]
  have read (center : BitVec w) (neighbors : List (BitVec w)) (short : neighbors.length ≤ 8) :=
    packedLifeLike_bit high center neighbors short i bound
  simp (disch := (simp only [List.length_cons,List.length_nil]; decide)) only
    [read, PackedSixth.read,planarRule,List.map_cons,List.map_nil,countP_bits,List.sum_cons,
      List.sum_nil,Nat.add_zero,Nat.add_assoc]

/-- The same eroded input as the six-row certificate, with an empty
seventh row at age one. -/
def erodedGapSeventh (left : BitVec l) (right : BitVec r) : Vector SeventhColumn (l+3+r) :=
  (erodedGapSixth left right).map fun c => ⟨c,false⟩

private def seventhGapWords (l r : Nat) : Vector (PackedSeventh (2^(l+r))) (l+3+r) :=
  (packedGapColumns l r).map fun c => ⟨c,0⟩

private theorem seventhGapWords_at (left : BitVec l) (right : BitVec r) :
    (seventhGapWords l r).map (PackedSeventh.read (right ++ left).toNat) = erodedGapSeventh left right := by
  have zero : (0 : BitVec (2^(l+r))).getLsbD (right ++ left).toNat = false := BitVec.getLsbD_zero
  have outer := packedGapColumns_at left right
  apply Vector.ext
  intro j fits
  simp only [seventhGapWords,erodedGapSeventh,Vector.getElem_map,PackedSeventh.read,zero]
  have col := congrArg (fun v : Vector SixthColumn (l+3+r) => v[j]) outer
  exact congrArg (fun c => SeventhColumn.mk c false) (by simpa only [Vector.getElem_map] using col)

private def seventhGapPacked (high : Bool) (t l r : Nat) (shape : l+3+r = 2*t+1) :
    PackedSeventh (2^(l+r)) :=
  runColumnCone (PackedSeventh.next high) t ((seventhGapWords l r).cast shape)

def checkSeventhGap (high : Bool) (t l r : Nat) (shape : l+3+r = 2*t+1)
    (left : BitVec l) (right : BitVec r) : SeventhColumn :=
  runColumnCone (SeventhColumn.next (planarRule high)) t ((erodedGapSeventh left right).cast shape)

private theorem seventhGap_read (high : Bool) (t l r : Nat) (shape : l+3+r = 2*t+1)
    (left : BitVec l) (right : BitVec r) :
    (seventhGapPacked high t l r shape).read (right ++ left).toNat =
      checkSeventhGap high t l r shape left right := by
  have fits : (right ++ left).toNat < 2^(l+r) := by
    simpa only [Nat.add_comm] using (right ++ left).isLt
  have input : ((seventhGapWords l r).cast shape).map (PackedSeventh.read (right ++ left).toNat) =
      (erodedGapSeventh left right).cast shape := by
    apply Vector.ext
    intro j fit
    simp only [Vector.getElem_map,Vector.getElem_cast]
    have same := congrArg (fun v : Vector SeventhColumn (l+3+r) => v[j]'(by omega))
      (seventhGapWords_at left right)
    simpa only [Vector.getElem_map] using same
  unfold seventhGapPacked checkSeventhGap
  rw [runColumnCone_map _ _ _ (PackedSeventh.next_read high _ fits), input]

private theorem rightGapUpper_zero (high : Bool) :
    (seventhGapPacked high 4 0 6 rfl).outer.second = 0 ∧
    (seventhGapPacked high 6 2 8 rfl).outer.third = 0 ∧
    (seventhGapPacked high 6 3 7 rfl).outer.fourth = 0 ∧
    (seventhGapPacked high 8 5 9 rfl).outer.fifth = 0 := by
  cases high <;> decide +kernel

theorem second_at_five_gap_check (high : Bool) (l : BitVec 0) (r : BitVec 6) :
    (checkSeventhGap high 4 0 6 rfl l r).outer.outer.second = false := by
  have eq := congrArg (fun c : SeventhColumn => c.outer.outer.second) (seventhGap_read high 4 0 6 rfl l r)
  change ((seventhGapPacked high 4 0 6 rfl).outer.second).getLsbD (r ++ l).toNat = _ at eq
  rw [(rightGapUpper_zero high).1] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

theorem third_at_seven_gap_check (high : Bool) (l : BitVec 2) (r : BitVec 8) :
    (checkSeventhGap high 6 2 8 rfl l r).outer.outer.third = false := by
  have eq := congrArg (fun c : SeventhColumn => c.outer.outer.third) (seventhGap_read high 6 2 8 rfl l r)
  change ((seventhGapPacked high 6 2 8 rfl).outer.third).getLsbD (r ++ l).toNat = _ at eq
  rw [(rightGapUpper_zero high).2.1] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

theorem fourth_at_seven_gap_check (high : Bool) (l : BitVec 3) (r : BitVec 7) :
    (checkSeventhGap high 6 3 7 rfl l r).outer.outer.fourth = false := by
  have eq := congrArg (fun c : SeventhColumn => c.outer.outer.fourth) (seventhGap_read high 6 3 7 rfl l r)
  change ((seventhGapPacked high 6 3 7 rfl).outer.fourth).getLsbD (r ++ l).toNat = _ at eq
  rw [(rightGapUpper_zero high).2.2.1] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

theorem fifth_at_nine_gap_check (high : Bool) (l : BitVec 5) (r : BitVec 9) :
    (checkSeventhGap high 8 5 9 rfl l r).outer.outer.fifth = false := by
  have eq := congrArg (fun c : SeventhColumn => c.outer.outer.fifth) (seventhGap_read high 8 5 9 rfl l r)
  change ((seventhGapPacked high 8 5 9 rfl).outer.fifth).getLsbD (r ++ l).toNat = _ at eq
  rw [(rightGapUpper_zero high).2.2.2] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem rightGapSixth_zero :
    (seventhGapPacked false 9 7 9 rfl).outer.sixth = 0 ∧
    (seventhGapPacked true 10 8 10 rfl).outer.sixth = 0 := by
  decide +kernel

theorem sixth_at_ten_gap_check (l : BitVec 7) (r : BitVec 9) :
    (checkSeventhGap false 9 7 9 rfl l r).outer.sixth = false := by
  have eq := congrArg (fun c : SeventhColumn => c.outer.sixth) (seventhGap_read false 9 7 9 rfl l r)
  change ((seventhGapPacked false 9 7 9 rfl).outer.sixth).getLsbD (r ++ l).toNat = _ at eq
  rw [rightGapSixth_zero.1] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

theorem sixth_at_eleven_gap_check (l : BitVec 8) (r : BitVec 10) :
    (checkSeventhGap true 10 8 10 rfl l r).outer.sixth = false := by
  have eq := congrArg (fun c : SeventhColumn => c.outer.sixth) (seventhGap_read true 10 8 10 rfl l r)
  change ((seventhGapPacked true 10 8 10 rfl).outer.sixth).getLsbD (r ++ l).toNat = _ at eq
  rw [rightGapSixth_zero.2] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem centerGapSeventh_zero :
    (seventhGapPacked false 9 8 8 rfl).seventh = 0 ∧
    (seventhGapPacked true 10 9 9 rfl).seventh = 0 := by
  decide +kernel

theorem seventh_at_ten_gap_check (l r : BitVec 8) :
    (checkSeventhGap false 9 8 8 rfl l r).seventh = false := by
  have eq := congrArg SeventhColumn.seventh (seventhGap_read false 9 8 8 rfl l r)
  change ((seventhGapPacked false 9 8 8 rfl).seventh).getLsbD (r ++ l).toNat = _ at eq
  rw [centerGapSeventh_zero.1] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

theorem seventh_at_eleven_gap_check (l r : BitVec 9) :
    (checkSeventhGap true 10 9 9 rfl l r).seventh = false := by
  have eq := congrArg SeventhColumn.seventh (seventhGap_read true 10 9 9 rfl l r)
  change ((seventhGapPacked true 10 9 9 rfl).seventh).getLsbD (r ++ l).toNat = _ at eq
  rw [centerGapSeventh_zero.2] at eq
  exact eq.symm.trans BitVec.getLsbD_zero

private def erodedWord (slot : Nat) : BitVec (2^14) := BitVec.ofNat _ (inputWord 14 slot)

private def erodedViolation (i : Nat) : BitVec (2^14) :=
  erodedWord i &&& ~~~(erodedWord (i+1)) &&& erodedWord (i+2)

private theorem filteredCenterLife_zero :
    (seventhGapPacked false 8 7 7 rfl).seventh &&&
      ~~~(erodedViolation 2 ||| erodedViolation 9) = 0 := by
  decide +kernel

theorem seventh_at_nine_life_gap_check (l r : BitVec 7)
    (validLeft : (l.getLsbD 2 && !(l.getLsbD 3) && l.getLsbD 4) = false)
    (validRight : (r.getLsbD 2 && !(r.getLsbD 3) && r.getLsbD 4) = false) :
    (checkSeventhGap false 8 7 7 rfl l r).seventh = false := by
  let word := r ++ l
  let j := word.toNat
  have fits : j < 2^14 := word.isLt
  have lane (k : Nat) (small : k < 14) : (erodedWord k).getLsbD j = word.getLsbD k := by
    simp only [erodedWord,BitVec.getLsbD_ofNat,decide_eq_true fits,Bool.true_and,
      inputWord_bit _ _ _ small fits]
    exact BitVec.testBit_toNat word
  have vl : (erodedViolation 2).getLsbD j = false := by
    simp only [erodedViolation,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true fits,
      Bool.true_and,lane _ (by decide : 2 < 14),lane _ (by decide : 3 < 14),lane _ (by decide : 4 < 14)]
    change (word.getLsbD 2 && !(word.getLsbD 3) && word.getLsbD 4) = false
    simpa only [word,BitVec.getLsbD_append,if_pos (by decide : 2 < 7),
      if_pos (by decide : 3 < 7),if_pos (by decide : 4 < 7)] using validLeft
  have vr : (erodedViolation 9).getLsbD j = false := by
    simp only [erodedViolation,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true fits,
      Bool.true_and,lane _ (by decide : 9 < 14),lane _ (by decide : 10 < 14),lane _ (by decide : 11 < 14)]
    change (word.getLsbD 9 && !(word.getLsbD 10) && word.getLsbD 11) = false
    simpa only [word,BitVec.getLsbD_append,if_neg (by decide : ¬ 9 < 7),
      if_neg (by decide : ¬ 10 < 7),if_neg (by decide : ¬ 11 < 7)] using validRight
  have eq := congrArg (fun word : BitVec (2^14) => word.getLsbD j) filteredCenterLife_zero
  have blank : ((seventhGapPacked false 8 7 7 rfl).seventh).getLsbD j = false := by
    simpa only [BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,decide_eq_true fits,
      Bool.true_and, vl, vr,Bool.false_or,Bool.not_false,Bool.and_true] using eq.trans BitVec.getLsbD_zero
  have out := congrArg SeventhColumn.seventh (seventhGap_read false 8 7 7 rfl l r)
  exact out.symm.trans blank

private def seventhEdgePacked (right : Bool) (clock : Nat := 11) :
    Vector (PackedSeventh (2^(clock-1))) (clock+2*clock) :=
  (packedEdge clock right).map fun c => ⟨c,0⟩

private theorem seventhEdgePacked_at (right : Bool) {clock : Nat} (word : BitVec (clock-1)) :
    (seventhEdgePacked right clock).map (PackedSeventh.read word.toNat) =
      Vector.ofFn (fun i => ⟨⟨FifthColumn.seed (runEdgeSeed clock right word i),false⟩,false⟩) := by
  have outer := packedEdge_sample clock right word
  have zero : (0 : BitVec (2^(clock-1))).getLsbD word.toNat = false := BitVec.getLsbD_zero
  apply Vector.ext
  intro i fits
  simp only [seventhEdgePacked,Vector.getElem_map,Vector.getElem_ofFn,PackedSeventh.read,zero]
  have col := congrArg (fun v : Vector SixthColumn (clock+2*clock) => v[i]) outer
  exact congrArg (fun x => SeventhColumn.mk x false)
    (by simpa only [Vector.getElem_map,Vector.getElem_ofFn] using col)

private def broadcastSeventh (c : SeventhColumn) : PackedSeventh w :=
  ⟨PackedSixth.broadcast c.outer,if c.seventh then ~~~0 else 0⟩

private theorem broadcastSeventh_read (c : SeventhColumn) (i : Nat) (fits : i < w) :
    PackedSeventh.read i (broadcastSeventh (w := w) c) = c := by
  have zero : (0 : BitVec w).getLsbD i = false := BitVec.getLsbD_zero
  have last : ((if c.seventh then ~~~0 else 0) : BitVec w).getLsbD i = c.seventh := by
    cases c.seventh <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_not,zero,
      decide_eq_true fits,Bool.not_false,Bool.true_and]
  change SeventhColumn.mk (PackedSixth.read i (PackedSixth.broadcast c.outer))
    (((if c.seventh then ~~~0 else 0) : BitVec w).getLsbD i) = c
  rw [broadcast_read _ _ fits,last]

private instance : DecidableEq (PackedSeventh w) := fun a b =>
  if all : a.outer = b.outer ∧ a.seventh = b.seventh then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (fun h => all (by cases h; simp))

private def seventhPackedAfterEleven (high right : Bool) : Vector (PackedSeventh (2^10)) 11 :=
  runColumnWindow (PackedSeventh.next high) 11 11 (seventhEdgePacked right)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
private theorem seventhPacked_constant (high right : Bool) :
    seventhPackedAfterEleven high right =
        (seventhPackedAfterEleven high right).map (fun c => broadcastSeventh (c.read 0)) := by
  cases high <;> cases right <;> decide +kernel

theorem seventhEdgeAfterEleven_exact (high right : Bool) (word : BitVec 10) :
    runColumnWindow (SeventhColumn.next (planarRule high)) 11 11
      (Vector.ofFn fun i => ⟨⟨FifthColumn.seed (runEdgeSeed 11 right word i),false⟩,false⟩) =
    runColumnWindow (SeventhColumn.next (planarRule high)) 11 11
      (Vector.ofFn fun i => ⟨⟨FifthColumn.seed (runEdgeSeed 11 right 0 i),false⟩,false⟩) := by
  have atWord (w : BitVec 10) :
      (seventhPackedAfterEleven high right).map (PackedSeventh.read w.toNat) =
        runColumnWindow (SeventhColumn.next (planarRule high)) 11 11
          (Vector.ofFn fun i => ⟨⟨FifthColumn.seed (runEdgeSeed 11 right w i),false⟩,false⟩) := by
    unfold seventhPackedAfterEleven
    rw [runColumnWindow_map _ _ _ (PackedSeventh.next_read high _ w.isLt),seventhEdgePacked_at right (clock := 11) w]
  rw [← atWord,← atWord]
  apply Vector.ext
  intro j fits
  simp only [Vector.getElem_map]
  let c := (seventhPackedAfterEleven high right)[j]
  have constant : c = broadcastSeventh (c.read 0) := by
    have equal := congrArg (fun v : Vector (PackedSeventh (2^10)) 11 => v[j])
      (seventhPacked_constant high right)
    simpa only [Vector.getElem_map] using equal
  exact (congrArg (PackedSeventh.read word.toNat) constant).trans (broadcastSeventh_read _ _ word.isLt)

def seventhRightLifeBlock : BitVec (2^18) := (seventhGapPacked false 10 8 10 rfl).seventh

def seventhRightHighBlock : BitVec (2^22) := (seventhGapPacked true 12 10 12 rfl).seventh

theorem seventh_right_at_eleven_of_block (checked : seventhRightLifeBlock = 0) (l : BitVec 8) (r : BitVec 10) :
    (checkSeventhGap false 10 8 10 rfl l r).seventh = false := by
  have read := congrArg SeventhColumn.seventh (seventhGap_read false 10 8 10 rfl l r)
  change seventhRightLifeBlock.getLsbD (r ++ l).toNat = _ at read
  rw [checked] at read
  exact read.symm.trans BitVec.getLsbD_zero

theorem seventh_right_at_thirteen_of_block (checked : seventhRightHighBlock = 0) (l : BitVec 10) (r : BitVec 12) :
    (checkSeventhGap true 12 10 12 rfl l r).seventh = false := by
  have read := congrArg SeventhColumn.seventh (seventhGap_read true 12 10 12 rfl l r)
  change seventhRightHighBlock.getLsbD (r ++ l).toNat = _ at read
  rw [checked] at read
  exact read.symm.trans BitVec.getLsbD_zero

private structure PackedEighth (w : Nat) where
  outer : PackedSeventh w
  eighth : BitVec w

private def PackedEighth.read (i : Nat) (c : PackedEighth w) : EighthColumn :=
  ⟨c.outer.read i,c.eighth.getLsbD i⟩

private def PackedEighth.next (high : Bool) (l m r : PackedEighth w) : PackedEighth w :=
  ⟨PackedSeventh.next high l.outer m.outer r.outer,
    packedLifeLike high m.outer.seventh
      [l.outer.outer.sixth,m.outer.outer.sixth,r.outer.outer.sixth,
        l.outer.seventh,r.outer.seventh,l.eighth,m.eighth,r.eighth]⟩

private theorem PackedEighth.next_read (high : Bool) (i : Nat) (bound : i < w)
    (l m r : PackedEighth w) :
    PackedEighth.read i (PackedEighth.next high l m r) =
      EighthColumn.next (planarRule high) (PackedEighth.read i l) (PackedEighth.read i m)
        (PackedEighth.read i r) := by
  simp only [PackedEighth.next,PackedEighth.read,EighthColumn.next,PackedSeventh.next_read high i bound]
  have read (center : BitVec w) (neighbors : List (BitVec w)) (short : neighbors.length ≤ 8) :=
    packedLifeLike_bit high center neighbors short i bound
  simp (disch := (simp only [List.length_cons,List.length_nil]; decide)) only
    [read,PackedSeventh.read,PackedSixth.read,planarRule,List.map_cons,List.map_nil,countP_bits,List.sum_cons,
      List.sum_nil,Nat.add_zero,Nat.add_assoc]

def erodedGapEighth (left : BitVec l) (right : BitVec r) : Vector EighthColumn (l+3+r) :=
  (erodedGapSeventh left right).map fun c => ⟨c,false⟩

private def eighthGapWords (l r : Nat) : Vector (PackedEighth (2^(l+r))) (l+3+r) :=
  (seventhGapWords l r).map fun c => ⟨c,0⟩

private theorem eighthGapWords_at (left : BitVec l) (right : BitVec r) :
    (eighthGapWords l r).map (PackedEighth.read (right ++ left).toNat) = erodedGapEighth left right := by
  have zero : (0 : BitVec (2^(l+r))).getLsbD (right ++ left).toNat = false := BitVec.getLsbD_zero
  have outer := seventhGapWords_at left right
  apply Vector.ext
  intro j fits
  simp only [eighthGapWords,erodedGapEighth,Vector.getElem_map,PackedEighth.read,zero]
  have col := congrArg (fun v : Vector SeventhColumn (l+3+r) => v[j]) outer
  exact congrArg (fun c => EighthColumn.mk c false) (by simpa only [Vector.getElem_map] using col)

private def eighthGapPacked (high : Bool) (t l r : Nat) (shape : l+3+r = 2*t+1) :
    PackedEighth (2^(l+r)) :=
  runColumnCone (PackedEighth.next high) t ((eighthGapWords l r).cast shape)

def checkEighthGap (high : Bool) (t l r : Nat) (shape : l+3+r = 2*t+1)
    (left : BitVec l) (right : BitVec r) : EighthColumn :=
  runColumnCone (EighthColumn.next (planarRule high)) t ((erodedGapEighth left right).cast shape)

private theorem eighthGap_read (high : Bool) (t l r : Nat) (shape : l+3+r = 2*t+1)
    (left : BitVec l) (right : BitVec r) :
    (eighthGapPacked high t l r shape).read (right ++ left).toNat =
      checkEighthGap high t l r shape left right := by
  have fits : (right ++ left).toNat < 2^(l+r) := by
    simpa only [Nat.add_comm] using (right ++ left).isLt
  have input : ((eighthGapWords l r).cast shape).map (PackedEighth.read (right ++ left).toNat) =
      (erodedGapEighth left right).cast shape := by
    apply Vector.ext
    intro j fit
    simp only [Vector.getElem_map,Vector.getElem_cast]
    have same := congrArg (fun v : Vector EighthColumn (l+3+r) => v[j]'(by omega))
      (eighthGapWords_at left right)
    simpa only [Vector.getElem_map] using same
  unfold eighthGapPacked checkEighthGap
  rw [runColumnCone_map _ _ _ (PackedEighth.next_read high _ fits), input]

private def lifeEightInput (slot : Nat) : BitVec (2^18) := BitVec.ofNat _ (inputWord 18 slot)

private def packedSingleGap (i : Nat) : BitVec (2^18) :=
  lifeEightInput i &&& ~~~(lifeEightInput (i+1)) &&& lifeEightInput (i+2)

private def packedDoubleGap (i : Nat) : BitVec (2^18) :=
  lifeEightInput i &&& ~~~(lifeEightInput (i+1)) &&& ~~~(lifeEightInput (i+2)) &&& lifeEightInput (i+3)

private def eighthLifeInvalid : BitVec (2^18) :=
  packedSingleGap 4 ||| packedSingleGap 11 ||| packedDoubleGap 1 ||| packedDoubleGap 13

def eighthLifeCenterBlock : BitVec (2^18) :=
  (eighthGapPacked false 10 9 9 rfl).eighth &&& ~~~eighthLifeInvalid

theorem eighth_life_at_eleven_of_block (checked : eighthLifeCenterBlock = 0) (l r : BitVec 9)
    (leftSingle : (l.getLsbD 4 && !(l.getLsbD 5) && l.getLsbD 6) = false)
    (rightSingle : (r.getLsbD 2 && !(r.getLsbD 3) && r.getLsbD 4) = false)
    (leftDouble : (l.getLsbD 1 && !(l.getLsbD 2) && !(l.getLsbD 3) && l.getLsbD 4) = false)
    (rightDouble : (r.getLsbD 4 && !(r.getLsbD 5) && !(r.getLsbD 6) && r.getLsbD 7) = false) :
    (checkEighthGap false 10 9 9 rfl l r).eighth = false := by
  let word := r ++ l
  let j := word.toNat
  have fits : j < 2^18 := word.isLt
  have read (i : Nat) (small : i < 18) :
      (lifeEightInput i).getLsbD j = word.getLsbD i := by
    simp only [lifeEightInput,BitVec.getLsbD_ofNat,decide_eq_true fits,Bool.true_and,
      inputWord_bit _ _ _ small fits]
    exact BitVec.testBit_toNat word
  have single (i : Nat) (fitsI : i+2 < 18) :
      (packedSingleGap i).getLsbD j =
        (word.getLsbD i && !(word.getLsbD (i+1)) && word.getLsbD (i+2)) := by
    simp only [packedSingleGap,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true fits,Bool.true_and,
      read i (by omega),read (i+1) (by omega),read (i+2) fitsI]
  have double (i : Nat) (fitsI : i+3 < 18) :
      (packedDoubleGap i).getLsbD j =
        (word.getLsbD i && !(word.getLsbD (i+1)) && !(word.getLsbD (i+2)) && word.getLsbD (i+3)) := by
    simp only [packedDoubleGap,BitVec.getLsbD_and,BitVec.getLsbD_not,decide_eq_true fits,Bool.true_and,
      read i (by omega),read (i+1) (by omega),read (i+2) (by omega),read (i+3) fitsI]
  have ls : (packedSingleGap 4).getLsbD j = false := (single 4 (by decide)).trans (by
    change (word.getLsbD 4 && !(word.getLsbD 5) && word.getLsbD 6) = false
    simpa only [word,BitVec.getLsbD_append,
      if_pos (by decide : 4 < 9), if_pos (by decide : 5 < 9), if_pos (by decide : 6 < 9)] using leftSingle)
  have rs : (packedSingleGap 11).getLsbD j = false := (single 11 (by decide)).trans (by
    change (word.getLsbD 11 && !(word.getLsbD 12) && word.getLsbD 13) = false
    simpa only [word,BitVec.getLsbD_append,
      if_neg (by decide : ¬ 11 < 9), if_neg (by decide : ¬ 12 < 9), if_neg (by decide : ¬ 13 < 9)] using rightSingle)
  have ld : (packedDoubleGap 1).getLsbD j = false := (double 1 (by decide)).trans (by
    change (word.getLsbD 1 && !(word.getLsbD 2) && !(word.getLsbD 3) && word.getLsbD 4) = false
    simpa only [word,BitVec.getLsbD_append,
      if_pos (by decide : 1 < 9), if_pos (by decide : 2 < 9), if_pos (by decide : 3 < 9), if_pos (by decide : 4 < 9)] using leftDouble)
  have rd : (packedDoubleGap 13).getLsbD j = false := (double 13 (by decide)).trans (by
    change (word.getLsbD 13 && !(word.getLsbD 14) && !(word.getLsbD 15) && word.getLsbD 16) = false
    simpa only [word,BitVec.getLsbD_append,
      if_neg (by decide : ¬ 13 < 9), if_neg (by decide : ¬ 14 < 9), if_neg (by decide : ¬ 15 < 9), if_neg (by decide : ¬ 16 < 9)] using rightDouble)
  have masked := (congrArg (fun bits : BitVec (2^18) => bits.getLsbD j) checked).trans
    BitVec.getLsbD_zero
  have blank : ((eighthGapPacked false 10 9 9 rfl).eighth).getLsbD j = false := by
    simpa only [eighthLifeCenterBlock,eighthLifeInvalid,BitVec.getLsbD_and,BitVec.getLsbD_or,BitVec.getLsbD_not,
      decide_eq_true fits,Bool.true_and,ls,rs,ld,rd,Bool.false_or,Bool.not_false,Bool.and_true] using masked
  exact (congrArg EighthColumn.eighth (eighthGap_read false 10 9 9 rfl l r)).symm.trans blank

private def eighthValidWords (upper : Bool) : Vector (PackedEighth (2^19)) 29 :=
  Vector.ofFn fun i =>
    let bit := if i.val < 13 then erodedInputLanes upper true i.val
      else if 13+3 ≤ i.val then erodedInputLanes upper false (i.val-(13+3)) else 0
    ⟨⟨PackedSixth.eroded bit,0⟩,0⟩

private theorem eighthValidWords_read (upper : Bool) (j : Nat) (fits : j < 2^19) :
    (eighthValidWords upper).map (PackedEighth.read j) =
      erodedGapEighth (erodedInputAt ((if upper then 512 else 0)+j%512)) (erodedInputAt (j/512)) := by
  apply Vector.ext
  intro i inside
  simp only [eighthValidWords,erodedGapEighth,erodedGapSeventh,erodedGapSixth,
    Vector.getElem_map,Vector.getElem_ofFn,Fin.val_mk]
  have zero : (0 : BitVec (2^19)).getLsbD j = false := BitVec.getLsbD_zero
  simp only [PackedEighth.read,PackedSeventh.read,PackedSixth.read,PackedSixth.eroded,
    SixthColumn.eroded,FifthColumn.eroded,zero]
  split
  · simp only [erodedInputLanes_read _ _ _ _ fits,if_true]
  · split
    · simp only [erodedInputLanes_read _ _ _ _ fits,Bool.false_eq_true,if_false]
    · simp only [zero]

/-- HighLife's central bit with the two halves of the filtered input
table packed independently. Each input index pair occupies one lane. -/
def eighthHighCenterFilteredBlock (upper : Bool) : BitVec (2^19) :=
  (runColumnCone (PackedEighth.next true) 14 (eighthValidWords upper)).eighth

theorem eighth_high_at_fifteen_of_filtered_blocks
    (checked : ∀ upper, eighthHighCenterFilteredBlock upper = 0) (l r : BitVec 13)
    (lValid : erodedInputValid l = true) (rValid : erodedInputValid r = true) :
    (checkEighthGap true 14 13 13 rfl l r).eighth = false := by
  obtain ⟨i,iBound,left⟩ := erodedInput_has_index l lValid
  obtain ⟨k,kBound,right⟩ := erodedInput_has_index r rValid
  let upper := decide (512 ≤ i)
  let j := i%512+512*k
  have fits : j < 2^19 := by
    have small := Nat.mod_lt i (by decide : 0 < 512)
    change j < 524288
    dsimp only [j]
    omega
  have modIndex : j%512 = i%512 := by simp [j]
  have divIndex : j/512 = k := by
    have small := Nat.mod_lt i (by decide : 0 < 512)
    dsimp only [j]
    omega
  have leftIndex : (if upper then 512 else 0)+j%512 = i := by
    rw [modIndex]
    by_cases lower : i < 512
    · simp [upper,show ¬ 512 ≤ i by omega,Nat.mod_eq_of_lt lower]
    · simp only [upper,decide_eq_true (by omega : 512 ≤ i),if_true]
      omega
  have window := runColumnCone_map (PackedEighth.next true) (EighthColumn.next (planarRule true))
    (PackedEighth.read j) (PackedEighth.next_read true j fits) 14 (eighthValidWords upper)
  rw [eighthValidWords_read upper j fits,leftIndex,divIndex,left,right] at window
  have atBit := congrArg EighthColumn.eighth window
  change (eighthHighCenterFilteredBlock upper).getLsbD j = _ at atBit
  rw [checked] at atBit
  have zero : (0 : BitVec (2^19)).getLsbD j = false := BitVec.getLsbD_zero
  unfold checkEighthGap
  simpa only [Vector.cast_rfl,zero] using atBit.symm

private def eighthEdgePacked (right : Bool) : Vector (PackedEighth (2^14)) 45 :=
  (seventhEdgePacked (clock := 15) right).map fun c => ⟨c,0⟩

private theorem eighthEdgePacked_at (right : Bool) (word : BitVec 14) :
    (eighthEdgePacked right).map (PackedEighth.read word.toNat) =
      Vector.ofFn (fun i => ⟨⟨⟨FifthColumn.seed (runEdgeSeed 15 right word i),false⟩,false⟩,false⟩) := by
  have outer := seventhEdgePacked_at right (clock := 15) word
  have zero : (0 : BitVec (2^14)).getLsbD word.toNat = false := BitVec.getLsbD_zero
  apply Vector.ext
  intro i fits
  simp only [eighthEdgePacked,Vector.getElem_map,Vector.getElem_ofFn,PackedEighth.read,zero]
  have col := congrArg (fun v : Vector SeventhColumn 45 => v[i]) outer
  exact congrArg (fun x => EighthColumn.mk x false)
    (by simpa only [Vector.getElem_map,Vector.getElem_ofFn] using col)

private def broadcastEighth (c : EighthColumn) : PackedEighth w :=
  ⟨broadcastSeventh c.outer,if c.eighth then ~~~0 else 0⟩

private theorem broadcastEighth_read (c : EighthColumn) (i : Nat) (fits : i < w) :
    PackedEighth.read i (broadcastEighth (w := w) c) = c := by
  have zero : (0 : BitVec w).getLsbD i = false := BitVec.getLsbD_zero
  have last : ((if c.eighth then ~~~0 else 0) : BitVec w).getLsbD i = c.eighth := by
    cases c.eighth <;> simp only [Bool.false_eq_true,if_false,if_true,BitVec.getLsbD_not,zero,
      decide_eq_true fits,Bool.not_false,Bool.true_and]
  change EighthColumn.mk (PackedSeventh.read i (broadcastSeventh c.outer))
    (((if c.eighth then ~~~0 else 0) : BitVec w).getLsbD i) = c
  rw [broadcastSeventh_read _ _ fits,last]

private instance : DecidableEq (PackedEighth w) := fun a b =>
  if all : a.outer = b.outer ∧ a.eighth = b.eighth then
    isTrue (by cases a; cases b; simp_all)
  else isFalse (fun h => all (by cases h; simp))

private def eighthPackedAfterFifteen (high right : Bool) : Vector (PackedEighth (2^14)) 15 :=
  runColumnWindow (PackedEighth.next high) 15 15 (eighthEdgePacked right)

def eighthEdgeBlock (high right : Bool) : Prop :=
  eighthPackedAfterFifteen high right =
    (eighthPackedAfterFifteen high right).map (fun c => broadcastEighth (c.read 0))

instance (high right : Bool) : Decidable (eighthEdgeBlock high right) := by
  unfold eighthEdgeBlock
  infer_instance

theorem eighthEdgeAfterFifteen_of_block (high right : Bool)
    (checked : eighthEdgeBlock high right) (word : BitVec 14) :
    runColumnWindow (EighthColumn.next (planarRule high)) 15 15
      (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (runEdgeSeed 15 right word i),false⟩,false⟩,false⟩) =
    runColumnWindow (EighthColumn.next (planarRule high)) 15 15
      (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (runEdgeSeed 15 right 0 i),false⟩,false⟩,false⟩) := by
  have atWord (w : BitVec 14) :
      (eighthPackedAfterFifteen high right).map (PackedEighth.read w.toNat) =
        runColumnWindow (EighthColumn.next (planarRule high)) 15 15
          (Vector.ofFn fun i => ⟨⟨⟨FifthColumn.seed (runEdgeSeed 15 right w i),false⟩,false⟩,false⟩) := by
    unfold eighthPackedAfterFifteen
    rw [runColumnWindow_map _ _ _ (PackedEighth.next_read high _ w.isLt),eighthEdgePacked_at]
  rw [← atWord,← atWord]
  apply Vector.ext
  intro j fits
  simp only [Vector.getElem_map]
  let c := (eighthPackedAfterFifteen high right)[j]
  have constant : c = broadcastEighth (c.read 0) := by
    have equal := congrArg (fun v : Vector (PackedEighth (2^14)) 15 => v[j])
      checked
    simpa only [Vector.getElem_map] using equal
  exact (congrArg (PackedEighth.read word.toNat) constant).trans (broadcastEighth_read _ _ word.isLt)

end CVLab.PeriodicColumns

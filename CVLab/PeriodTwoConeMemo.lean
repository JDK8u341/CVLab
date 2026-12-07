import CVLab.PeriodTwoPhaseSeam
import CVLab.FiniteBoard
import Std.Data.TreeMap.Lemmas

namespace CVLab.PeriodicColumns.ConeMemo

open HighLifeStripeOscillator (rowStep tick_rowStep)
open Std

def width (age : Nat) : Nat := 2*(2*age+1)

abbrev Code (age : Nat) := Fin (2^width age)

def inputLane (i : Nat) : Fin 2 := ⟨i%2,Nat.mod_lt _ Nat.zero_lt_two⟩

def inputSite (bottom : Int) (i : Nat) : Point := ((inputLane i).val,bottom+((i/2 : Nat) : Int))

private def inputBit (rows : Signal 1) (bottom : Int) (i : Nat) : Bool :=
  rows (inputSite bottom i).2 (inputLane i)

def pack (rows : Signal 1) (bottom : Int) (age : Nat) : Code age :=
  ⟨packBits (inputBit rows bottom) 0 (width age),packBits_bound _ _⟩

theorem pack_bit (rows : Signal 1) (bottom : Int) (age : Nat) (i : Fin (width age)) :
    (pack rows bottom age).val.testBit i.val = rows (inputSite bottom i.val).2 (inputLane i.val) := by
  simp only [pack,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and,i.isLt,if_true,inputBit]

/-- At a fixed age, two cones share a code exactly when all their
corresponding initial sites have the same value. -/
theorem pack_eq_iff (rows other : Signal 1) (bottom origin : Int) (age : Nat) :
    pack rows bottom age = pack other origin age ↔
      ∀ j : Nat, j < 2*age+1 → ∀ lane : Fin 2, rows (bottom+(j : Int)) lane = other (origin+(j : Int)) lane := by
  constructor
  · intro same j inside lane
    have small := lane.isLt
    have valid : 2*j+lane.val < width age := by unfold width; omega
    have sameBit := congrArg (fun code : Code age => code.val.testBit (2*j+lane.val)) same
    simp only [pack,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and,valid,if_true,inputBit,inputSite,
      inputLane,Prod.snd] at sameBit
    have index : (2*j+lane.val)/2 = j := by omega
    have column : (⟨(2*j+lane.val)%2,Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) = lane := by
      apply Fin.ext
      change (2*j+lane.val)%2 = lane.val
      omega
    simpa only [index,column] using sameBit
  · intro agrees
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [pack,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and,inputBit]
    split
    · rename_i valid
      exact agrees (i/2) (by unfold width at valid; omega) _
    · rfl

private def slice (age offset : Nat) (parent : Code (age+1)) : Code age :=
  ⟨(parent.val >>> (2*offset)) % 2^width age,Nat.mod_lt _ (Nat.two_pow_pos _)⟩

private theorem slice_pack (rows : Signal 1) (bottom : Int) (age offset : Nat) (inside : offset ≤ 2) :
    slice age offset (pack rows bottom (age+1)) = pack rows (bottom+(offset : Int)) age := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pack,slice,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight,testBit_packBits,Nat.zero_le,
    Nat.zero_add,true_and]
  by_cases valid : i < width age
  · have within : 2*offset+i < width (age+1) := by unfold width at *; omega
    simp only [valid,within,decide_true,Bool.true_and,if_true,inputBit,inputSite,inputLane,Prod.snd]
    have index : (2*offset+i)/2 = offset+i/2 := by omega
    have residue : (2*offset+i)%2 = i%2 := by omega
    have row : bottom+(((2*offset+i)/2 : Nat) : Int) = bottom+(offset : Int)+((i/2 : Nat) : Int) := by
      rw [index,Int.natCast_add,Int.add_assoc]
    have lane : (⟨(2*offset+i)%2,Nat.mod_lt _ Nat.zero_lt_two⟩ : Fin 2) = ⟨i%2,Nat.mod_lt _ Nat.zero_lt_two⟩ :=
      Fin.ext residue
    rw [row,lane]
  · simp [valid]

abbrev RowValue := Bool × Bool

def RowValue.at (bits : RowValue) (lane : Fin 2) : Bool :=
  if lane.val = 0 then bits.1 else bits.2

private def ofRow (row : Row 1) : RowValue := (row 0,row 1)

private theorem at_ofRow (row : Row 1) : (ofRow row).at = row := by
  funext lane
  have small := lane.isLt
  rcases (show lane.val = 0 ∨ lane.val = 1 by omega) with zero | one
  · have same : lane = 0 := Fin.ext zero
    simp [same,RowValue.at,ofRow]
  · have same : lane = 1 := Fin.ext one
    simp [same,RowValue.at,ofRow]

private def initial (code : Code 0) : RowValue := (code.val.testBit 0,code.val.testBit 1)

private def joinRows (below center above : RowValue) : RowValue :=
  ofRow (rowStep below.at center.at above.at)

private def replayCode : (age : Nat) → Code age → RowValue
  | 0, code => initial code
  | age+1, code => joinRows (replayCode age (slice age 0 code))
      (replayCode age (slice age 1 code)) (replayCode age (slice age 2 code))

theorem replayCode_pack (rows : Signal 1) (bottom : Int) (age : Nat) :
    replayCode age (pack rows bottom age) = ofRow (replay (encoding true) age rows (bottom+(age : Int))) := by
  induction age generalizing bottom with
  | zero =>
    simp only [replayCode,initial,pack,ofRow,replay,width,testBit_packBits]
    change (inputBit rows bottom 0,inputBit rows bottom 1) = _
    simp [inputBit,inputSite,inputLane]
  | succ age ih =>
    simp only [replayCode,slice_pack rows bottom age 0 (by decide),slice_pack rows bottom age 1 (by decide),
      slice_pack rows bottom age 2 (by decide),ih,joinRows,at_ofRow,replay]
    congr 1
    funext lane
    rw [tick_rowStep]
    simp only [Int.natCast_succ,Int.natCast_zero,Int.natCast_one,Int.add_zero,Int.zero_add]
    rw [show bottom+((age : Int)+1)-1 = bottom+(age : Int) by omega,
      show bottom+1+(age : Int) = bottom+((age : Int)+1) by omega,
      show bottom+(1+1)+(age : Int) = bottom+((age : Int)+1)+1 by omega]

private def unpack {age : Nat} (code : Code age) : Signal 1 :=
  fun y lane => code.val.testBit (2*y.toNat+lane.val)

private theorem pack_unpack (age : Nat) (code : Code age) : pack (unpack code) 0 age = code := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [pack,testBit_packBits,inputBit,inputSite,inputLane,Prod.snd,Fin.val_mk,Nat.zero_le,
    Nat.zero_add,true_and,Int.zero_add,unpack,Int.toNat_ofNat]
  split
  · rw [show 2*(i/2)+(i%2) = i by omega]
  · rename_i outside
    have smaller := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt outside)
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le code.isLt smaller)).symm

/-- Limit-full misses use the existing shrinking band algorithm. -/
private def bandEval (age : Nat) (code : Code age) : RowValue :=
  let grid := runBand (encoding true) 1 age (crop 0 (expandedHeight 1 age) (unpack code))
  ofRow (fun lane => grid[0][lane])

private theorem bandEval_exact (age : Nat) (code : Code age) : bandEval age code = replayCode age code := by
  have atCenter := runBand_exact (encoding true) (age : Int) 1 age (unpack code)
  rw [Int.sub_self] at atCenter
  have packed := replayCode_pack (unpack code) 0 age
  rw [pack_unpack,Int.zero_add] at packed
  unfold bandEval
  rw [atCenter,packed]
  simp [crop]

private abbrev Table := TreeMap (Nat × Nat) RowValue

private def Valid (table : Table) : Prop :=
  ∀ age (code : Code age) row, table[(age,code.val)]? = some row → row = replayCode age code

structure Statistics where
  hits : Nat := 0
  rowUpdates : Nat := 0
  bandFallbacks : Nat := 0
  deriving Repr

/-- The entries depend only on the age and the packed initial pattern.
A cache may therefore be reused for different rows and different sources. -/
structure Cache (capacity : Nat) where
  private mk ::
  private table : Table
  statistics : Statistics
  private valid : Valid table
  private bounded : table.size ≤ capacity

def Cache.empty (capacity : Nat) : Cache capacity :=
  ⟨∅,{},fun _ _ _ found => by simp at found,by simp⟩

def Cache.entries (cache : Cache capacity) : Nat := cache.table.size

theorem Cache.entries_le (cache : Cache capacity) : cache.entries ≤ capacity := cache.bounded

private theorem insert_valid (table : Table) (valid : Valid table) (age : Nat) (code : Code age)
    (row : RowValue) (right : row = replayCode age code) : Valid (table.insert (age,code.val) row) := by
  intro otherAge otherCode otherRow found
  by_cases sameKey : (age,code.val) = (otherAge,otherCode.val)
  · obtain ⟨rfl,equalBits⟩ := Prod.mk.inj sameKey
    have sameCode : code = otherCode := Fin.ext equalBits
    subst otherCode
    exact (Option.some.inj ((TreeMap.getElem?_insert_self).symm.trans found)).symm.trans right
  · rw [TreeMap.getElem?_insert,if_neg (by simpa only [compare_eq_iff_eq] using sameKey)] at found
    exact valid _ _ _ found

private def Cache.remember (cache : Cache capacity) (age : Nat) (code : Code age)
    (row : RowValue) (right : row = replayCode age code) : Cache capacity :=
  let stats := { cache.statistics with rowUpdates := cache.statistics.rowUpdates+1 }
  if room : cache.entries < capacity then
    ⟨cache.table.insert (age,code.val) row,stats,insert_valid cache.table cache.valid age code row right,
      Nat.le_trans TreeMap.size_insert_le room⟩
  else { cache with statistics := stats }

private def evaluate (capacity : Nat) :
    (age : Nat) → (code : Code age) → Cache capacity → {result : RowValue × Cache capacity //
      result.1 = replayCode age code}
  | 0, code, cache => ⟨(initial code,cache),rfl⟩
  | age+1, code, cache =>
    match hit : cache.table[(age+1,code.val)]? with
    | some row =>
      let stats := { cache.statistics with hits := cache.statistics.hits+1 }
      ⟨(row,{ cache with statistics := stats }),cache.valid _ _ _ hit⟩
    | none =>
      if cache.entries < capacity then
        let below := evaluate capacity age (slice age 0 code) cache
        let here := evaluate capacity age (slice age 1 code) below.val.2
        let above := evaluate capacity age (slice age 2 code) here.val.2
        let row := joinRows below.val.1 here.val.1 above.val.1
        have right : row = replayCode (age+1) code := by
          dsimp only [row]
          rw [below.property,here.property,above.property,replayCode]
        ⟨(row,above.val.2.remember (age+1) code row right),right⟩
      else
        let stats := { cache.statistics with
          rowUpdates := cache.statistics.rowUpdates+rowUpdates 1 (age+1)
          bandFallbacks := cache.statistics.bandFallbacks+1 }
        ⟨(bandEval (age+1) code,{ cache with statistics := stats }),bandEval_exact _ _⟩

def Cache.readCode (cache : Cache capacity) (age : Nat) (code : Code age) : RowValue × Cache capacity :=
  (evaluate capacity age code cache).val

def Cache.readRow (cache : Cache capacity) (rows : Signal 1) (center : Int) (age : Nat) :
    RowValue × Cache capacity :=
  cache.readCode age (pack rows (center-(age : Int)) age)

theorem Cache.readRow_exact (cache : Cache capacity) (rows : Signal 1) (center : Int) (age : Nat)
    (lane : Fin 2) : (cache.readRow rows center age).1.at lane =
      evolve highLife age (place rows) (lane.val,center) := by
  have correct := (evaluate capacity age (pack rows (center-(age : Int)) age) cache).property
  change (cache.readRow rows center age).1 = _ at correct
  rw [correct,replayCode_pack,at_ofRow,Int.sub_add_cancel]
  have same := congrFun (replay_exact (encoding true) age rows) ((lane.val : Int),center)
  simpa only [place,residue_repr] using same

/-- Repeated, overlapping, and translated row queries share one bounded table. -/
def Cache.readRows (cache : Cache capacity) (rows : Signal 1) :
    List (Int × Nat) → List RowValue × Cache capacity
  | [] => ([],cache)
  | (center,age)::rest =>
    let (row,after) := cache.readRow rows center age
    let (tail,final) := after.readRows rows rest
    (row::tail,final)

theorem Cache.readRows_exact (cache : Cache capacity) (rows : Signal 1) (requests : List (Int × Nat))
    (lane : Fin 2) : ((cache.readRows rows requests).1.map (fun row => row.at lane)) =
      requests.map (fun (center,age) => evolve highLife age (place rows) (lane.val,center)) := by
  induction requests generalizing cache with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨center,age⟩ := request
    change (cache.readRow rows center age).1.at lane ::
      (((cache.readRow rows center age).2.readRows rows rest).1.map (fun row => row.at lane)) = _
    rw [Cache.readRow_exact,ih]
    rfl

end CVLab.PeriodicColumns.ConeMemo

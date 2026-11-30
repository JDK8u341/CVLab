import CVLab.StencilPreimageCount
import CVLab.OddSupportDegree

namespace CVLab.StencilCompletion

abbrev RowSeam := Row5 × Row5

def observeRow (high : Bool) (seed : Config) (y : Int) : Row3 :=
  let after := step (rule high) seed
  makeRow (after (-1,y)) (after (0,y)) (after (1,y))

def inputRow (seed : Config) (y : Int) : Row5 :=
  (OddSupport.writeBits fun i : Fin 5 => seed ((i.val : Int)-2,y)).toFin

theorem inputRow_reads (seed : Config) (y : Int) (i : Fin 5) :
    (inputRow seed y).val.testBit i.val = seed ((i.val : Int)-2,y) :=
  OddSupport.readBits_writeBits _ i

theorem observeRow_local (high : Bool) (seed : Config) (y : Int) :
    observeRow high seed y =
      middleRow high (inputRow seed (y-1)) (inputRow seed y) (inputRow seed (y+1)) := by
  have reads (i : Fin 3) :=
    rowCell_exact high seed y (inputRow seed (y-1)) (inputRow seed y) (inputRow seed (y+1)) i
      (fun k => (inputRow_reads seed _ k).symm)
      (fun k => (inputRow_reads seed _ k).symm)
      (fun k => (inputRow_reads seed _ k).symm)
  unfold observeRow middleRow
  exact congr (congr (congrArg makeRow (reads 0)) (reads 1)) (reads 2)

theorem observe258 (high : Bool) (seed : Config) (y : Int) :
    (timedCode high 1 (0,y) seed == 258) =
      (observeRow high seed (y-1) == 2 && observeRow high seed y == 2 &&
        observeRow high seed (y+1) == 0) := by
  let next := step (rule high) seed
  let raw := readMask (0,y) next
  have reading (r i : Fin 3) :
      raw.val.testBit (outputIndex r i).val = next ((i.val : Int)-1,y+((r.val : Int)-1)) := by
    rw [readMask_bit]
    have place := outputOffset r i
    unfold add at place ⊢
    have x := congrArg Prod.fst place
    have z := congrArg Prod.snd place
    simp only [Prod.fst,Prod.snd,Int.zero_add] at x z ⊢
    rw [x,z]
  have row (r : Fin 3) : outputRow raw r = observeRow high seed (y+((r.val : Int)-1)) := by
    unfold outputRow observeRow
    exact congr (congr (congrArg makeRow (reading r 0)) (reading r 1)) (reading r 2)
  change (representative high raw == 258) = _
  rw [code258_rows,row 0,row 1,row 2]
  change (observeRow high seed (y + (-1)) == 2 && observeRow high seed (y+0) == 2 &&
    observeRow high seed (y+1) == 0) = _
  rw [Int.add_neg_eq_sub,Int.add_zero]

/-- An input-row word is a fragment with two-row ports at both ends. -/
def playRows (high : Bool) : RowSeam → List Row5 → List Row3 × RowSeam
  | seam, [] => ([],seam)
  | (a,b), c::rest =>
    let after := playRows high (b,c) rest
    (middleRow high a b c :: after.1, after.2)

theorem playRows_length (high : Bool) (start : RowSeam) (fill : List Row5) :
    (playRows high start fill).1.length = fill.length := by
  induction fill generalizing start with
  | nil => rfl
  | cons c rest ih =>
    rcases start with ⟨a,b⟩
    simp [playRows,ih]

theorem playRows_append (high : Bool) (start : RowSeam) (a b : List Row5) :
    playRows high start (a++b) =
      let first := playRows high start a
      let second := playRows high first.2 b
      (first.1 ++ second.1, second.2) := by
  induction a generalizing start with
  | nil => rfl
  | cons c rest ih =>
    rcases start with ⟨p,q⟩
    simp [playRows,ih]

def RowFits (seed : Config) (base : Int) (rows : List Row5) : Prop :=
  ∀ i : Fin rows.length, inputRow seed (base + (i.val : Int)) = rows[i.val]

def layRows (base : Int) (rows : List Row5) : Config :=
  fun p => if base ≤ p.2 ∧ -2 ≤ p.1 ∧ p.1 ≤ 2 then
    (rows[(p.2-base).toNat]?.getD 0).val.testBit (p.1+2).toNat
  else false

theorem layRows_fits (base : Int) (rows : List Row5) : RowFits (layRows base rows) base rows := by
  intro i
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases inside : j < 5
  · let k : Fin 5 := ⟨j,inside⟩
    rw [inputRow_reads _ _ k]
    have height : (base+(i.val : Int)-base).toNat = i.val := by omega
    have wide : ((j : Int)-2+2).toNat = j := by omega
    have bound : base ≤ base+(i.val : Int) ∧ -2 ≤ (j : Int)-2 ∧ (j : Int)-2 ≤ 2 := by omega
    simp only [layRows,Prod.fst,Prod.snd,show k.val = j from rfl,if_pos bound,height,wide,
      List.getElem?_eq_getElem i.isLt,Option.getD_some]
  · have large : 2^5 ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inputRow _ _).isLt large),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le rows[i.val].isLt large)]

/-- Concrete plane evolution realizes every output row in the fragment. -/
theorem playRows_observe (high : Bool) (seed : Config) (base : Int) (start : RowSeam) (fill : List Row5)
    (valid : RowFits seed base (start.1 :: start.2 :: fill)) :
    ∀ (i : Nat) (inside : i < fill.length),
      observeRow high seed (base+(i : Int)+1) =
        (playRows high start fill).1[i]'(playRows_length high start fill ▸ inside) := by
  induction fill generalizing start base with
  | nil => intro i inside; simp at inside
  | cons c rest ih =>
    rcases start with ⟨a,b⟩
    intro i inside
    cases i with
    | zero =>
      rw [observeRow_local]
      have r0 := valid ⟨0,by simp⟩
      have r1 := valid ⟨1,by simp⟩
      have r2 := valid ⟨2,by simp⟩
      change inputRow seed (base + (0 : Nat)) = a at r0
      change inputRow seed (base + (1 : Nat)) = b at r1
      change inputRow seed (base + (2 : Nat)) = c at r2
      simp only [Int.natCast_zero,Int.add_zero,Int.add_sub_cancel] at r0 ⊢
      change inputRow seed (base+1) = b at r1
      change inputRow seed (base+2) = c at r2
      rw [r0,r1,show base+1+1 = base+2 by omega,r2]
      rfl
    | succ i =>
      have sub : RowFits seed (base+1) (b::c::rest) := by
        intro j
        have eq := valid ⟨j.val+1,by simpa only [List.length_cons] using Nat.succ_lt_succ j.isLt⟩
        have whereAt : base+(↑(j.val+1) : Int) = (base+1)+j.val := by omega
        simpa only [whereAt,List.getElem_cons_succ] using eq
      have leftAt : base+((i+1 : Nat) : Int)+1 = (base+1)+(i : Int)+1 := by omega
      rw [leftAt]
      exact ih (base+1) (b,c) sub i (by simpa only [List.length_cons] using Nat.lt_of_succ_lt_succ inside)

/-- Certificates record only a filling and the two exposed rows. -/
structure RowFragment (high : Bool) (entry exit : RowSeam) (word : List Row3) where
  fill : List Row5
  checked : playRows high entry fill = (word,exit)

def RowFragment.attach {high : Bool} {entry middle exit : RowSeam} {first second : List Row3}
    (a : RowFragment high entry middle first) (b : RowFragment high middle exit second) :
    RowFragment high entry exit (first++second) where
  fill := a.fill++b.fill
  checked := by
    rw [playRows_append,a.checked]
    change (first ++ (playRows high middle b.fill).1,(playRows high middle b.fill).2) = _
    rw [b.checked]

theorem RowFragment.at {high : Bool} {entry exit : RowSeam} {word : List Row3}
    (fr : RowFragment high entry exit word) (seed : Config) (base : Int)
    (valid : RowFits seed base (entry.1 :: entry.2 :: fr.fill)) (i : Nat) (inside : i < word.length) :
    observeRow high seed (base+(i : Int)+1) = word[i] := by
  have len := playRows_length high entry fr.fill
  rw [fr.checked] at len
  have reads := playRows_observe high seed base entry fr.fill valid i (len ▸ inside)
  simpa only [fr.checked] using reads

end CVLab.StencilCompletion

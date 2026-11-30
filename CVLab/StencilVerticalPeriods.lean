import CVLab.StencilVerticalReadout
import CVLab.LocalReadoutPeriods

namespace CVLab.StencilCompletion

private def atRow (rows : List Row5) (i : Nat) : Row5 := rows[i]?.getD 0

private def rowAdd (a b : Row5) : Row5 := (rowWord a ^^^ rowWord b).toFin

private theorem unpackRows_add (n : Nat) (a b : BitVec (5*n)) :
    unpackRows n (a ^^^ b) = List.zipWith rowAdd (unpackRows n a) (unpackRows n b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unpackRows,BitVec.extractLsb'_xor,List.zipWith_cons_cons,ih,rowAdd,rowWord,
      BitVec.ofFin_toFin]

private theorem atRow_add (n i : Nat) (a b : BitVec (5*n)) :
    atRow (unpackRows n (a ^^^ b)) i =
      rowAdd (atRow (unpackRows n a) i) (atRow (unpackRows n b) i) := by
  unfold atRow
  rw [unpackRows_add,List.getElem?_zipWith]
  by_cases bound : i < n
  · simp only [List.getElem?_eq_getElem (unpackRows_length n a ▸ bound),
      List.getElem?_eq_getElem (unpackRows_length n b ▸ bound),Option.getD_some]
  · have beyond : n ≤ i := by omega
    have boundA : (unpackRows n a).length ≤ i := by simpa only [unpackRows_length] using beyond
    have boundB : (unpackRows n b).length ≤ i := by simpa only [unpackRows_length] using beyond
    rw [List.getElem?_eq_none boundA,List.getElem?_eq_none boundB]
    rfl

def localTriple (rows : List Row5) (i : Nat) : BitVec 15 :=
  rowWord (atRow rows (i+2)) ++ rowWord (atRow rows (i+1)) ++ rowWord (atRow rows i)

def readLocalTriple {n : Nat} (i : Nat) (input : BitVec (5*n)) : BitVec 15 :=
  localTriple (unpackRows n input) i

theorem readLocalTriple_xor {n : Nat} (i : Nat) (input delta : BitVec (5*n)) :
    readLocalTriple (n := n) i (input ^^^ delta) =
      readLocalTriple (n := n) i input ^^^ readLocalTriple (n := n) i delta := by
  simp only [readLocalTriple,localTriple,atRow_add,rowAdd,rowWord,BitVec.ofFin_toFin,← BitVec.xor_append]

def tripleOutput (high : Bool) (triple : BitVec 15) : Row3 :=
  match unpackRows 3 triple with
  | [a,b,c] => middleRow high a b c
  | _ => 0

private theorem localTriple_output (high : Bool) (rows : List Row5) (i : Nat) :
    tripleOutput high (localTriple rows i) =
      middleRow high (atRow rows i) (atRow rows (i+1)) (atRow rows (i+2)) := by
  let a := atRow rows i
  let b := atRow rows (i+1)
  let c := atRow rows (i+2)
  have packed : unpackRows 3 (rowWord c ++ rowWord b ++ rowWord a) = [a,b,c] := by
    have rowZero : (0 : BitVec 0) ++ rowWord c = rowWord c := by
      apply BitVec.eq_of_getLsbD_eq
      intro bit bound
      have five : bit < 5 := bound
      rw [BitVec.getLsbD_append,if_pos five]
    simpa only [packRowList,rowZero] using unpackRows_pack [a,b,c]
  change (match unpackRows 3 (rowWord c ++ rowWord b ++ rowWord a) with
    | [a,b,c] => middleRow high a b c
    | _ => 0) = _
  rw [packed]

private theorem playRows_atTriple (high : Bool) (entry : RowSeam) (fill : List Row5)
    (i : Nat) (inside : i < fill.length) :
    (playRows high entry fill).1[i]'(playRows_length high entry fill ▸ inside) =
      tripleOutput high (localTriple (entry.1::entry.2::fill) i) := by
  rw [localTriple_output]
  induction fill generalizing entry i with
  | nil => simp at inside
  | cons c tail ih =>
    rcases entry with ⟨a,b⟩
    cases i with
    | zero => rfl
    | succ i =>
      have bound : i < tail.length := Nat.lt_of_succ_lt_succ inside
      simpa only [playRows,List.getElem_cons_succ,atRow,List.getElem?_cons_succ] using
        ih (b,c) i bound

private theorem packedLocal_spec (high : Bool) (word : List Row3)
    (input : BitVec (5*(word.length+2))) :
    packedSuccess high word input = true ↔ ∀ i : Fin word.length,
      tripleOutput high (readLocalTriple (n := word.length+2) i.val input) = word[i.val] := by
  let rows := unpackRows (word.length+2) input
  have length : rows.length = word.length+2 := unpackRows_length _ _
  revert length
  change rows.length = word.length+2 →
    ((match rows with
      | a::b::fill => (playRows high (a,b) fill).1 == word
      | _ => false) = true ↔ ∀ i : Fin word.length, tripleOutput high (localTriple rows i.val) = word[i.val])
  cases rows with
  | nil => simp
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b fill =>
      intro length
      have same : fill.length = word.length := by
        simpa only [List.length_cons,Nat.add_right_cancel_iff] using length
      simp only [beq_iff_eq]
      constructor
      · intro eq i
        have inside : i.val < fill.length := by rw [same]; exact i.isLt
        have reads := playRows_atTriple high (a,b) fill i.val inside
        exact reads.symm.trans (by simp only [eq])
      · intro reads
        apply List.ext_getElem ((playRows_length high (a,b) fill).trans same)
        intro i _ bound
        have inside : i < fill.length := by rw [same]; exact bound
        exact (playRows_atTriple high (a,b) fill i inside).trans (reads ⟨i,bound⟩)

/-- The global XOR period test reduces to the extendable three-row
    projections, and applies even when the preimage count is even. -/
theorem packedPeriod_iff (high : Bool) (word : List Row3) (delta : BitVec (5*(word.length+2))) :
    (∀ input, packedSuccess high word (input ^^^ delta) = packedSuccess high word input) ↔
      ∀ (i : Fin word.length) (triple : BitVec 15),
        Extendable (fun input => packedSuccess high word input = true) (readLocalTriple (n := word.length+2) i.val) triple →
        Extendable (fun input => packedSuccess high word input = true) (readLocalTriple (n := word.length+2) i.val)
          (triple ^^^ readLocalTriple (n := word.length+2) i.val delta) :=
  localReadout_xor_iff (packedSuccess high word) (fun (i : Fin word.length) => readLocalTriple (n := word.length+2) i.val)
    (fun i triple => tripleOutput high triple = word[i.val]) (packedLocal_spec high word)
    (fun i input shift => readLocalTriple_xor (n := word.length+2) i.val input shift) delta

end CVLab.StencilCompletion

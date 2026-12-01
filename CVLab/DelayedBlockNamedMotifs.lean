import CVLab.DelayedBlockIndependentGraphs

namespace CVLab.DelayedBlocks.Dense.Named.Motifs

open IndexedStrips.Tight2 (Block)
open IndependentEncoding (Row matrix read_col)

inductive Piece (n : Nat)
  | east (a b : Fin n)
  | north (a b : Fin n)
  | solo (a : Fin n)

def Piece.row : Piece n → Nat → Row n
  | .east a b,0 => (some a,some b)
  | .north a _,0 => (some a,none)
  | .north _ b,1 => (some b,none)
  | .solo a,0 => (some a,none)
  | _,_ => (none,none)

def rows (pieces : Array (Piece n)) : Array (Row n) :=
  Array.ofFn fun i : Fin (3*pieces.size) =>
    (pieces[i.val/3]'(by have := i.isLt; omega)).row (i.val%3)

def placements (pieces : Array (Piece n)) : Matrix (Option (Fin n)) :=
  matrix (rows pieces)

private theorem shape (pieces : Array (Piece n)) :
    (placements pieces).rows = 3*pieces.size ∧ (placements pieces).cols = 2 := by
  simp [placements,matrix,rows]

theorem read_nat (pieces : Array (Piece n)) (j i : Nat) (hr : j < 3*pieces.size) (hc : i < 2) :
    (placements pieces).get none ((j : Int),(i : Int)) =
      let row := (pieces[j/3]'(by omega)).row (j%3)
      if i = 0 then row.1 else row.2 := by
  unfold placements
  have bound : j < (rows pieces).size := by simpa [rows] using hr
  rw [read_col _ j bound i hc]
  simp [rows,Array.getElem_ofFn]

private theorem some_inside (pieces : Array (Piece n)) (p : Block) (k : Fin n)
    (found : (placements pieces).get none p = some k) :
    0 ≤ p.1 ∧ p.1 < (3*pieces.size : Nat) ∧ 0 ≤ p.2 ∧ p.2 < 2 := by
  by_cases h : (placements pieces).Inside p
  · simpa only [Matrix.Inside,(shape pieces).1,(shape pieces).2] using h
  · rw [Matrix.get_outside _ _ _ h] at found
    contradiction

private theorem horizontal_piece (piece : Piece n) (r : Nat) (a b : Fin n)
    (found : piece.row r = (some a,some b)) : piece = .east a b := by
  cases r with
  | zero => cases piece <;> simp_all [Piece.row]
  | succ r => cases r <;> cases piece <;> simp_all [Piece.row]

theorem east_exact (pieces : Array (Piece n)) (a b : Fin n) :
    (a,b) ∈ Placement.edges (placements pieces) (fun p => (p.1,p.2+1)) ↔ .east a b ∈ pieces := by
  rw [Placement.mem_edges]
  constructor
  · rintro ⟨⟨j,i⟩,fst,snd⟩
    have ⟨j0,j1,i0,_⟩ := some_inside pieces (j,i) a fst
    have bound := (some_inside pieces (j,i+1) b snd).2.2.2
    have col : i = 0 := by dsimp only at i0 bound; omega
    subst i
    have row : j.toNat < 3*pieces.size := by dsimp only at j0 j1; omega
    have cast : (j.toNat : Int) = j := Int.toNat_of_nonneg j0
    change (placements pieces).get none (j,0) = _ at fst
    change (placements pieces).get none (j,1) = _ at snd
    rw [← cast,← show ((0 : Nat) : Int) = 0 by rfl,read_nat pieces _ 0 row (by decide)] at fst
    rw [← cast,← show ((1 : Nat) : Int) = 1 by rfl,read_nat pieces _ 1 row (by decide)] at snd
    dsimp only at fst snd
    have rowReads : (pieces[j.toNat/3]'(by omega)).row (j.toNat%3) = (some a,some b) :=
      Prod.ext fst snd
    exact Array.mem_iff_getElem.mpr ⟨_,by omega,horizontal_piece _ _ _ _ rowReads⟩
  · intro listed
    obtain ⟨idx,bound,item⟩ := Array.mem_iff_getElem.mp listed
    have row : 3*idx < 3*pieces.size := by omega
    refine ⟨(((3*idx : Nat) : Int),0),?_,?_⟩
    · rw [← show ((0 : Nat) : Int) = 0 by rfl,read_nat pieces _ 0 row (by decide)]
      simp [show 3*idx/3 = idx by omega,show 3*idx%3 = 0 by omega,item,Piece.row]
    · change (placements pieces).get none (((3*idx : Nat) : Int),1) = _
      rw [← show ((1 : Nat) : Int) = 1 by rfl,read_nat pieces _ 1 row (by decide)]
      simp [show 3*idx/3 = idx by omega,show 3*idx%3 = 0 by omega,item,Piece.row]

private theorem vertical_rows (p q : Piece n) (r i : Nat) (a b : Fin n) (inR : r < 3)
    (one : (if i = 0 then (p.row r).1 else (p.row r).2) = some a)
    (two : (if i = 0 then (q.row ((r+1)%3)).1 else (q.row ((r+1)%3)).2) = some b)
    (same : r = 0 ∨ r = 1 → p = q) : p = .north a b := by
  have residues : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  rcases residues with rfl|rfl|rfl
  · have equal := same (.inl rfl)
    subst q
    cases p <;> by_cases h : i = 0 <;> simp_all [Piece.row]
  · cases q <;> by_cases h : i = 0 <;> simp_all [Piece.row]
  · cases p <;> by_cases h : i = 0 <;> simp_all [Piece.row]


theorem north_exact (pieces : Array (Piece n)) (a b : Fin n) :
    (a,b) ∈ Placement.edges (placements pieces) (fun p => (p.1+1,p.2)) ↔ .north a b ∈ pieces := by
  rw [Placement.mem_edges]
  constructor
  · rintro ⟨⟨j,i⟩,fst,snd⟩
    have ⟨j0,j1,i0,i1⟩ := some_inside pieces (j,i) a fst
    have bound : j+1 < (3*pieces.size : Nat) := (some_inside pieces (j+1,i) b snd).2.1
    let r := j.toNat
    let c := i.toNat
    have row : r < 3*pieces.size := by dsimp only [r] at *; omega
    have next : r+1 < 3*pieces.size := by dsimp only [r] at *; omega
    have col : c < 2 := by dsimp only [c] at *; omega
    have jc : (r : Int) = j := Int.toNat_of_nonneg j0
    have ic : (c : Int) = i := Int.toNat_of_nonneg i0
    have nc : ((r+1 : Nat) : Int) = j+1 := by rw [Int.natCast_add,jc]; rfl
    change (placements pieces).get none (j,i) = some a at fst
    change (placements pieces).get none (j+1,i) = some b at snd
    rw [← jc,← ic,read_nat _ _ _ row col] at fst
    rw [← nc,← ic,read_nat _ _ _ next col] at snd
    have sameR : (r+1)%3 = (r%3+1)%3 := by omega
    dsimp only at fst snd
    rw [sameR] at snd
    let p := pieces[r/3]'(by omega)
    let q := pieces[(r+1)/3]'(by omega)
    have same : r%3 = 0 ∨ r%3 = 1 → p = q := by
      intro residue
      have item : (r+1)/3 = r/3 := by omega
      simp [p,q,item]
    exact Array.mem_iff_getElem.mpr ⟨r/3,by omega,vertical_rows p q _ _ a b (by omega) fst snd same⟩
  · intro listed
    obtain ⟨idx,bound,item⟩ := Array.mem_iff_getElem.mp listed
    have row : 3*idx < 3*pieces.size := by omega
    have next : 3*idx+1 < 3*pieces.size := by omega
    refine ⟨(((3*idx : Nat) : Int),0),?_,?_⟩
    · rw [← show ((0 : Nat) : Int) = 0 by rfl,read_nat pieces _ 0 row (by decide)]
      simp [show 3*idx/3 = idx by omega,show 3*idx%3 = 0 by omega,item,Piece.row]
    · change (placements pieces).get none (((3*idx : Nat) : Int)+1,0) = _
      rw [← show ((3*idx+1 : Nat) : Int) = ((3*idx : Nat) : Int)+1 by simp,
        ← show ((0 : Nat) : Int) = 0 by rfl,read_nat pieces _ 0 next (by decide)]
      simp [show (3*idx+1)/3 = idx by omega,show (3*idx+1)%3 = 1 by omega,item,Piece.row]

theorem solo_read {pieces : Array (Piece n)} (i : Fin pieces.size) (a : Fin n)
    (found : pieces[i.val] = .solo a) :
    (placements pieces).get none (((3*i.val : Nat) : Int),0) = some a := by
  have row : 3*i.val < 3*pieces.size := by have := i.isLt; omega
  rw [← show ((0 : Nat) : Int) = 0 by rfl,read_nat pieces _ 0 row (by decide)]
  simp [show 3*i.val/3 = i.val by omega,show 3*i.val%3 = 0 by omega,found,Piece.row]

end CVLab.DelayedBlocks.Dense.Named.Motifs

import CVLab.DelayedBlockSeparatorPrograms

namespace CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding.Book

open NamedSeparatorGlue (Expression Catalog boundaryCode)
open NamedTreeCounts (Code)
open TreeEncoding (weight)

/-- An arm visits one private name between named endpoints zero and one. -/
def arm : Expression 2 1 2 :=
  .hide (.combine (.edge 0 2) (.edge 2 1))

def arms : (pages : Nat) → Expression 2 pages (2*pages)
  | 0 => .empty
  | n+1 => .combine (arms n) arm

/-- Each occurrence of this closing edge has identical endpoints and a fresh ticket. -/
def closingEdges : (copies : Nat) → Expression 2 0 copies
  | 0 => .empty
  | n+1 => .combine (closingEdges n) (.edge 1 0)

def shape (pages copies : Nat) : Expression 2 (pages+0) (2*pages+copies) :=
  .combine (arms pages) (closingEdges copies)

private theorem closing_ports (copies : Nat) (w : Fin d → Fin d → Nat) (i : Fin copies) :
    (((closingEdges copies).piece w i).source,((closingEdges copies).piece w i).target) =
      (.inl 1,.inl 0) := by
  induction copies with
  | zero => exact i.elim0
  | succ copies prior =>
    cases i using Fin.addCases with
    | left j =>
      have lifted := congrArg (fun x => (NamedSeparatorGlue.intoLeft 0 x.1,NamedSeparatorGlue.intoLeft 0 x.2)) (prior j)
      simpa only [closingEdges,Expression.piece,NamedSeparatorGlue.combine,Fin.addCases_left,
        NamedSeparatorGlue.Edge.map] using lifted
    | right _ => simp only [closingEdges,Expression.piece,NamedSeparatorGlue.combine,Fin.addCases_right,
        NamedSeparatorGlue.Edge.map,NamedSeparatorGlue.edge]
                 rfl

theorem closing_edge_read (pages copies : Nat) (i : Fin copies) :
    (edges (shape pages copies))[(edgeIndex (shape pages copies) (i.natAdd (2*pages))).val] = (1,0) := by
  rw [edge_read _ false]
  have ports :
      (((shape pages copies).piece (weight false) (i.natAdd (2*pages))).source,
        ((shape pages copies).piece (weight false) (i.natAdd (2*pages))).target) =
        (.inl 1,.inl 0) := by
    simp only [shape,Expression.piece,NamedSeparatorGlue.combine,Fin.addCases_right,NamedSeparatorGlue.Edge.map]
    exact congrArg (fun x => (NamedSeparatorGlue.intoRight pages x.1,NamedSeparatorGlue.intoRight pages x.2))
      (closing_ports copies (weight false) i)
  have wes := congrArg Prod.fst ports
  have eas := congrArg Prod.snd ports
  dsimp only at *
  rw [wes,eas]
  apply Prod.ext
  · apply Fin.ext
    change 1 = 1 % (2+(pages+0))
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · apply Fin.ext
    rfl

private theorem weight_eq (full : Bool) (x y : Fin 2) :
    weight full x y = if x == 1 && y == 1 then 0 else if x == 0 && y == 0 && full then 2 else 1 := by
  cases full <;> decide +revert

private theorem tableArm (w : Fin 2 → Fin 2 → Nat) (b : Fin 2 → Fin 2) :
    (arm.compile w).countAt b = w (b 0) 0 * w 0 (b 1) + w (b 0) 1 * w 1 (b 1) := by
  simp only [arm,Expression.compile,Catalog.countAt_hide,Catalog.countAt_combine,Catalog.countAt_edge]
  have first (k : Fin 2) : Fin.lastCases k b (0 : Fin 3) = b 0 :=
    Fin.lastCases_castSucc (i := (0 : Fin 2))
  have second (k : Fin 2) : Fin.lastCases k b (1 : Fin 3) = b 1 :=
    Fin.lastCases_castSucc (i := (1 : Fin 2))
  simp only [first,second,show (2 : Fin 3) = Fin.last 2 from rfl,Fin.lastCases_last,
    WeightedChoiceCode.total,Nat.add_zero]
  rfl

private theorem tableArms (w : Fin 2 → Fin 2 → Nat) (b : Fin 2 → Fin 2) (n : Nat) :
    ((arms n).compile w).countAt b = (w (b 0) 0 * w 0 (b 1) + w (b 0) 1 * w 1 (b 1)) ^ n := by
  induction n with
  | zero => exact Catalog.countAt_empty _
  | succ n prior =>
    simp only [arms,Expression.compile,Catalog.countAt_combine,prior,tableArm,Nat.pow_succ]

private theorem tableClosing (w : Fin 2 → Fin 2 → Nat) (b : Fin 2 → Fin 2) (copies : Nat) :
    ((closingEdges copies).compile w).countAt b = (w (b 1) (b 0)) ^ copies := by
  induction copies with
  | zero => exact Catalog.countAt_empty _
  | succ n prior =>
    simp only [closingEdges,Expression.compile,Catalog.countAt_combine,Catalog.countAt_edge,prior,Nat.pow_succ]

private def pair (s t : Fin 2) (i : Fin 2) : Fin 2 := if i = 0 then s else t

private theorem pair_rank (s t : Fin 2) : ((boundaryCode 2 2).rank (pair s t)).val = 2*s.val+t.val := by
  change ((0 + s.val)*2+t.val) = 2*s.val+t.val
  rw [Nat.zero_add,Nat.mul_comm]

private theorem pair_at (s t : Fin 2) :
    (boundaryCode 2 2).unrank ⟨2*s.val+t.val,by have a := s.isLt; have b := t.isLt; omega⟩ = pair s t := by
  have same : (⟨2*s.val+t.val,by have a := s.isLt; have b := t.isLt; omega⟩ : Fin (2^2)) =
      (boundaryCode 2 2).rank (pair s t) := Fin.ext (pair_rank s t).symm
  rw [same,Code.left_inv]

private theorem fourBoundaries {P : NamedSeparatorGlue.Piece 2 2 r m} (c : Catalog P) :
    c.close.count = c.countAt (pair 0 0) + c.countAt (pair 0 1) +
      c.countAt (pair 1 0) + c.countAt (pair 1 1) := by
  rw [Catalog.close_count]
  have s00 : (boundaryCode 2 2).unrank (0 : Fin 4) = pair 0 0 := pair_at 0 0
  have s01 : (boundaryCode 2 2).unrank (1 : Fin 4) = pair 0 1 := pair_at 0 1
  have s10 : (boundaryCode 2 2).unrank (2 : Fin 4) = pair 1 0 := pair_at 1 0
  have s11 : (boundaryCode 2 2).unrank (3 : Fin 4) = pair 1 1 := pair_at 1 1
  change c.countAt ((boundaryCode 2 2).unrank 0) + (c.countAt ((boundaryCode 2 2).unrank 1) +
    (c.countAt ((boundaryCode 2 2).unrank 2) + (c.countAt ((boundaryCode 2 2).unrank 3) + 0))) = _
  rw [s00,s01,s10,s11]
  omega

/-- The shared edge appears once by default. Deliberately adding parallel copies
    multiplies only their own local choices. -/
def count (full : Bool) (pages copies : Nat) : Nat :=
  let a := if full then 2 else 1
  (a*a+1)^pages * a^copies + 2*a^pages + if copies = 0 then 1 else 0

theorem closed_count (full : Bool) (pages copies : Nat) :
    ((shape pages copies).compile (weight full)).close.count = count full pages copies := by
  rw [fourBoundaries]
  simp only [shape,Expression.compile,Catalog.countAt_combine,tableArms,tableClosing]
  have zero0 (t : Fin 2) : pair 0 t 0 = 0 := rfl
  have zero1 (t : Fin 2) : pair 1 t 0 = 1 := rfl
  have one0 (s : Fin 2) : pair s 0 1 = 0 := rfl
  have one1 (s : Fin 2) : pair s 1 1 = 1 := rfl
  simp only [zero0,zero1,one0,one1,weight_eq]
  cases full <;> cases copies <;> simp [count,Nat.pow_succ,Nat.mul_comm,Nat.mul_left_comm] <;> omega

theorem high_count (pages copies : Nat) : (highCatalog (shape pages copies)).count = count false pages copies :=
  closed_count false pages copies

theorem life_count (pages copies : Nat) : (lifeCatalog (shape pages copies)).count = count true pages copies :=
  closed_count true pages copies

theorem high_duplicate (pages : Nat) : count false pages 2 = count false pages 1 := by
  simp [count]

theorem life_duplicate (pages : Nat) : count true pages 2 = count true pages 1 + 2*5^pages := by
  simp [count]
  omega

end CVLab.DelayedBlocks.Dense.Named.SeparatorEncoding.Book

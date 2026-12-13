import CVLab.FrontSixthMaskGlue
import CVLab.FrontSixthMaskLex

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

open ContiguousSeam.CountTransfer

variable {n m : Nat} {x y z u v : Nat → Bool}

/-- Compare through both bits of the shared pair before consulting the
    suffix. No hypothesis is needed on the competitor z. -/
theorem lex_paste_iff (eq : edgeBits x n = edgeBits y 0) :
    Lex (n+m) (pasteAt n x y) z ↔
      Lex n x z ∧ ((∀ i < n+2, x i = z i) → Lex m y (tailAt n z)) := by
  have left := paste_left eq
  have right (i : Nat) : pasteAt n x y (n+i) = y i := congrFun (tail_paste n x y) i
  constructor
  · intro all
    constructor
    · intro i hi prior on
      exact all i (by omega) (fun j hj => (left j (by omega)).trans (prior j hj))
        ((left i hi).trans on)
    · intro same i hi prior on
      refine all (n+i) (by omega) ?_ ((right i).trans on)
      intro j hj
      by_cases e : j < n
      · exact (left j (by omega)).trans (same j (by omega))
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
      exact (right k).trans (prior k (by omega))
  · rintro ⟨front,back⟩ i hi prior on
    have same (j : Nat) (hj : j < n+2) (early : j < i) :=
      (left j hj).symm.trans (prior j early)
    by_cases e : i < n+2
    · exact front i e (fun j h => same j (by omega) h) ((left i e).symm.trans on)
    have tail := back (fun j h => same j h (by omega))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show n ≤ i by omega)
    exact tail k (by omega) (fun j h => (right j).symm.trans (prior (n+j) (by omega)))
      ((right k).symm.trans on)

/-- A deterministic prefix solver returns one input for each exit pair.
    Distinct pairs therefore compare entirely on the left. Equal pairs
    reduce the comparison to the suffix. -/
theorem lex_paste_compare (a : edgeBits x n = edgeBits y 0) (b : edgeBits u n = edgeBits v 0)
    (det : edgeBits x n = edgeBits u n → x = u) :
    Lex (n+m) (pasteAt n x y) (pasteAt n u v) ↔
      if edgeBits x n = edgeBits u n then Lex m y v else Lex n x u := by
  rw [lex_paste_iff a,tail_paste]
  have left := paste_left b
  split
  · rename_i same
    have agree (i : Nat) (hi : i < n+2) : x i = pasteAt n u v i :=
      (congrFun (det same) i).trans (left i hi).symm
    exact ⟨fun h => h.2 agree,fun h => ⟨fun i hi _ on => (agree i hi).symm.trans on,fun _ => h⟩⟩
  · rename_i different
    constructor
    · intro h i hi prior on
      exact (left i hi).symm.trans
        (h.1 i hi (fun j hj => (prior j hj).trans (left j (by omega)).symm) on)
    · intro h
      constructor
      · intro i hi prior on
        exact (left i hi).trans (h i hi (fun j hj => (prior j hj).trans (left j (by omega))) on)
      · intro agree
        have same (i : Nat) (hi : i < n+2) := (agree i hi).trans (left i hi)
        exact False.elim (different (Prod.ext (same n (by omega)) (same (n+1) (by omega))))

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain

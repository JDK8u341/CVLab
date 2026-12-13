import CVLab.FrontSixthMaskEngine

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Models

open ContiguousSeam.CountTransfer (Pair edgeBits)

private theorem fits_iff {m : List Bool} {l r : Pair} {x y : Nat → Bool}
    (eq : ∀ i < m.length+2, x i = y i) : Fits m l r x ↔ Fits m l r y := by
  have edge (i : Nat) (le : i ≤ m.length) : edgeBits x i = edgeBits y i :=
    Prod.ext (eq i (by omega)) (eq (i+1) (by omega))
  rw [Fits,Fits,edge 0 (Nat.zero_le _),edge m.length (Nat.le_refl _),valid_congr m eq]

private theorem lex_iff {n : Nat} {x y u v : Nat → Bool}
    (left : ∀ i < n+2, x i = u i) (right : ∀ i < n+2, y i = v i) :
    Lex n x y ↔ Lex n u v := by
  have weak {f g : Nat → Bool} (h : ∀ i < n+2, f i = g i) : Lex n f g :=
    fun i hi _ on => (h i hi).symm.trans on
  exact ⟨fun h => (weak (fun i hi => (left i hi).symm)).trans (h.trans (weak right)),
    fun h => (weak left).trans (h.trans (weak (fun i hi => (right i hi).symm)))⟩

/-- Replace the query implementation and its visit budget. Only the
    bits at valid positions of accepted endpoints affect the order table. -/
theorem redirect {m : List Bool} {a : Engine} (h : a.Models m) (b : Reader)
    (length : b.len = a.data.len) (code : b.code = a.data.code) (budget : b.Bounded)
    (same : ∀ l r, a.data.accept l r = true → ∀ i, i < a.data.len+2 →
      (b.query l r i).1 = a.bits l r i) :
    ∃ p : Piece m, b.Implements p := by
  have size := h.len
  have accept := h.hit
  obtain ⟨p,impl⟩ := h
  have agree (l r : Pair) (ok : entry (table m) l r = true) :
      ∀ i < m.length+2, (b.query l r i).1 = (p.query l r i).1 := by
    intro i hi
    rw [same l r ((accept l r).trans ok) i (by rwa [size]),bits,impl.query l r ok]
  let updated : Piece m := {
    p with
    len := b.len
    depth := b.depth
    query := b.query
    length_eq := length.trans size
    visits := budget
    sound := fun l r ok => (fits_iff (agree l r ok)).mpr (p.sound l r ok)
    optimal := fun l r ok y valid =>
      (lex_iff (agree l r ok) (fun _ _ => rfl)).mpr (p.optimal l r ok y valid)
    ordered := fun l u v hu hv => (p.ordered l u v hu hv).trans
      (lex_iff (agree l u hu) (agree l v hv)).symm
  }
  exact ⟨updated,rfl,code.trans impl.code,rfl,fun _ _ _ => rfl⟩

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne.Chain.Engine.Models

import CVLab.NamedSeparatorRestrictions
import CVLab.NamedSeparatorWidth

namespace CVLab.NamedSeparatorGlue

open VertexMasks (PathChart Pins)

def updateFactor {d m : Nat} (base : EdgeFactors d m)
    (index : Fin m) (value : Fin d → Fin d → Nat) : EdgeFactors d m :=
  fun i => if i = index then value else base i

private theorem update_left_left (base : EdgeFactors d (m+l)) (index i : Fin m) (value : Fin d → Fin d → Nat) :
    updateFactor base (index.castAdd l) value (i.castAdd l) =
      updateFactor (fun j => base (j.castAdd l)) index value i := by
  simp only [updateFactor,Fin.ext_iff,Fin.castAdd,Fin.castLE]

private theorem update_left_right (base : EdgeFactors d (m+l)) (index : Fin m) (i : Fin l)
    (value : Fin d → Fin d → Nat) :
    updateFactor base (index.castAdd l) value (i.natAdd m) = base (i.natAdd m) := by
  have outside : i.natAdd m ≠ index.castAdd l := by
    intro eq
    have clash : m + i.val = index.val := congrArg Fin.val eq
    have := index.isLt
    omega
  simp [updateFactor,outside]

private theorem update_right_left (base : EdgeFactors d (m+l)) (index : Fin l) (i : Fin m)
    (value : Fin d → Fin d → Nat) :
    updateFactor base (index.natAdd m) value (i.castAdd l) = base (i.castAdd l) := by
  have outside : i.castAdd l ≠ index.natAdd m := by
    intro eq
    have clash : i.val = m + index.val := congrArg Fin.val eq
    have := i.isLt
    omega
  simp [updateFactor,outside]

private theorem update_right_right (base : EdgeFactors d (m+l)) (index i : Fin l)
    (value : Fin d → Fin d → Nat) :
    updateFactor base (index.natAdd m) value (i.natAdd m) =
      updateFactor (fun j => base (j.natAdd m)) index value i := by
  simp only [updateFactor,Fin.ext_iff,Fin.natAdd,Nat.add_left_cancel_iff]

/-- A typed closure for replacing one edge factor. The closure holds prepared siblings. -/
structure EdgePatch (e : Expression k r m) (base : EdgeFactors d m) (pins : Pins d r) (edge : Fin m) where
  apply : (new : Fin d → Fin d → Nat) → PathChart (P := e.pieceWith (updateFactor base edge new)) pins
  exact_compile : ∀ new, apply new = PathChart.compile e (updateFactor base edge new) pins

private theorem castChart_heq {P Q : Piece d k r m} (same : P = Q) (a : PathChart (P := P) pins) :
    HEq (same ▸ a : PathChart (P := Q) pins) a := by cases same; rfl

private theorem joinCompile_heq (a : Expression k r m) (b : Expression k s l) (pins : Pins d (r+s))
    {v v' : EdgeFactors d m} {w w' : EdgeFactors d l} (hv : v = v') (hw : w = w') :
    HEq (PathChart.join pins (PathChart.compile a v (fun j => pins (j.castAdd s)))
        (PathChart.compile b w (fun j => pins (j.natAdd r))))
      (PathChart.join pins (PathChart.compile a v' (fun j => pins (j.castAdd s)))
        (PathChart.compile b w' (fun j => pins (j.natAdd r)))) := by
  subst v' w'
  rfl

private def combiningLeft (a : Expression k r m) (b : Expression k s l) (base : EdgeFactors d (m+l))
    (pins : Pins d (r+s)) (index : Fin m)
    (patch : EdgePatch a (fun j => base (j.castAdd l)) (fun j => pins (j.castAdd s)) index) :
    EdgePatch (.combine a b) base pins (index.castAdd l) :=
  let sibling := PathChart.compile b (fun j => base (j.natAdd m)) (fun j => pins (j.natAdd r))
  let patched (new : Fin d → Fin d → Nat) :=
    PathChart.join pins (patch.apply new) sibling
  have type_eq (new : Fin d → Fin d → Nat) :
      NamedSeparatorGlue.combine (a.pieceWith (updateFactor (fun j => base (j.castAdd l)) index new))
        (b.pieceWith (fun j => base (j.natAdd m))) =
        (Expression.combine a b).pieceWith (updateFactor base (index.castAdd l) new) := by
    have hl := funext (fun i => (update_left_left base index i new).symm)
    have hr := funext (fun i => (update_left_right base index i new).symm)
    dsimp only [Expression.pieceWith]
    rw [hl,hr]
  ⟨fun new => type_eq new ▸ patched new,fun new => by
    have hl := funext (fun i => (update_left_left base index i new).symm)
    have hr := funext (fun i => (update_left_right base index i new).symm)
    apply eq_of_heq
    exact (castChart_heq _ _).trans (by
      unfold patched sibling
      rw [patch.exact_compile]
      exact joinCompile_heq a b pins hl hr)⟩

private def combiningRight (a : Expression k r m) (b : Expression k s l) (base : EdgeFactors d (m+l))
    (pins : Pins d (r+s)) (index : Fin l)
    (patch : EdgePatch b (fun j => base (j.natAdd m)) (fun j => pins (j.natAdd r)) index) :
    EdgePatch (.combine a b) base pins (index.natAdd m) :=
  let sibling := PathChart.compile a (fun j => base (j.castAdd l)) (fun j => pins (j.castAdd s))
  let patched (new : Fin d → Fin d → Nat) :=
    PathChart.join pins sibling (patch.apply new)
  have type_eq (new : Fin d → Fin d → Nat) :
      NamedSeparatorGlue.combine (a.pieceWith (fun j => base (j.castAdd l)))
        (b.pieceWith (updateFactor (fun j => base (j.natAdd m)) index new)) =
        (Expression.combine a b).pieceWith (updateFactor base (index.natAdd m) new) := by
    have hl := funext (fun i => (update_right_left base index i new).symm)
    have hr := funext (fun i => (update_right_right base index i new).symm)
    dsimp only [Expression.pieceWith]
    rw [hl,hr]
  ⟨fun new => type_eq new ▸ patched new,fun new => by
    have hl := funext (fun i => (update_right_left base index i new).symm)
    have hr := funext (fun i => (update_right_right base index i new).symm)
    apply eq_of_heq
    exact (castChart_heq _ _).trans (by
      unfold patched sibling
      rw [patch.exact_compile]
      exact joinCompile_heq a b pins hl hr)⟩

/-- Compile the off-path siblings once. Applying the result rebuilds the selected leaf and its ancestors. -/
def prepareEdgePatch (d : Nat) : (e : Expression k r m) → (w : EdgeFactors d m) → (p : Pins d r) →
    (edge : Fin m) → EdgePatch e w p edge
  | .empty,_,_,edge => edge.elim0
  | .edge a b,w,p,edge => ⟨fun new => PathChart.compile (.edge a b) (updateFactor w edge new) p,fun _ => rfl⟩
  | .combine a b,w,p,edge =>
    Fin.addCases (fun i => combiningLeft a b w p i (prepareEdgePatch d a (fun j => w (j.castAdd _))
      (fun j => p (j.castAdd _)) i))
      (fun i => combiningRight a b w p i (prepareEdgePatch d b (fun j => w (j.natAdd _))
        (fun j => p (j.natAdd _)) i)) edge
  | .introduce e,w,p,edge =>
    let child := prepareEdgePatch d e w p edge
    ⟨fun patch => (child.apply patch).reindex Fin.castSucc,fun patch => by
      dsimp only
      rw [child.exact_compile]
      rfl⟩
  | .reindex e names,w,p,edge =>
    let child := prepareEdgePatch d e w p edge
    ⟨fun patch => (child.apply patch).reindex names,fun patch => by
      dsimp only
      rw [child.exact_compile]
      rfl⟩
  | .hide e,w,p,edge =>
    let child := prepareEdgePatch d e w (fun j => p j.succ) edge
    ⟨fun patch => (child.apply patch).hide p,fun patch => by
      dsimp only
      rw [child.exact_compile]
      rfl⟩

def Expression.edgeRoute : Expression k r m → Fin m → Nat
  | .empty,i => i.elim0
  | .edge ..,_ => 1
  | .combine a b,i => Fin.addCases (fun j => a.edgeRoute j+1) (fun j => b.edgeRoute j+1) i
  | .introduce e,i | .reindex e _,i | .hide e,i => e.edgeRoute i+1

theorem Expression.edgeRoute_bound (e : Expression k r m) (i : Fin m) : e.edgeRoute i ≤ e.depth+1 := by
  induction e with
  | empty => exact i.elim0
  | edge => exact Nat.le_refl _
  | combine a b ha hb =>
    cases i using Fin.addCases
    · simp only [edgeRoute,Fin.addCases_left,depth]
      exact Nat.succ_le_succ (Nat.le_trans (ha _) (Nat.succ_le_succ (Nat.le_max_left _ _)))
    · simp only [edgeRoute,Fin.addCases_right,depth]
      exact Nat.succ_le_succ (Nat.le_trans (hb _) (Nat.succ_le_succ (Nat.le_max_right _ _)))
  | introduce e ih => exact Nat.succ_le_succ (ih i)
  | reindex e names ih => exact Nat.succ_le_succ (ih i)
  | hide e ih => exact Nat.succ_le_succ (ih i)

/-- Entry work in the off-path siblings and in one subsequent change, respectively.
    The root boundary closure, indexing and bit operations are outside the table model. -/
def Expression.edgeWork (d : Nat) : Expression k r m → Fin m → Nat × Nat
  | .empty,i => i.elim0
  | .edge ..,_ => (0,d^k)
  | .combine a b,i => Fin.addCases
      (fun j => let (shared,fresh) := a.edgeWork d j; (shared+b.entryWork d,fresh+d^k))
      (fun j => let (shared,fresh) := b.edgeWork d j; (shared+a.entryWork d,fresh+d^k)) i
  | .introduce e,i | .reindex e _,i => let (shared,fresh) := e.edgeWork d i; (shared,fresh+d^k)
  | .hide e,i => let (shared,fresh) := e.edgeWork d i; (shared,fresh+d^(k+1))

theorem Expression.edgeWork_partition (e : Expression k r m) (i : Fin m) (d : Nat) :
    (e.edgeWork d i).1 + (e.edgeWork d i).2 = e.entryWork d := by
  induction e with
  | empty => exact i.elim0
  | edge => simp [edgeWork,entryWork]
  | combine a b ha hb =>
    cases i using Fin.addCases with
    | left j =>
      simp only [edgeWork,Fin.addCases_left,entryWork]
      have := ha j
      omega
    | right j =>
      simp only [edgeWork,Fin.addCases_right,entryWork]
      have := hb j
      omega
  | introduce e ih | reindex e _ ih | hide e ih =>
    simp only [edgeWork,entryWork]
    rw [← Nat.add_assoc,ih]

end CVLab.NamedSeparatorGlue

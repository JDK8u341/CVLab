import CVLab.HickersonMarkerSearch
import CVLab.HickersonHorizontalSearch

namespace CVLab.Hickerson.MarkerSearch

open AdaptiveCellQueries NamedTreeCounts

private def anchor (corner : Point) {w h : Nat} (i : Fin (h*w)) : Point :=
  rectPoint corner (unrankPair i).2 (unrankPair i).1

private theorem anchor_inj (corner : Point) (i j : Fin (h*w))
    (same : anchor corner i = anchor corner j) : i=j := by
  have x := congrArg Prod.fst same
  have y := congrArg Prod.snd same
  simp only [anchor,rectPoint] at x y
  have pair : unrankPair i = unrankPair j :=
    Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa only [rankPair_unrankPair] using congrArg (fun (p : Fin h × Fin w) => rankPair p.1 p.2) pair

/-- Any rectangle of possible grammar origins already contains this hard
    family of translations of one known three-label word. -/
theorem rectangle_lower (corner : Point) (w h budget : Nat) (policy : Policy State Answer)
    (answer : Point → Answer)
    (injective : ∀ o p, answer o = answer p → o=p)
    (success : ∀ o, inRect corner w h o →
      (trace policy (alphabet.render o HorizontalSearch.word) policy.start budget).2 = some (answer o)) :
    h*w ≤ hitCapacity 25 budget := by
  let origin := anchor corner (h := h) (w := w)
  let family (i : Fin (h*w)) := shift (origin i) (finitePattern HorizontalSearch.cells)
  have exactPlane (i : Fin (h*w)) : family i = alphabet.render (origin i) HorizontalSearch.word := by
    change shift (origin i) (finitePattern HorizontalSearch.cells) = _
    rw [HorizontalSearch.cells,finite_wordCells,alphabet.render_shift]
    simp [add]
  have bound : ∀ q, (hits family q).length ≤ 25 := by
    intro q
    rw [← HorizontalSearch.cells_length]
    exact translated_hits _ origin (anchor_inj corner) q
  apply bounded_hits_capacity policy family (answer ∘ origin)
    (fun i j eq => anchor_inj corner i j (injective _ _ eq)) 25 bound budget
  intro i
  rw [exactPlane]
  apply success
  have x := (unrankPair i).2.isLt
  have y := (unrankPair i).1.isLt
  dsimp [inRect,origin,anchor,rectPoint]
  omega

theorem rectangle_plane_lower (corner : Point) (w h budget : Nat) (policy : Policy State Config)
    (success : ∀ o, inRect corner w h o →
      (trace policy (alphabet.render o HorizontalSearch.word) policy.start budget).2 =
        some (alphabet.render o HorizontalSearch.word)) :
    h*w ≤ 1+25*budget := by
  apply Nat.le_trans (rectangle_lower corner w h budget policy
    (fun o => alphabet.render o HorizontalSearch.word) ?_ success) (hitCapacity_linear 25 budget)
  intro o p same
  have eq := TopMarker.same_marker 0 0 [24,7] [24,7] HorizontalSearch.legal_word.1
    HorizontalSearch.legal_word.1 o p same
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  simp only [add] at x y
  exact Prod.ext (by omega) (by omega)

end CVLab.Hickerson.MarkerSearch

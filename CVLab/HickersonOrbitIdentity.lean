import CVLab.HickersonAnchoredIdentity
import CVLab.TravelingFrameAlgebra

namespace CVLab.Hickerson.OrbitIdentity

open TravelingFrameAlgebra (Frame act normal)

private def frameParts (f : Frame) : Point × Fin 3 :=
  let g := normal 3 (-1,0) f
  (g.offset,⟨g.clock.toNat,by have h := TravelingFrameAlgebra.normal_bounds 3 (by decide) (-1,0) f
                              change 0 ≤ g.clock ∧ g.clock < 3 at h
                              omega⟩)

/-- Apply no more than two local phase changes; the two-step case traverses
    the tail just once. An unchanged phase retains the original tail. -/
private def wordAt (head : Label) (tail : List Label) (k : Fin 3) : List Label :=
  if k = 0 then head::tail
  else if k = 1 then advance head :: tail.map advance
  else advance (advance head) :: tail.map (fun s => advance (advance s))

private def anchorAt (origin : Point) (head : Label) (k : Fin 3) : Point :=
  if k = 0 then origin
  else if k = 1 then add origin (anchorShift head)
  else add (add origin (anchorShift head)) (anchorShift (advance head))

/-- Canonical absolute anchor and current panel labels of a signed, translated word. -/
def normalize (origin : Point) (head : Label) (tail : List Label) (f : Frame) : Point × List Label :=
  let (offset,k) := frameParts f
  (add offset (anchorAt origin head k),wordAt head tail k)

private theorem threeCases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 :=
  (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k

private theorem wordAt_legal (head : Label) (tail : List Label) (legal : Legal head tail) (k : Fin 3) :
    ∃ a xs, wordAt head tail k = a::xs ∧ Legal a xs := by
  rcases threeCases k with rfl|rfl|rfl
  · exact ⟨head,tail,rfl,legal⟩
  · exact ⟨_,_,rfl,legal.advance head tail⟩
  · refine ⟨_,_,rfl,?_⟩
    simpa only [List.map_map,Function.comp_def] using
      (legal.advance head tail).advance (advance head) (tail.map advance)

theorem normalize_legal (origin : Point) (head : Label) (tail : List Label) (f : Frame) (legal : Legal head tail) :
    ∃ a xs, (normalize origin head tail f).2 = a::xs ∧ Legal a xs := wordAt_legal head tail legal (frameParts f).2

private theorem residual_render (origin : Point) (head : Label) (tail : List Label) (legal : Legal head tail)
    (k : Fin 3) : evolve life k.val (alphabet.render origin (head::tail)) =
      alphabet.render (anchorAt origin head k) (wordAt head tail k) := by
  rcases threeCases k with rfl|rfl|rfl
  · rfl
  · exact word_step head tail legal origin
  · change step life (step life (alphabet.render origin (head::tail))) = _
    rw [word_step head tail legal origin,word_step _ _ (legal.advance head tail)]
    simp only [anchorAt,wordAt,List.map_map,Function.comp_def]
    rfl

theorem normalize_exact (origin : Point) (head : Label) (tail : List Label) (f : Frame) (legal : Legal head tail) :
    act life 3 (-1,0) f (alphabet.render origin (head::tail)) =
      alphabet.render (normalize origin head tail f).1 (normalize origin head tail f).2 := by
  rw [TravelingFrameAlgebra.act_formula]
  change shift (normal 3 (-1,0) f).offset
    (evolve life (frameParts f).2.val (alphabet.render origin (head::tail))) = _
  rw [residual_render origin head tail legal (frameParts f).2,alphabet.render_shift]
  rfl

/-- The original words, anchors, extra translations and signed clocks may all
    differ. Equality of the finite pair decides equality of the infinite planes. -/
theorem orbit_eq_iff (o p : Point) (a b : Label) (xs ys : List Label) (f g : Frame)
    (ha : Legal a xs) (hb : Legal b ys) :
    act life 3 (-1,0) f (alphabet.render o (a::xs)) = act life 3 (-1,0) g (alphabet.render p (b::ys)) ↔
      normalize o a xs f = normalize p b ys g := by
  rw [normalize_exact o a xs f ha,normalize_exact p b ys g hb]
  obtain ⟨x,X,hx,legalX⟩ := normalize_legal o a xs f ha
  obtain ⟨y,Y,hy,legalY⟩ := normalize_legal p b ys g hb
  constructor
  · intro same
    rw [hx,hy] at same
    obtain ⟨origins,labels⟩ := (render_eq_iff_origin_word x y X Y legalX legalY _ _).mp same
    exact Prod.ext origins (hx.trans (labels.trans hy.symm))
  · intro same
    rw [same]

/-- An executable equality test on two finite source programs. -/
def sameOrbit (o p : Point) (a b : Label) (xs ys : List Label) (f g : Frame) : Bool :=
  normalize o a xs f == normalize p b ys g

theorem sameOrbit_exact (o p : Point) (a b : Label) (xs ys : List Label) (f g : Frame)
    (ha : Legal a xs) (hb : Legal b ys) :
    sameOrbit o p a b xs ys f g = true ↔
      act life 3 (-1,0) f (alphabet.render o (a::xs)) = act life 3 (-1,0) g (alphabet.render p (b::ys)) := by
  exact beq_iff_eq.trans (orbit_eq_iff o p a b xs ys f g ha hb).symm

end CVLab.Hickerson.OrbitIdentity

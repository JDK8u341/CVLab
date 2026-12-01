import CVLab.DelayedBlockDensePairs
import CVLab.TightRectangles

namespace CVLab.DelayedBlocks.Dense

open IndexedStrips (InStrip swapAxes)

private def widePhases : Bool → List Nat
  | false => [21,22,23,25]
  | true => [23,24,25,26,28]

private def tallPhases : Bool → List Nat
  | false => [19,25]
  | true => [20,21,22,27,29]

def spanX (high : Bool) (t : Nat) : Nat :=
  if (widePhases high).contains (phase high t).val then bandWidth high else bandWidth high-1

def spanY (high : Bool) (t : Nat) : Nat :=
  if (tallPhases high).contains (phase high t).val then bandHeight high else bandHeight high-1

private def lifeCornerCells : List Point :=
  [(-6,1),(-5,1),(-4,3),(-3,2),(-3,5),(-2,1),(-2,4),(-2,6),(-1,1),(-1,5),(-1,6),(-1,7),
    (0,2),(0,6),(0,7),(1,-3),(1,-2),(1,-1),(1,1),(1,3),(1,6),(2,1),(2,3),(3,2)]

private def cornerMask (high : Bool) (t : Nat) (p : Point) : Bool :=
  high || ((phase high t).val != 25) || lifeCornerCells.contains p

private def mask (high : Bool) (t : Fin (settles high+2)) (p : Point) : Bool :=
  decide (InStrip (spanX high t.val) (leftAt high t.val) p) &&
    decide (InStrip (spanY high t.val) (bottomAt high t.val) (swapAxes p)) && cornerMask high t.val p

private def box : PlanarRaster := ⟨(-8,-6),19,16⟩

set_option maxHeartbeats 10000000 in
private theorem checked (high : Bool) (glyph : Glyph) :
    box.checksPhaseContained high (settles high+1) glyph.cells (show 0 < settles high+2 by omega)
      (mask high) = true := by
  obtain ⟨a,b⟩ := glyph
  cases high <;> cases a <;> cases b <;> decide +kernel

private theorem mask_of_live (high : Bool) (glyph : Glyph) (t : Nat) (p : Point)
    (lit : frame high t glyph p = true) :
    InStrip (spanX high t) (leftAt high t) p ∧
    InStrip (spanY high t) (bottomAt high t) (swapAxes p) ∧ cornerMask high t p = true := by
  have early (n : Nat) (bound : n ≤ settles high+1) (live : frame high n glyph p = true) :
      InStrip (spanX high n) (leftAt high n) p ∧
      InStrip (spanY high n) (bottomAt high n) (swapAxes p) ∧ cornerMask high n p = true := by
    let k := n%(settles high+2)
    have pass := PlanarRaster.checksPhaseContained_sound (checked high glyph) n bound p live
    change (decide (InStrip (spanX high k) (leftAt high k) p) &&
      decide (InStrip (spanY high k) (bottomAt high k) (swapAxes p)) && cornerMask high k p) = true at pass
    have whole : k = n := Nat.mod_eq_of_lt (by omega)
    rw [whole] at pass
    obtain ⟨⟨a,b⟩,c⟩ := Bool.and_eq_true_iff.mp pass |>.imp Bool.and_eq_true_iff.mp id
    exact ⟨of_decide_eq_true a,of_decide_eq_true b,c⟩
  by_cases bound : t ≤ settles high+1
  · exact early t bound lit
  · let cycle := settles high+(t-settles high)%2
    have late : settles high ≤ t := by omega
    have phaseEq : phase high cycle = phase high t := by
      have fits : settles high ≤ cycle := by dsimp [cycle]; omega
      apply Fin.ext
      simp [phase,Nat.min_eq_right late,Nat.min_eq_right fits]
    have live : frame high cycle glyph p = true := by
      unfold frame at lit ⊢
      rw [glyph.evolve_tail_phase high t late] at lit
      exact lit
    simpa only [spanX,spanY,leftAt,bottomAt,cornerMask,phaseEq] using
      early cycle (by dsimp [cycle]; omega) live

private theorem phaseOverlap (high : Bool) (i : Fin (settles high+1)) :
    (widePhases high).contains i.val = true → (tallPhases high).contains i.val = true →
      high = false ∧ i.val = 25 := by
  revert i
  cases high <;> decide +kernel

private theorem corners_separate (sign : Int) (direction : sign = 1 ∨ sign = -1) :
    ∀ a ∈ lifeCornerCells, ∀ b ∈ lifeCornerCells, ¬within 2 a (add b (11*sign,12)) := by
  have check (s : Int) (sides : s = 1 ∨ s = -1) : lifeCornerCells.all
      (fun a => lifeCornerCells.all (fun b => decide (¬within 2 a (add b (11*s,12))))) = true := by
    rcases sides with rfl|rfl <;> decide +kernel
  intro a ha b hb
  have l := List.all_eq_true.mp (check sign direction) a ha
  exact of_decide_eq_true (List.all_eq_true.mp l b hb)

theorem diagonal (high : Bool) (a b : Glyph) (t : Nat) (sign : Int) (direction : sign = 1 ∨ sign = -1) :
    StencilSeparate (frame high t a)
      (shift ((dx high : Int)*sign,(dy high : Int)) (frame high t b)) := by
  let d : Point := ((dx high : Int)*sign,(dy high : Int))
  intro p q first second near
  have ⟨ax,ay,cornerA⟩ := mask_of_live high a t p first
  have ⟨bx,byy,cornerB⟩ := mask_of_live high b t (sub q d) second
  by_cases wide : (widePhases high).contains (phase high t).val = true
  · by_cases tall : (tallPhases high).contains (phase high t).val = true
    · obtain ⟨mode,critical⟩ := phaseOverlap high (phase high t) wide tall
      subst high
      have pa : p ∈ lifeCornerCells := by
        simpa [cornerMask,critical] using cornerA
      have qb : sub q d ∈ lifeCornerCells := by
        simpa [cornerMask,critical] using cornerB
      apply corners_separate sign direction p pa (sub q d) qb
      have aligned : add (sub q d) (11*sign,12) = q := by
        simp [d,dx,dy,add,sub]
      rwa [aligned]
    · have reduced : spanY high t = bandHeight high-1 := if_neg tall
      have top : p.2 < bottomAt high t + (bandHeight high-1 : Nat) := by
        simpa only [reduced,swapAxes,Prod.fst] using ay.2
      have bot : bottomAt high t ≤ q.2-(dy high : Int) := by
        simpa [InStrip,swapAxes,sub,d] using byy.1
      have margin : bandHeight high-1+2 ≤ dy high := by cases high <;> decide
      omega
  · have margin : (bandWidth high-1 : Nat) + 2 ≤ dx high := by cases high <;> decide
    have reduced : spanX high t = bandWidth high-1 := if_neg wide
    have leftBorder : leftAt high t ≤ p.1 := ax.1
    have aMax : p.1 < leftAt high t + (bandWidth high-1 : Nat) := by
      simpa only [reduced] using ax.2
    rcases direction with rfl|rfl
    · have bMin : leftAt high t ≤ q.1-(dx high : Int) := by simpa [d,sub] using bx.1
      omega
    · have bMax : q.1+(dx high : Int) < leftAt high t + (bandWidth high-1 : Nat) := by
        simpa [reduced,d,sub] using bx.2
      omega

end CVLab.DelayedBlocks.Dense

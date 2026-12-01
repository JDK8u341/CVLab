import CVLab.DelayedBlockDenseFootprint

namespace CVLab.DelayedBlocks.Dense

open IndexedStrips
open IndexedStrips.Tight2 (Block RectBounds)

def Legal (high : Bool) (glyphs : Block → Glyph) : Prop :=
  ∀ j i, horizontal high (glyphs (j,i)) (glyphs (j,i+1)) = true ∧
    vertical high (glyphs (j,i)) (glyphs (j+1,i)) = true

def forecast (high : Bool) (glyphs : Block → Glyph) (t : Nat) : Config :=
  Tight2.view (dx high) (dy high) (leftAt high t) (bottomAt high t) fun b => frame high t (glyphs b)

private theorem bounded (high : Bool) (glyphs : Block → Glyph) (t : Nat) :
    RectBounds (bandWidth high) (bandHeight high) (leftAt high t) (bottomAt high t)
      (fun b => frame high t (glyphs b)) := by
  intro b p lit
  exact ⟨live_in_strip high (glyphs b) t p lit,live_in_row high (glyphs b) t p lit⟩

private def origin (high : Bool) (j i : Int) : Point := Tight2.translation (dx high) (dy high) (j,i)

private theorem place_offset (high : Bool) (frames : Block → Config) (j i row col : Int) :
    Tight2.place (dx high) (dy high) frames (j+row,i+col) =
      shift (origin high j i) (shift (origin high row col) (frames (j+row,i+col))) := by
  funext p
  simp [Tight2.place,Tight2.translation,origin,shift,sub,Int.mul_add,Int.sub_sub]

private theorem place_right (high : Bool) (frames : Block → Config) (j i : Int) :
    Tight2.place (dx high) (dy high) frames (j,i+1) =
      shift (origin high j i) (shift ((dx high : Int),0) (frames (j,i+1))) := by
  simpa [origin,Tight2.translation] using place_offset high frames j i 0 1

private theorem place_up (high : Bool) (frames : Block → Config) (j i : Int) :
    Tight2.place (dx high) (dy high) frames (j+1,i) =
      shift (origin high j i) (shift (0,(dy high : Int)) (frames (j+1,i))) := by
  simpa [origin,Tight2.translation] using place_offset high frames j i 1 0

private theorem place_rising (high : Bool) (frames : Block → Config) (j i : Int) :
    Tight2.place (dx high) (dy high) frames (j+1,i+1) =
      shift (origin high j i) (shift ((dx high : Int), (dy high : Int)) (frames (j+1,i+1))) := by
  simpa [origin,Tight2.translation] using place_offset high frames j i 1 1

private theorem place_falling (high : Bool) (frames : Block → Config) (j i : Int) :
    Tight2.place (dx high) (dy high) frames (j+1,i) =
      shift (origin high j (i+1)) (shift ((dx high : Int)*(-1),(dy high : Int)) (frames (j+1,i))) := by
  have same : i+1+(-1 : Int) = i := by omega
  simpa only [same,origin,Tight2.translation,Int.mul_one] using place_offset high frames j (i+1) 1 (-1)

theorem forecast_step (high : Bool) (glyphs : Block → Glyph) (valid : Legal high glyphs) (t : Nat) :
    step (rule high) (forecast high glyphs t) = forecast high glyphs (t+1) := by
  let tracks := fun b => frame high t (glyphs b)
  have geometry (k : Bool) : 2 ≤ dx k ∧ 2 ≤ dy k ∧ bandWidth k ≤ dx k ∧ bandHeight k ≤ dy k := by
    cases k <;> decide
  obtain ⟨wx,wy,rx,ry⟩ := geometry high
  apply Tight2.step_view_of_edges (rule high) (quiescent high) _ _ _ _ wx wy rx ry _ _ _ _ tracks
    (bounded high glyphs t) (bounded high glyphs (t+1))
  · intro j i
    rw [place_right]
    exact (horizontal_step high _ _ (valid j i).1 t).shift (origin high j i)
  · intro j i
    rw [place_up]
    exact (vertical_step high _ _ (valid j i).2 t).shift (origin high j i)
  · intro j i
    rw [place_rising]
    simpa using (diagonal high (glyphs (j,i)) (glyphs (j+1,i+1)) t 1 (Or.inl rfl)).shift (origin high j i)
  · intro j i
    rw [place_falling]
    exact (diagonal high (glyphs (j,i+1)) (glyphs (j+1,i)) t (-1) (Or.inr rfl)).shift (origin high j (i+1))

theorem evolve_forecast (high : Bool) (glyphs : Block → Glyph) (valid : Legal high glyphs) (t : Nat) :
    evolve (rule high) t (forecast high glyphs 0) = forecast high glyphs t := by
  induction t with
  | zero => rfl
  | succ t previous => rw [evolve,previous,forecast_step high glyphs valid t]

private theorem slot_translate (period : Nat) (pos : 0 < period) (left x i : Int) :
    Tight.slot period left (x+(period : Int)*i) = Tight.slot period left x+i := by
  unfold Tight.slot
  rw [show x+(period : Int)*i-left = x-left+i*(period : Int) by rw [Int.mul_comm i]; omega,
    Int.add_mul_ediv_right _ _ (by omega)]

private theorem cover_at (high : Bool) (t : Nat) (p : Point) (j i : Int)
    (x : Tight.slot (dx high) (leftAt high t) (p.1-1) = 0)
    (y : Tight.slot (dy high) (bottomAt high t) (p.2-1) = 0) :
    Tight2.covering (dx high) (dy high) (leftAt high t) (bottomAt high t) (add p (origin high j i)) =
      [(j,i),(j,i+1),(j+1,i),(j+1,i+1)] := by
  have a : (add p (origin high j i)).1-1 = (p.1-1)+(dx high : Int)*i := by
    simp only [add,origin,Tight2.translation,Prod.fst]
    omega
  have b : (add p (origin high j i)).2-1 = (p.2-1)+(dy high : Int)*j := by
    simp only [add,origin,Tight2.translation,Prod.snd]
    omega
  have xa := slot_translate (dx high) (by cases high <;> decide) (leftAt high t) (p.1-1) i
  have yb := slot_translate (dy high) (by cases high <;> decide) (bottomAt high t) (p.2-1) j
  simp only [Tight2.covering,a,b,xa,yb,x,y,Int.zero_add]

private theorem local_check (high : Bool) (glyphs : Block → Glyph) (t : Nat)
    (run : ∀ n, evolve (rule high) n (forecast high glyphs 0) = forecast high glyphs n) (site : Point) :
    let indices := Tight2.covering (dx high) (dy high) (leftAt high t) (bottomAt high t) site
    let blocks := indices.map (Tight2.place (dx high) (dy high) (fun b => frame high t (glyphs b)))
    step (rule high) (overlay blocks) site = overlay (blocks.map (step (rule high))) site := by
  have next : step (rule high) (forecast high glyphs t) = forecast high glyphs (t+1) := by
    rw [← run t,← run (t+1)]
    rfl
  have geometry (k : Bool) : 2 ≤ dx k ∧ 2 ≤ dy k ∧ bandWidth k ≤ dx k ∧ bandHeight k ≤ dy k := by
    cases k <;> decide
  obtain ⟨wx,wy,rx,ry⟩ := geometry high
  have law := (Tight2.step_view_iff (rule high) (quiescent high) _ _ _ _ wx wy rx ry _ _ _ _ _
    (bounded high glyphs t) (bounded high glyphs (t+1))).mp next site
  simpa only [List.map_map] using law

private theorem shifted_conflict (high : Bool) (d offset : Point) (a b : Glyph) (t : Nat) (site : Point)
    (failure : ConflictAt high d a b t site) :
    let l := shift offset (frame high t a)
    let r := shift offset (shift d (frame high t b))
    step (rule high) (configOr l r) (add site offset) ≠
      configOr (step (rule high) l) (step (rule high) r) (add site offset) := by
  change step (rule high) (shift offset (configOr (frame high t a) (shift d (frame high t b))))
    (add site offset) ≠ _
  rw [step_shift,step_shift,step_shift]
  have aligned : sub (add site offset) offset = site := by
    simp [add,sub]
  simpa only [shift,configOr,aligned] using failure

private theorem dark_up (high : Bool) (glyphs : Block → Glyph) (j i k : Int)
    (q : Point) (near : within 1 (add (horizontalSite high) (origin high j i)) q) :
    Tight2.place (dx high) (dy high) (fun b => frame high (horizontalTime high) (glyphs b)) (j+1,k) q = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have inRow := (live_in_row high (glyphs (j+1,k)) (horizontalTime high)
    (sub q (origin high (j+1) k)) live).1
  change bottomAt high (horizontalTime high) ≤ q.2-(dy high : Int)*(j+1) at inRow
  have cutoff : (horizontalSite high).2+1-(dy high : Int) < bottomAt high (horizontalTime high) := by
    cases high <;> decide
  simp only [add,origin,Tight2.translation,Prod.snd] at near
  rw [Int.mul_add,Int.mul_one] at inRow
  omega

private theorem dark_right (high : Bool) (glyphs : Block → Glyph) (j i k : Int)
    (q : Point) (near : within 1 (add verticalSite (origin high j i)) q) :
    Tight2.place (dx high) (dy high) (fun b => frame high verticalTime (glyphs b)) (k,i+1) q = false := by
  apply Bool.eq_false_iff.mpr
  intro live
  have inCol := (live_in_strip high (glyphs (k,i+1)) verticalTime
    (sub q (origin high k (i+1))) live).1
  change leftAt high verticalTime ≤ q.1-(dx high : Int)*(i+1) at inCol
  have cutoff : verticalSite.1+1-(dx high : Int) < leftAt high verticalTime := by cases high <;> decide
  simp only [add,origin,Tight2.translation,Prod.fst] at near
  rw [Int.mul_add,Int.mul_one] at inCol
  omega

/-- All-time agreement with the individually prepared waves holds exactly
    for the layouts satisfying the two local ordered-edge predicates. -/
theorem exact_iff_legal (high : Bool) (glyphs : Block → Glyph) :
    (∀ t, evolve (rule high) t (forecast high glyphs 0) = forecast high glyphs t) ↔ Legal high glyphs := by
  constructor
  · intro run j i
    constructor
    · apply Bool.ne_false_iff.mp
      intro bad
      let p := add (horizontalSite high) (origin high j i)
      let f := Tight2.place (dx high) (dy high) (fun b => frame high (horizontalTime high) (glyphs b))
      have localLaw := local_check high glyphs (horizontalTime high) run p
      dsimp only at localLaw
      rw [cover_at high _ _ j i (by cases high <;> decide) (by cases high <;> decide)] at localLaw
      change step (rule high) (overlay [f (j,i),f (j,i+1),f (j+1,i),f (j+1,i+1)]) p =
        overlay ([f (j,i),f (j,i+1),f (j+1,i),f (j+1,i+1)].map (step (rule high))) p at localLaw
      have leftDark (q : Point) (near : within 1 p q) : f (j+1,i) q = false :=
        dark_up high glyphs j i i q near
      have rightDark (q : Point) (near : within 1 p q) : f (j+1,i+1) q = false :=
        dark_up high glyphs j i (i+1) q near
      have same : agreeWithin 1 p (overlay [f (j,i),f (j,i+1),f (j+1,i),f (j+1,i+1)])
          (configOr (f (j,i)) (f (j,i+1))) := by
        intro q near
        simp [overlay,configOr,emptyConfig,leftDark q near,rightDark q near]
      rw [step_local _ same] at localLaw
      have c := shifted_conflict high ((dx high : Int),0) (origin high j i) _ _ _ _
        (horizontal_conflict high (glyphs (j,i)) (glyphs (j,i+1)) bad)
      apply c
      have placed : f (j,i+1) = shift (origin high j i)
          (shift ((dx high : Int),0) (frame high (horizontalTime high) (glyphs (j,i+1)))) :=
        place_right high _ j i
      rw [← placed]
      simpa [overlay,configOr,emptyConfig,
        dark_step_at (quiescent high) leftDark,dark_step_at (quiescent high) rightDark] using localLaw
    · apply Bool.ne_false_iff.mp
      intro bad
      let p := add verticalSite (origin high j i)
      let f := Tight2.place (dx high) (dy high) (fun b => frame high verticalTime (glyphs b))
      have localLaw := local_check high glyphs verticalTime run p
      dsimp only at localLaw
      rw [cover_at high _ _ j i (by cases high <;> decide) (by cases high <;> decide)] at localLaw
      change step (rule high) (overlay [f (j,i),f (j,i+1),f (j+1,i),f (j+1,i+1)]) p =
        overlay ([f (j,i),f (j,i+1),f (j+1,i),f (j+1,i+1)].map (step (rule high))) p at localLaw
      have lowerDark (q : Point) (near : within 1 p q) : f (j,i+1) q = false :=
        dark_right high glyphs j i j q near
      have upperDark (q : Point) (near : within 1 p q) : f (j+1,i+1) q = false :=
        dark_right high glyphs j i (j+1) q near
      have same : agreeWithin 1 p (overlay [f (j,i),f (j,i+1),f (j+1,i),f (j+1,i+1)])
          (configOr (f (j,i)) (f (j+1,i))) := by
        intro q near
        simp [overlay,configOr,emptyConfig,lowerDark q near,upperDark q near]
      rw [step_local _ same] at localLaw
      have c := shifted_conflict high (0,(dy high : Int)) (origin high j i) _ _ _ _
        (vertical_conflict high (glyphs (j,i)) (glyphs (j+1,i)) bad)
      apply c
      have placed : f (j+1,i) = shift (origin high j i)
          (shift (0,(dy high : Int)) (frame high verticalTime (glyphs (j+1,i)))) :=
        place_up high _ j i
      rw [← placed]
      simpa [overlay,configOr,emptyConfig,
        dark_step_at (quiescent high) lowerDark,dark_step_at (quiescent high) upperDark] using localLaw
  · exact fun valid => evolve_forecast high glyphs valid

end CVLab.DelayedBlocks.Dense

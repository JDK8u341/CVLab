import CVLab.StencilCover
import CVLab.AdjacentStripIndex
import CVLab.IndexedRectangles
import CVLab.PackedPairReplay

namespace CVLab.IndexedStrips.Tight2

abbrev Block := Int × Int

def select (dx dy : Nat) (left bottom : Int) (p : Point) : Block :=
  (Tight.slot dy bottom p.2,Tight.slot dx left p.1)

def translation (dx dy : Nat) (b : Block) : Point := ((dx : Int)*b.2,(dy : Int)*b.1)

def place (dx dy : Nat) (frames : Block → Config) (b : Block) : Config :=
  shift (translation dx dy b) (frames b)

def covering (dx dy : Nat) (left bottom : Int) (p : Point) : List Block :=
  let j := Tight.slot dy bottom (p.2-1)
  let i := Tight.slot dx left (p.1-1)
  [(j,i),(j,i+1),(j+1,i),(j+1,i+1)]

def view (dx dy : Nat) (left bottom : Int) (frames : Block → Config) : Config :=
  selectFrame (select dx dy left bottom) (place dx dy frames)

def RectBounds (dxWidth dyHeight : Nat) (left bottom : Int) (frames : Block → Config) : Prop :=
  ∀ b p, frames b p = true → InStrip dxWidth left p ∧ InStrip dyHeight bottom (swapAxes p)

theorem view_local (dx dy width height : Nat) (posX : 0 < dx) (posY : 0 < dy)
    (roomX : width ≤ dx) (roomY : height ≤ dy) (left bottom : Int) (frames : Block → Config)
    (b : Block) (p : Point) (x : InStrip width left p) (y : InStrip height bottom (swapAxes p)) :
    view dx dy left bottom frames (add p (translation dx dy b)) = frames b p := by
  let site := add p (translation dx dy b)
  have here : sub site (translation dx dy b) = p := by simp [site,add,sub]
  have i := Tight.slot_of_inside dx width posX roomX left b.2 site (by simpa [InStrip,sub,site,translation,add] using x)
  have j := Tight.slot_of_inside dy height posY roomY bottom b.1 (swapAxes site)
    (by simpa [InStrip,sub,site,translation,add,swapAxes] using y)
  have atTile : select dx dy left bottom site = b := Prod.ext j i
  change place dx dy frames (select dx dy left bottom site) site = _
  rw [atTile]
  exact congrArg (frames b) here

theorem select_of_live (dx dy width height : Nat) (posX : 0 < dx) (posY : 0 < dy)
    (roomX : width ≤ dx) (roomY : height ≤ dy) (x y : Int) (frames : Block → Config)
    (bounded : RectBounds width height x y frames)
    (p : Point) (b : Block) (lit : place dx dy frames b p = true) :
    select dx dy x y p = b := by
  have inside := bounded b (sub p (translation dx dy b)) lit
  have i := Tight.slot_of_inside dx width posX roomX x b.2 p inside.1
  have j := Tight.slot_of_inside dy height posY roomY y b.1 (swapAxes p) inside.2
  exact Prod.ext j i

/-- For tight placement on both axes, the exact condition uses only the
    four local candidates. Both bounding intervals can move between frames. -/
theorem step_view_iff (rule : Rule) (quiet : rule false 0 = false) (dx dy width height : Nat)
    (wideX : 2 ≤ dx) (wideY : 2 ≤ dy) (roomX : width ≤ dx) (roomY : height ≤ dy)
    (left bottom nextLeft nextBottom : Int) (frames : Block → Config)
    (before : RectBounds width height left bottom frames)
    (after : RectBounds width height nextLeft nextBottom (fun b => step rule (frames b))) :
    step rule (view dx dy left bottom frames) = view dx dy nextLeft nextBottom (fun b => step rule (frames b)) ↔
      ∀ p, step rule (overlay ((covering dx dy left bottom p).map (place dx dy frames))) p =
        overlay ((covering dx dy left bottom p).map (fun b => step rule (place dx dy frames b))) p := by
  have uniq := select_of_live dx dy width height (by omega) (by omega) roomX roomY left bottom frames before
  have steps : (fun b => step rule (place dx dy frames b)) = place dx dy (fun b => step rule (frames b)) := by
    funext b
    exact step_shift ..
  have uniqAfter : ∀ p b, step rule (place dx dy frames b) p = true → select dx dy nextLeft nextBottom p = b := by
    intro p b live
    have atB := congrFun (congrFun steps b) p
    exact select_of_live dx dy width height (by omega) (by omega) roomX roomY nextLeft nextBottom _ after p b
      (atB.symm.trans live)
  have covers (p q : Point) (b : Block) (near : within 1 p q) (lit : place dx dy frames b q = true) :
      b ∈ covering dx dy left bottom p := by
    have selected := uniq q b lit
    rw [← selected]
    have i := Tight.near_slot dx wideX left p.1 q.1 (by omega) (by omega)
    have j := Tight.near_slot dy wideY bottom p.2 q.2 (by omega) (by omega)
    rcases i with i|i <;> rcases j with j|j <;> simp [covering,select,i,j]
  have exactLaw := step_selected_iff rule quiet (place dx dy frames) (select dx dy left bottom)
    (select dx dy nextLeft nextBottom) (covering dx dy left bottom) uniq uniqAfter covers
  change step rule (view dx dy left bottom frames) =
    selectFrame (select dx dy nextLeft nextBottom) (fun b => step rule (place dx dy frames b)) ↔ _ at exactLaw
  conv at exactLaw => lhs; rhs; rw [steps]
  exact exactLaw

end CVLab.IndexedStrips.Tight2

namespace CVLab

/-- Two stencil-separated inputs cannot both be read at the same site. -/
theorem StencilSeparate.shift {a b : Config} (apart : StencilSeparate a b) (d : Point) :
    StencilSeparate (shift d a) (shift d b) := by
  intro p q litA litB near
  apply apart (sub p d) (sub q d) litA litB
  simp only [sub,Prod.fst,Prod.snd]
  omega

theorem dark_step_at {rule : Rule} (quiet : rule false 0 = false) {p : Point} {frame : Config}
    (dark : ∀ q, within 1 p q → frame q = false) :
    step rule frame p = false := by
  have exactAt : agreeWithin 1 p frame emptyConfig := dark
  rw [step_local rule exactAt,step_empty rule quiet]
  rfl

/-- A two-by-two patch needs only its edge checks when the opposite
    corners never contribute to the same stencil. -/
theorem step_overlay_square (rule : Rule) (quiet : rule false 0 = false) (a b c d : Config)
    (ab : PlanarRaster.PairStep rule a b) (ac : PlanarRaster.PairStep rule a c)
    (cd : PlanarRaster.PairStep rule c d) (bd : PlanarRaster.PairStep rule b d)
    (ad : StencilSeparate a d) (bc : StencilSeparate b c) :
    step rule (overlay [a,b,c,d]) = overlay ([a,b,c,d].map (step rule)) := by
  classical
  funext p
  let sees (frame : Config) := ∃ q, within 1 p q ∧ frame q = true
  have dark (f : Config) (miss : ¬ sees f) (q : Point) (near : within 1 p q) : f q = false :=
    Bool.eq_false_iff.mpr (fun lit => miss ⟨q,near,lit⟩)
  have separated (f g : Config) (apart : StencilSeparate f g) (lit : sees f) : ¬ sees g := by
    rintro ⟨q,nearQ,litQ⟩
    obtain ⟨r,nearR,litR⟩ := lit
    exact apart r q litR litQ (by omega)
  have reduce (f g : Config) (good : PlanarRaster.PairStep rule f g)
      (same : agreeWithin 1 p (overlay [a,b,c,d]) (configOr f g))
      (finish : configOr (step rule f) (step rule g) p = overlay ([a,b,c,d].map (step rule)) p) :
      step rule (overlay [a,b,c,d]) p = overlay ([a,b,c,d].map (step rule)) p := by
    rw [step_local rule same,good,finish]
  by_cases aHere : sees a
  · have dDark := dark d (separated a d ad aHere)
    by_cases bHere : sees b
    · have cDark := dark c (separated b c bc bHere)
      apply reduce a b ab
      · intro q near
        simp [overlay,configOr,emptyConfig,cDark q near,dDark q near]
      · simp [overlay,configOr,emptyConfig,dark_step_at quiet cDark,dark_step_at quiet dDark]
    · have bDark := dark b bHere
      apply reduce a c ac
      · intro q near
        simp [overlay,configOr,emptyConfig,bDark q near,dDark q near]
      · simp [overlay,configOr,emptyConfig,dark_step_at quiet bDark,dark_step_at quiet dDark]
  · have aDark := dark a aHere
    by_cases cHere : sees c
    · have bDark := dark b (separated c b bc.symm cHere)
      apply reduce c d cd
      · intro q near
        simp [overlay,configOr,emptyConfig,aDark q near,bDark q near]
      · simp [overlay,configOr,emptyConfig,dark_step_at quiet aDark,dark_step_at quiet bDark]
    · have cDark := dark c cHere
      apply reduce b d bd
      · intro q near
        simp [overlay,configOr,emptyConfig,aDark q near,cDark q near]
      · simp [overlay,configOr,emptyConfig,dark_step_at quiet aDark,dark_step_at quiet cDark]

end CVLab

namespace CVLab.IndexedStrips.Tight2

theorem step_view_of_edges (rule : Rule) (quiet : rule false 0 = false) (dx dy width height : Nat)
    (wideX : 2 ≤ dx) (wideY : 2 ≤ dy) (roomX : width ≤ dx) (roomY : height ≤ dy)
    (left bottom nextLeft nextBottom : Int) (frames : Block → Config)
    (before : RectBounds width height left bottom frames)
    (after : RectBounds width height nextLeft nextBottom (fun b => step rule (frames b)))
    (horizontal : ∀ j i, PlanarRaster.PairStep rule (place dx dy frames (j,i)) (place dx dy frames (j,i+1)))
    (vertical : ∀ j i, PlanarRaster.PairStep rule (place dx dy frames (j,i)) (place dx dy frames (j+1,i)))
    (rising : ∀ j i, StencilSeparate (place dx dy frames (j,i)) (place dx dy frames (j+1,i+1)))
    (falling : ∀ j i, StencilSeparate (place dx dy frames (j,i+1)) (place dx dy frames (j+1,i))) :
    step rule (view dx dy left bottom frames) = view dx dy nextLeft nextBottom (fun b => step rule (frames b)) := by
  apply (step_view_iff rule quiet dx dy width height wideX wideY roomX roomY
    left bottom nextLeft nextBottom frames before after).mpr
  intro p
  let i := Tight.slot dx left (p.1-1)
  let j := Tight.slot dy bottom (p.2-1)
  let f := place dx dy frames
  exact congrFun (step_overlay_square rule quiet (f (j,i)) (f (j,i+1)) (f (j+1,i)) (f (j+1,i+1))
    (horizontal j i) (vertical j i) (horizontal (j+1) i) (vertical j (i+1))
    (rising j i) (falling j i)) p

end CVLab.IndexedStrips.Tight2

import CVLab.DelayedBlockRows

namespace CVLab.DelayedBlocks

open IndexedStrips (swapAxes InStrip)
open PlanarRaster (PairStep)

private theorem pairStep_swap {rule : Rule} {a b : Config} (compatible : PairStep rule a b) :
    PairStep rule (a ∘ swapAxes) (b ∘ swapAxes) := by
  have after (frame : Config) : step rule (frame ∘ swapAxes) = step rule frame ∘ swapAxes :=
    IndexedStrips.swap_evolve rule 1 frame
  change step rule (configOr a b ∘ swapAxes) =
    configOr (step rule (a ∘ swapAxes)) (step rule (b ∘ swapAxes))
  rw [after,after,after,compatible]
  rfl

def rowView (high : Bool) (bottom : Int) (frames : Int → Config) : Config :=
  IndexedStrips.Tight.view (rowPeriod high) bottom (fun j => frames j ∘ swapAxes) ∘ swapAxes

theorem evolve_column (high : Bool) (glyphs : Int → Glyph) (t : Nat) :
    evolve (rule high) t (rowView high (bottomAt high 0) (fun j => (glyphs j).seed)) =
      rowView high (bottomAt high t) (fun j => evolve (rule high) t (glyphs j).seed) := by
  let period := rowPeriod high
  let parts := fun j => (glyphs j).seed ∘ swapAxes
  have half (j : Int) (time : Nat) :
      evolve (rule high) time (parts j) = evolve (rule high) time (glyphs j).seed ∘ swapAxes :=
    IndexedStrips.swap_evolve _ _ _
  have bounded (j : Int) (time : Nat) (p : Point)
      (lit : evolve (rule high) time (parts j) p = true) :
      InStrip (bandHeight high) (bottomAt high time) p := by
    rw [half] at lit
    exact live_in_row high (glyphs j) time (swapAxes p) lit
  have compatible (j : Int) (time : Nat) :
      PairStep (rule high)
        (IndexedStrips.Tight.place period j (evolve (rule high) time (parts j)))
        (IndexedStrips.Tight.place period (j+1) (evolve (rule high) time (parts (j+1)))) := by
    let a := evolve (rule high) time (glyphs j).seed
    let b := evolve (rule high) time (glyphs (j+1)).seed
    have same : PairStep (rule high) (shift (0,(period : Int)*j) a)
        (shift (0,(period : Int)*(j+1)) b) := by
      have ok := (row_pair_step high period (Nat.le_refl _) (glyphs j) (glyphs (j+1)) time).shift
        (0,(period : Int)*j)
      have moved : shift (0,(period : Int)*j) (shift (0,(period : Int)) b) =
          shift (0,(period : Int)*(j+1)) b := by
        funext p
        simp [shift,sub,Int.mul_add,Int.sub_sub]
      rwa [moved] at ok
    rw [half,half]
    exact pairStep_swap same
  have together := IndexedStrips.Tight.evolve_view (rule high) (quiescent high) period (bandHeight high)
    (by cases high <;> decide) (by cases high <;> decide) (bottomAt high) parts bounded compatible t
  unfold rowView
  rw [IndexedStrips.swap_evolve]
  have right : (fun j => evolve (rule high) t (parts j)) =
      (fun j => evolve (rule high) t (glyphs j).seed ∘ swapAxes) := funext fun j => half j t
  change (evolve (rule high) t (IndexedStrips.Tight.view period (bottomAt high 0) parts) ∘ swapAxes) = _
  rw [together,right]

/-- Columns use the two-column margin; rows use certified adjacent-pair
    behavior. The arguments of a tile are its row and its column. -/
def gridView (high : Bool) (left bottom : Int) (frames : Int → Int → Config) : Config :=
  IndexedStrips.view (bandWidth high) left fun i => rowView high bottom (fun j => frames j i)

theorem gridView_read (high : Bool) (left bottom : Int) (frames : Int → Int → Config) (p : Point) :
    gridView high left bottom frames p =
      let i := IndexedStrips.slot (bandWidth high) left p.1
      let j := IndexedStrips.Tight.slot (rowPeriod high) bottom p.2
      frames j i (p.1-IndexedStrips.stride (bandWidth high)*i,p.2-(rowPeriod high : Int)*j) := by
  simp [gridView,rowView,IndexedStrips.view,IndexedStrips.localPoint,IndexedStrips.Tight.view,
    IndexedStrips.Tight.place,swapAxes,shift,sub]

theorem gridView_at (high : Bool) (left bottom : Int) (frames : Int → Int → Config) (p : Point)
    (j i : Int)
    (x : InStrip (bandWidth high) left (IndexedStrips.localPoint (bandWidth high) i p))
    (y : InStrip (bandHeight high) bottom (sub (swapAxes p) ((rowPeriod high : Int)*j,0))) :
    gridView high left bottom frames p =
      frames j i (p.1-IndexedStrips.stride (bandWidth high)*i,p.2-(rowPeriod high : Int)*j) := by
  have col := IndexedStrips.slot_of_near (bandWidth high) left i p p (by omega) x
  have row := IndexedStrips.Tight.slot_of_inside (rowPeriod high) (bandHeight high)
    (by cases high <;> decide) (by cases high <;> decide) bottom j (swapAxes p) y
  change IndexedStrips.Tight.slot (rowPeriod high) bottom p.2 = j at row
  rw [gridView_read,col,row]

theorem evolve_grid (high : Bool) (glyphs : Int → Int → Glyph) (t : Nat) :
    evolve (rule high) t (gridView high (leftAt high 0) (bottomAt high 0) (fun j i => (glyphs j i).seed)) =
      gridView high (leftAt high t) (bottomAt high t) (fun j i => evolve (rule high) t (glyphs j i).seed) := by
  let columns := fun i => rowView high (bottomAt high 0) (fun j => (glyphs j i).seed)
  have vertical (i : Int) (n : Nat) :
      evolve (rule high) n (columns i) =
        rowView high (bottomAt high n) (fun j => evolve (rule high) n (glyphs j i).seed) :=
    evolve_column high (fun j => glyphs j i) n
  have bounded (i : Int) (n : Nat) (p : Point) (lit : evolve (rule high) n (columns i) p = true) :
      InStrip (bandWidth high) (leftAt high n) p := by
    rw [vertical] at lit
    let j := IndexedStrips.Tight.slot (rowPeriod high) (bottomAt high n) p.2
    let localPoint : Point := (p.1,p.2-(rowPeriod high : Int)*j)
    have active : evolve (rule high) n (glyphs j i).seed localPoint = true := by
      simpa [rowView,IndexedStrips.Tight.view,IndexedStrips.Tight.place,shift,sub,swapAxes,j,localPoint] using lit
    exact live_in_strip high (glyphs j i) n localPoint active
  change evolve (rule high) t (IndexedStrips.view (bandWidth high) (leftAt high 0) columns) = _
  rw [IndexedStrips.evolve_view _ (quiescent high) _ _ _ bounded]
  apply congrArg (IndexedStrips.view (bandWidth high) (leftAt high t))
  funext i
  exact vertical i t

end CVLab.DelayedBlocks

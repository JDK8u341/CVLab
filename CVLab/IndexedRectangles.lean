import CVLab.IndexedStrips
import CVLab.PlanarCutLowerBounds

namespace CVLab.IndexedStrips

def swapAxes (p : Point) : Point := (p.2,p.1)

theorem swap_evolve (rule : Rule) (t : Nat) (config : Config) :
    evolve rule t (config ∘ swapAxes) = evolve rule t config ∘ swapAxes :=
  evolve_reindex rule swapAxes (fun _ _ => rfl) (by decide) t config

def rows (height : Nat) (bottom : Int) (frames : Int → Config) : Config :=
  view height bottom (fun j => frames j ∘ swapAxes) ∘ swapAxes

theorem evolve_rows (rule : Rule) (quiet : rule false 0 = false) (height : Nat) (bottom : Nat → Int)
    (pieces : Int → Config)
    (bounded : ∀ j t p, evolve rule t (pieces j) p = true → InStrip height (bottom t) (swapAxes p))
    (t : Nat) :
    evolve rule t (rows height (bottom 0) pieces) =
        rows height (bottom t) (fun j => evolve rule t (pieces j)) := by
  unfold rows
  rw [swap_evolve,evolve_view rule quiet height bottom _ (by
    intro j time p lit
    rw [swap_evolve] at lit
    exact bounded j time (swapAxes p) lit)]
  apply congrArg (fun frames => view height (bottom t) frames ∘ swapAxes)
  funext j
  exact swap_evolve rule t (pieces j)

def rectangles (width height : Nat) (left bottom : Int) (frames : Int → Int → Config) : Config :=
  rows height bottom (fun j => view width left (frames j))

theorem rectangles_read (width height : Nat) (left bottom : Int) (frames : Int → Int → Config)
    (p : Point) :
    rectangles width height left bottom frames p =
      let i := slot width left p.1
      let j := slot height bottom p.2
      frames j i (p.1-stride width*i,p.2-stride height*j) := by
  simp only [rectangles,rows,view,Function.comp_apply,swapAxes,localPoint,sub,Int.sub_zero]

/-- Both coordinates may be indexed even though the certified bounding
    rectangle moves within its lattice period with time. -/
theorem evolve_rectangles (rule : Rule) (quiet : rule false 0 = false) (width height : Nat)
    (left bottom : Nat → Int) (pieces : Int → Int → Config)
    (bounded : ∀ j i t p, evolve rule t (pieces j i) p = true →
      InStrip width (left t) p ∧ InStrip height (bottom t) (swapAxes p))
    (t : Nat) :
    evolve rule t (rectangles width height (left 0) (bottom 0) pieces) =
        rectangles width height (left t) (bottom t) (fun j i => evolve rule t (pieces j i)) := by
  let seeds := fun j => view width (left 0) (pieces j)
  have row_exact (j : Int) (time : Nat) :
      evolve rule time (seeds j) = view width (left time) (fun i => evolve rule time (pieces j i)) :=
    evolve_view rule quiet width left (pieces j) (fun i tick p lit => (bounded j i tick p lit).1) time
  have row_bounded (j : Int) (time : Nat) (p : Point) (lit : evolve rule time (seeds j) p = true) :
      InStrip height (bottom time) (swapAxes p) := by
    rw [row_exact] at lit
    let i := slot width (left time) p.1
    have locally : evolve rule time (pieces j i) (localPoint width i p) = true := lit
    simpa [InStrip,swapAxes,localPoint,sub] using (bounded j i time (localPoint width i p) locally).2
  change evolve rule t (rows height (bottom 0) seeds) = _
  rw [evolve_rows rule quiet height bottom seeds row_bounded]
  apply congrArg (rows height (bottom t))
  funext j
  exact row_exact j t

end CVLab.IndexedStrips

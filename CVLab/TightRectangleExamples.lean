import CVLab.TightRectangles
import CVLab.ThinArmUnclamped

namespace CVLab.IndexedStrips.Tight2

private def point (i : Fin 4) : Point := #[(0,1),(2,1),(1,2),(2,2)][i.val]

private def block (i : Fin 4) : Block := #[(0,0),(0,1),(1,0),(1,1)][i.val]

private def cornerRule (high : Bool) : Rule := PlanarRaster.rasterRule high

private theorem quiet (high : Bool) : cornerRule high false 0 = false := by cases high <;> decide

def cornerSingleton (i : Fin 4) : Config := finitePattern [point i]

def cornerCells (missing : Option (Fin 4)) : List Point :=
  ((List.finRange 4).filter fun i => some i != missing).map point

/-- Each input occupies one of four adjacent two-by-two tiles. -/
theorem each_in_tile (i : Fin 4) :
    let p := sub (point i) (translation 2 2 (block i))
    InStrip 2 0 p ∧ InStrip 2 0 (swapAxes p) := by
  revert i
  decide +kernel

/-- All isolated pairs die across the entire plane. -/
theorem corner_pair_dies (high : Bool) (i j : Fin 4) :
    step (cornerRule high) (configOr (cornerSingleton i) (cornerSingleton j)) = emptyConfig := by
  have same : configOr (cornerSingleton i) (cornerSingleton j) = finitePattern [point i,point j] := by
    funext p
    apply Bool.eq_iff_iff.mpr
    simp [cornerSingleton,configOr,finitePattern,Bool.or_eq_true,List.contains_iff_mem]
  have run (a b : Fin 4) : sparsePlaneStep (cornerRule high) [point a,point b] = [] := by
    revert a b
    cases high <;> decide +kernel
  rw [same,← sparsePlaneStep_exact _ (quiet high),run]
  rfl

/-- All four inputs can matter to one update. Each deletion creates a
    birth that cannot be explained by any of the isolated pairs. -/
theorem corner_four_essential (high : Bool) :
    step (cornerRule high) (finitePattern (cornerCells none)) (1,1) = false ∧
    ∀ i : Fin 4, step (cornerRule high) (finitePattern (cornerCells (some i))) (1,1) = true := by
  cases high <;> decide +kernel

end CVLab.IndexedStrips.Tight2

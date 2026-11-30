import CVLab.MovingCutCertificate

namespace CVLab.TripleGliderContact

def track : Fin 3 → PeriodicPiece
  | 0 => ⟨[(-1,2),(-1,3),(0,1),(0,2),(1,3)],(-1,-1)⟩
  | 1 => ⟨[(1,-2),(1,-1),(2,-3),(2,-2),(3,-1)],(-1,-1)⟩
  | _ => ⟨[(-3,-1),(-2,-3),(-2,-2),(-1,-2),(-1,-1)],(1,-1)⟩

private def after : Fin 3 → List Point
  | 0 => [(-1,1),(-1,2),(-1,3),(0,1),(1,2)]
  | 1 => [(1,-3),(1,-2),(1,-1),(2,-3),(3,-2)]
  | _ => [(-3,-2),(-2,-3),(-1,-3),(-1,-2),(-1,-1)]

private def box : PlanarRaster := ⟨(-8,-8),17,17⟩

private abbrev rule := PlanarRaster.rasterRule

def seed (i : Fin 3) : Config := finitePattern (track i).cells

def together : Config := configOr (seed 0) (configOr (seed 1) (seed 2))

private theorem append_pattern (a b : List Point) :
    finitePattern (a++b) = configOr (finitePattern a) (finitePattern b) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [configOr,finitePattern,List.contains_iff_mem]

theorem returns (high : Bool) (i : Fin 3) : (track i).Returns (rule high) 4 := by
  have checked : ∀ (high : Bool) (i : Fin 3), box.checksEvolution high 4 (track i).cells
      ((track i).cells.map (PeriodicPiece.view (track i).drift 1)) = true := by decide +kernel
  have same := PlanarRaster.checksEvolution_sound (checked high i)
  unfold PeriodicPiece.view at same
  rw [translate_finitePattern] at same
  simpa [PeriodicPiece.Returns,PeriodicPiece.view,PeriodicPiece.displacement] using same

private theorem single (high : Bool) (i : Fin 3) : step (rule high) (seed i) = finitePattern (after i) := by
  have checked : ∀ (high : Bool) (i : Fin 3), box.checksEvolution high 1 (track i).cells (after i) = true := by
    decide +kernel
  exact PlanarRaster.checksEvolution_sound (checked high i)

theorem pair_independent (high : Bool) (i j : Fin 3) (distinct : i ≠ j) :
    step (rule high) (configOr (seed i) (seed j)) = configOr (step (rule high) (seed i)) (step (rule high) (seed j)) := by
  have checked : ∀ (high : Bool) (i j : Fin 3), i ≠ j →
      box.checksEvolution high 1 ((track i).cells ++ (track j).cells) (after i ++ after j) = true := by
    decide +kernel
  have same := PlanarRaster.checksEvolution_sound (checked high i j distinct)
  rw [append_pattern,append_pattern] at same
  rw [single,single]
  exact same

/-- All three two-track tests pass on the whole plane. Together the
    tracks add exactly one live cell after one update, in either rule. -/
theorem triple_birth (high : Bool) :
    let next := configOr (step (rule high) (seed 0)) (configOr (step (rule high) (seed 1)) (step (rule high) (seed 2)))
    step (rule high) together = configOr (finitePattern [(0,0)]) next ∧ next (0,0) = false := by
  have checked : ∀ high : Bool, box.checksEvolution high 1
      ((track 0).cells ++ ((track 1).cells ++ (track 2).cells))
      ([(0,0)] ++ (after 0 ++ (after 1 ++ after 2))) = true := by decide +kernel
  have run := PlanarRaster.checksEvolution_sound (checked high)
  simp only [append_pattern] at run
  dsimp only
  rw [single,single,single]
  exact ⟨run,by decide +kernel⟩

end CVLab.TripleGliderContact

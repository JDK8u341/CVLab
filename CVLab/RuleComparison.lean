import CVLab.FinitePatterns

namespace CVLab

private def sixCells : List Point := [(0,0), (0,1), (1,0), (1,2), (2,1), (2,2)]
private def withCenter : List Point := (1,1) :: sixCells
private def corners : List Point := [(0,0), (0,2), (2,0), (2,2)]

private theorem sixCells_life : step life (finitePattern sixCells) = finitePattern sixCells :=
  certify_step life (by decide) (0,0) 3 3 sixCells sixCells (by decide) (by decide) (by decide +kernel)

private theorem sixCells_highlife : step highLife (finitePattern sixCells) = finitePattern withCenter :=
  certify_step highLife (by decide) (0,0) 3 3 sixCells withCenter (by decide) (by decide) (by decide +kernel)

private theorem withCenter_highlife : step highLife (finitePattern withCenter) = finitePattern corners :=
  certify_step highLife (by decide) (0,0) 3 3 withCenter corners (by decide) (by decide) (by decide +kernel)

theorem life_vs_highLife_witness :
    ∃ cells : List Point, returns life 2 (0,0) (finitePattern cells) ∧
      ¬ returns highLife 2 (0,0) (finitePattern cells) := by
  refine ⟨sixCells, ?_, ?_⟩
  · simp only [returns, evolve, sixCells_life]
    funext ⟨x, y⟩
    simp [shift, sub]
  · intro ret
    have atCell := congrFun ret (0,1)
    change evolve highLife 2 (finitePattern sixCells) (0,1) =
      shift (0,0) (finitePattern sixCells) (0,1) at atCell
    rw [evolve, evolve, evolve, sixCells_highlife, withCenter_highlife] at atCell
    contradiction

end CVLab

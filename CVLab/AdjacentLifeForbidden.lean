import CVLab.AdjacentForbidden

namespace CVLab

open BoundaryMachine

def lifeAdjacentObstruction : AdjacentObstruction :=
  ⟨(64,106), (0,90), [(0,122), (0,115)], (0,115)⟩

def lifeAdjacentViews : List (AdjacentTileSnapshot → Nat) :=
  [adjacentLeftView, adjacentRightView, adjacentEraseLeft 6]

private theorem life_no_trace :
    AdjacentPumpRejects life lifeAdjacentObstruction (adjacentFibre lifeAdjacentObstruction.first) [(0,363)] := by
  unfold AdjacentPumpRejects
  dsimp only
  decide +kernel

private theorem life_front : AdjacentPump life id (44,22) (256,426) [1,3,1,0,2,1,0,1,0,2] [0] [2,0] 0
    [lifeAdjacentObstruction.first] lifeAdjacentObstruction.pulse lifeAdjacentObstruction.approach := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem life_back : AdjacentPump life id (22,13) (0,362) [0,1,1,0,3,0] [] [2,0,0] 0
    [] lifeAdjacentObstruction.pulse (lifeAdjacentObstruction.approach ++ [lifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem life_left : AdjacentPump life adjacentLeftView (8,3) (256,0) [0] [0] [0,0,0] 0
    [lifeAdjacentObstruction.first] lifeAdjacentObstruction.pulse (lifeAdjacentObstruction.approach ++ [lifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem life_right : AdjacentPump life adjacentRightView (22,13) (6,425) [0,1,1,0,3] [0] [2,0,0] 0
    [lifeAdjacentObstruction.first] lifeAdjacentObstruction.pulse (lifeAdjacentObstruction.approach ++ [lifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

private theorem life_erased : AdjacentPump life (adjacentEraseLeft 6) (22,13) (2,425) [0,1,1,1,3] [0] [2,0,0] 0
    [lifeAdjacentObstruction.first] lifeAdjacentObstruction.pulse (lifeAdjacentObstruction.approach ++ [lifeAdjacentObstruction.last]) := by
  unfold AdjacentPump
  dsimp only
  decide +kernel

theorem adjacentLife_forbidden_family (extra : Nat) :
    MinimallyForbidden (twoTileHistory life) (lifeAdjacentObstruction.word extra) ∧
      ∀ view ∈ lifeAdjacentViews, ProjectsTo (twoTileHistory life) view ((lifeAdjacentObstruction.word extra).map view) := by
  refine ⟨adjacentPump_minimal life lifeAdjacentObstruction extra ?_
    (adjacentPump_prefix life lifeAdjacentObstruction _ _ _ _ _ _ life_front extra)
    (adjacentPump_suffix life lifeAdjacentObstruction _ _ _ _ _ life_back extra), ?_⟩
  · apply adjacentPump_impossible life lifeAdjacentObstruction _ _ _ life_no_trace extra
    intro state _ report
    rw [← report]
    exact adjacentFibre_covers life state
  · intro view selected
    simp only [lifeAdjacentViews, List.mem_cons, List.not_mem_nil, or_false] at selected
    rcases selected with rfl | rfl | rfl
    · exact adjacentPump_projection life lifeAdjacentObstruction _ _ _ _ _ _ _ life_left extra
    · exact adjacentPump_projection life lifeAdjacentObstruction _ _ _ _ _ _ _ life_right extra
    · exact adjacentPump_projection life lifeAdjacentObstruction _ _ _ _ _ _ _ life_erased extra

theorem adjacentLife_no_fixed_windows (k : Nat) :
    ¬ WindowComplete (twoTileHistory life) lifeAdjacentViews k :=
  no_adjacent_window_bound life lifeAdjacentObstruction lifeAdjacentViews adjacentLife_forbidden_family k

end CVLab

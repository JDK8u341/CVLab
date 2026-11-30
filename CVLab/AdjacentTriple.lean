import CVLab.AdjacentForbidden

namespace CVLab

open BoundaryMachine

def adjacentEraseRight (column : Nat) (snapshot : AdjacentTileSnapshot) : Nat :=
  128 * snapshot.1.val + (snapshot.2.val &&& (127 - 2 ^ column))

private def constantSnapshot : AdjacentTileSnapshot := (115,56)

private theorem reachable_trace {Visible : Type} (rule : Rule) (read : AdjacentTileSnapshot → Visible)
    (seed state : AdjacentTileState) (startup commands : List (Fin 4)) (word : List Visible)
    (checked : seed ∈ adjacentTileSeeds ∧ (twoAdjacentTiles rule).run seed startup = state ∧
      (twoAdjacentTiles rule).wireTrace (read ∘ (twoAdjacentTiles rule).emit) state commands = word) :
    (twoAdjacentTiles rule).TraceAllowed (read ∘ (twoAdjacentTiles rule).emit)
      ((twoAdjacentTiles rule).ReachFrom adjacentTileSeeds) word := by
  obtain ⟨member, reached, labels⟩ := checked
  exact ⟨state, ⟨seed, member, startup, reached⟩, .inr ⟨commands, labels⟩⟩

private theorem repeat_twice (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    twoTileHistory rule [constantSnapshot, constantSnapshot] := by
  apply reachable_trace rule id (28,22) (462,224) [0,2,1,0,1,3,0,0,2] [3]
  rcases supported with rfl | rfl <;> decide +kernel

private theorem three_impossible (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ twoTileHistory rule [constantSnapshot, constantSnapshot, constantSnapshot] := by
  apply (twoAdjacentTiles rule).trace_rejected_by_fibre (twoAdjacentTiles rule).emit _
    (adjacentFibre constantSnapshot) constantSnapshot [constantSnapshot, constantSnapshot]
  · intro state _ reports
    rw [← reports]
    exact adjacentFibre_covers rule state
  · rcases supported with rfl | rfl <;> decide +kernel

private theorem three_projected (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ProjectsTo (twoTileHistory rule) (adjacentEraseRight 4)
      ([constantSnapshot, constantSnapshot, constantSnapshot].map (adjacentEraseRight 4)) := by
  apply ((twoAdjacentTiles rule).projectsTo_iff_traceAllowed (twoAdjacentTiles rule).emit _ _ _).mpr
  rcases supported with rfl | rfl
  · exact reachable_trace life (adjacentEraseRight 4) (36,22) (462,162)
      [1,3,0,0,1,0,3,0,3,3,3,0,0,0,3] [3,3] _ (by decide +kernel)
  · exact reachable_trace highLife (adjacentEraseRight 4) (44,50) (462,162)
      [1,2,0,0,3,3,0,0,2,0,1,0,0,2,2,2,2,3,3] [3,3] _ (by decide +kernel)

/-- Omitting the right tile's fourth-indexed bit still requires windows of at least three snapshots. -/
theorem adjacent_eraseRight_four_window_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (k : Nat) (small : k < 3) :
    ¬ WindowComplete (twoTileHistory rule) [adjacentEraseRight 4] k := by
  let word := [constantSnapshot, constantSnapshot, constantSnapshot]
  intro complete
  apply three_impossible rule supported
  apply (complete word).mpr
  constructor
  · intro factor inside short
    exact (twoAdjacentTiles rule).traceAllowed_proper_factor (twoAdjacentTiles rule).emit _
      (fun _ seed command => reachFrom_next (machine := twoAdjacentTiles rule) (seeds := adjacentTileSeeds) seed command)
      (repeat_twice rule supported) (repeat_twice rule supported) inside (Nat.lt_of_le_of_lt short small)
  · intro view present
    obtain rfl := List.mem_singleton.mp present
    exact three_projected rule supported

end CVLab

import CVLab.AdjacentTriple

namespace CVLab

open BoundaryMachine

def rawAdjacentHistory (rule : Rule) : List AdjacentTileSnapshot → Prop :=
  (twoAdjacentTiles rule).TraceAllowed (twoAdjacentTiles rule).emit (fun _ => True)

def rawAdjacentFour (rule : Rule) : List AdjacentTileSnapshot :=
  if rule false 6 then [(6,107), (22,115), (26,115), (26,113)]
  else [(14,103), (20,115), (28,115), (12,115)]

private theorem raw_accepts {Visible : Type} (rule : Rule) (view : AdjacentTileSnapshot → Visible)
    (state : AdjacentTileState) (commands : List (Fin 4)) (word : List AdjacentTileSnapshot)
    (checked : (twoAdjacentTiles rule).wireTrace (view ∘ (twoAdjacentTiles rule).emit) state commands = word.map view) :
    ProjectsTo (rawAdjacentHistory rule) view (word.map view) :=
  ((twoAdjacentTiles rule).projectsTo_iff_traceAllowed (twoAdjacentTiles rule).emit _ view _).mpr
    ⟨state, trivial, .inr ⟨commands, checked⟩⟩

private theorem raw_conditions (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    let word := rawAdjacentFour rule
    ¬ rawAdjacentHistory rule word ∧
      rawAdjacentHistory rule word.dropLast ∧ rawAdjacentHistory rule word.tail ∧
      ProjectsTo (rawAdjacentHistory rule) (adjacentEraseRight 4) (word.map (adjacentEraseRight 4)) := by
  rcases supported with rfl | rfl
  · change ¬ rawAdjacentHistory life ((14,103) :: _) ∧ _
    constructor
    · apply (twoAdjacentTiles life).trace_rejected_by_fibre (twoAdjacentTiles life).emit _
        (adjacentFibre (14,103)) (14,103)
      · intro state _ label
        rw [← label]
        exact adjacentFibre_covers life state
      · decide +kernel
    · exact ⟨⟨(56,413), trivial, .inr ⟨[2,0], by decide +kernel⟩⟩,
        ⟨(82,462), trivial, .inr ⟨[0,0], by decide +kernel⟩⟩,
        raw_accepts life (adjacentEraseRight 4) (56,476) [0,0,0] _ (by decide +kernel)⟩
  · change ¬ rawAdjacentHistory highLife ((6,107) :: _) ∧ _
    constructor
    · apply (twoAdjacentTiles highLife).trace_rejected_by_fibre (twoAdjacentTiles highLife).emit _
        (adjacentFibre (6,107)) (6,107)
      · intro state _ label
        rw [← label]
        exact adjacentFibre_covers highLife state
      · decide +kernel
    · exact ⟨⟨(25,430), trivial, .inr ⟨[0,0], by decide +kernel⟩⟩,
        ⟨(91,461), trivial, .inr ⟨[0,0], by decide +kernel⟩⟩,
        raw_accepts highLife (adjacentEraseRight 4) (25,495) [0,0,0] _ (by decide +kernel)⟩

/-- Changing from reachable starts to every raw start invalidates the three-window bound. -/
theorem rawAdjacent_window_three_fails (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ WindowComplete (rawAdjacentHistory rule) [adjacentEraseRight 4] 3 := by
  intro complete
  obtain ⟨rejected, front, back, projected⟩ := raw_conditions rule supported
  apply rejected
  apply (complete (rawAdjacentFour rule)).mpr
  constructor
  · intro factor inside short
    rcases supported with rfl | rfl
    · exact (twoAdjacentTiles life).traceAllowed_proper_factor (twoAdjacentTiles life).emit _
        (fun _ _ _ => trivial) front back inside (Nat.lt_succ_of_le short)
    · exact (twoAdjacentTiles highLife).traceAllowed_proper_factor (twoAdjacentTiles highLife).emit _
        (fun _ _ _ => trivial) front back inside (Nat.lt_succ_of_le short)
  · intro view chosen
    obtain rfl := List.mem_singleton.mp chosen
    exact projected

end CVLab

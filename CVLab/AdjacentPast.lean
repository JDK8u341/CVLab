import CVLab.PastReachability
import CVLab.TwoAdjacentTiles
import CVLab.FourSlotStencil

namespace CVLab

open BoundaryMachine

abbrev AdjacentSeamLetter := Fin 4 × Fin 6

def adjacentSeamReport (state : AdjacentTileState) : AdjacentSeamLetter :=
  (chainToEast state.1, chainEastCounts (chainRawToWest state.2))

def adjacentPastLeftAdvance (rule : Rule) (letter : AdjacentSeamLetter) (command : Fin 2) (state : Fin 512) : Fin 512 :=
  chainStencilAdvance rule command 0 (chainEastRepresentative letter.2) state

def adjacentPastRightAdvance (rule : Rule) (letter : AdjacentSeamLetter) (command : Fin 2) (state : Fin 512) : Fin 512 :=
  chainStencilAdvance rule command letter.1 0 state

def adjacentPastLeftReport (letter : AdjacentSeamLetter) (state : Fin 512) : Bool :=
  decide (chainToEast state = letter.1)

def adjacentPastRightReport (letter : AdjacentSeamLetter) (state : Fin 512) : Bool :=
  decide (chainEastCounts (chainRawToWest state) = letter.2)

def adjacentPastLeftStep (rule : Rule) : List (Fin 512) → AdjacentSeamLetter → List (Fin 512) :=
  pastCandidateStep (adjacentPastLeftAdvance rule) adjacentPastLeftReport (List.finRange 2)

def adjacentPastRightStep (rule : Rule) : List (Fin 512) → AdjacentSeamLetter → List (Fin 512) :=
  pastCandidateStep (adjacentPastRightAdvance rule) adjacentPastRightReport (List.finRange 2)

def adjacentPastLeft (rule : Rule) (past : List AdjacentSeamLetter) : List (Fin 512) :=
  pastCandidates (adjacentPastLeftAdvance rule) adjacentPastLeftReport (List.finRange 2) fourSlotSeeds past

def adjacentPastRight (rule : Rule) (past : List AdjacentSeamLetter) : List (Fin 512) :=
  pastCandidates (adjacentPastRightAdvance rule) adjacentPastRightReport (List.finRange 2) fourSlotSeeds past

private def leftSeamEdge (rule : Rule) (letter : AdjacentSeamLetter) (a b : Fin 512) : Prop :=
  adjacentPastLeftReport letter a = true ∧ ∃ u ∈ List.finRange 2, adjacentPastLeftAdvance rule letter u a = b

private def rightSeamEdge (rule : Rule) (letter : AdjacentSeamLetter) (a b : Fin 512) : Prop :=
  adjacentPastRightReport letter a = true ∧ ∃ u ∈ List.finRange 2, adjacentPastRightAdvance rule letter u a = b

private theorem adjacentSeam_update (rule : Rule) (state : AdjacentTileState) (command : Fin 4) :
    (twoAdjacentTiles rule).advance command state =
      (adjacentPastLeftAdvance rule (adjacentSeamReport state) (adjacentLeftDrive command) state.1,
       adjacentPastRightAdvance rule (adjacentSeamReport state) (adjacentRightDrive command) state.2) := by
  simp only [twoAdjacentTiles, adjacentPastLeftAdvance, adjacentPastRightAdvance, chainStencilAdvance_correct,
    adjacentSeamReport]
  change (_, _) = (chainAdvance rule (adjacentLeftDrive command) 0 (chainEastCounts (chainRawToWest state.2)) state.1, _)
  rw [chainAdvance_eq_raw]

private theorem adjacentSeam_edge (rule : Rule) (letter : AdjacentSeamLetter) (a b : AdjacentTileState) :
    (twoAdjacentTiles rule).reportedEdge adjacentSeamReport letter a b ↔
      leftSeamEdge rule letter a.1 b.1 ∧ rightSeamEdge rule letter a.2 b.2 := by
  simp only [reportedEdge, leftSeamEdge, rightSeamEdge, adjacentPastLeftReport, adjacentPastRightReport,
    decide_eq_true_eq, mem_finRange, true_and]
  constructor
  · rintro ⟨rfl, command, rfl⟩
    rw [adjacentSeam_update]
    exact ⟨⟨rfl, adjacentLeftDrive command, rfl⟩, ⟨rfl, adjacentRightDrive command, rfl⟩⟩
  · rintro ⟨⟨left, u, movesL⟩, ⟨right, v, movesR⟩⟩
    have letters : adjacentSeamReport a = letter := Prod.ext left right
    refine ⟨letters, ⟨u.val + 2 * v.val, by have := u.isLt; have := v.isLt; omega⟩, ?_⟩
    rw [adjacentSeam_update, letters]
    have leftDrive : adjacentLeftDrive ⟨u.val + 2 * v.val, by have := u.isLt; have := v.isLt; omega⟩ = u := by
      apply Fin.ext
      change (u.val + 2 * v.val) % 2 = u.val
      have := u.isLt
      omega
    have rightDrive : adjacentRightDrive ⟨u.val + 2 * v.val, by have := u.isLt; have := v.isLt; omega⟩ = v := by
      apply Fin.ext
      change (u.val + 2 * v.val) / 2 = v.val
      have := u.isLt
      omega
    rw [leftDrive, rightDrive]
    exact Prod.ext movesL movesR

def adjacentPastPossible (rule : Rule) (past : List AdjacentSeamLetter) (state : AdjacentTileState) : Prop :=
  ∃ seed ∈ adjacentTileSeeds, ∃ commands,
    (twoAdjacentTiles rule).pastReports adjacentSeamReport seed commands = past ∧
      (twoAdjacentTiles rule).run seed commands = state

/-- A local candidate search on each side gives the exact joint state set for any prescribed seam history. -/
theorem adjacentPastPossible_iff (rule : Rule) (past : List AdjacentSeamLetter) (state : AdjacentTileState) :
    adjacentPastPossible rule past state ↔
      state.1 ∈ adjacentPastLeft rule past ∧ state.2 ∈ adjacentPastRight rule past := by
  unfold adjacentPastPossible
  rw [← (twoAdjacentTiles rule).pastEndpoints_iff_runs adjacentSeamReport (· ∈ adjacentTileSeeds),
    pastEndpoints_congr (adjacentSeam_edge rule)]
  have seeds : (· ∈ adjacentTileSeeds) =
      (fun a : AdjacentTileState => a.1 ∈ fourSlotSeeds ∧ a.2 ∈ fourSlotSeeds) := by
    funext a
    apply propext
    simp [adjacentTileSeeds, List.mem_flatMap, List.mem_map, Prod.ext_iff]
  rw [seeds, pastEndpoints_pair]
  exact and_congr (pastCandidates_exact _ _ _ _ _ _).symm (pastCandidates_exact _ _ _ _ _ _).symm

end CVLab

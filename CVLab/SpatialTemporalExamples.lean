import CVLab.SpatialTemporal

namespace CVLab

private def exampleSeeds : Fin 2 → List (Fin 512) :=
  Fin.cases [37] (fun _ => [25])

private def exampleCommands (firstMayVary : Bool) (t : Fin 2) (tile : Fin 2) (drive : Fin 2) : Bool :=
  if t = 0 then (firstMayVary && (tile == 0)) || (drive == tile) else drive == 0

private def exampleEndpoint : Fin 2 → Fin 128 := Fin.cases 89 (fun _ => 6)

private theorem exampleSeeds_silent (i : Fin 2) (state : Fin 512) (given : state ∈ exampleSeeds i) :
    chainToEast state = 0 := by
  have allowed : ∀ tile : Fin 2, (exampleSeeds tile).all (fun seed => decide (chainToEast seed = 0)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp (allowed i) state given)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 65000000 in
/-- Across two adjoining tiles, hiding the left tile's first drive changes the set of final snapshots. -/
theorem twoStepEndpoint_hidden_command (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    PlanarEndpointAt rule (fun i state => state ∈ exampleSeeds i)
      (fun t i u => exampleCommands true t i u = true) exampleEndpoint ∧
      ¬ PlanarEndpointAt rule (fun i state => state ∈ exampleSeeds i)
        (fun t i u => exampleCommands false t i u = true) exampleEndpoint := by
  rw [← planarEndpointQuietCheck_exact rule exampleSeeds exampleSeeds_silent,
    ← planarEndpointQuietCheck_exact rule exampleSeeds exampleSeeds_silent]
  rcases supported with rfl | rfl <;> decide +kernel

end CVLab

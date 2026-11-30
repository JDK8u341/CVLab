import CVLab.SparsePlanarPerturbation

open CVLab

private def backdrop : Trace := fun site => finitePattern diagonalEater site.2

private def pulseOffset (offset : Point) : PlanarPatch := Std.TreeSet.ofList (glider0.map (add offset))

private theorem steady (rule : Rule) (supported : rule = life ∨ rule = highLife) (tick : Nat) :
    layer backdrop (tick+1) = step rule (layer backdrop tick) :=
  (eaterLocal_phases rule supported false).1.symm

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 25000 in
private theorem recovered (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (runPlanarPatch rule backdrop 8 0 (pulseOffset (-1,-1))).isEmpty = true := by
  rcases supported with rfl | rfl <;> decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 25000 in
private theorem removed (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    (runPlanarPatch rule backdrop 12 0 (pulseOffset (-2,-1))).toList = (Std.TreeSet.ofList diagonalEater).toList := by
  rcases supported with rfl | rfl <;> decide +kernel

-- After the first eight updates the simulator can skip any remaining time.
example (rule : Rule) (supported : rule = life ∨ rule = highLife) (more : Nat) :
    evolve rule (8+more) (applyPlanarPatch (finitePattern diagonalEater) (pulseOffset (-1,-1))) =
      finitePattern diagonalEater := by
  have exactness := runPlanarPatch_exact rule backdrop (steady rule supported) (8+more) 0 (pulseOffset (-1,-1))
  rw [runPlanarPatch_add,runPlanarPatch_empty _ _ _ _ _ (recovered rule supported),
    applyPlanarPatch_empty _ _ (recovered rule supported)] at exactness
  exact exactness

-- A one-step transverse displacement of the incoming path destroys the eater.
example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    evolve rule 12 (applyPlanarPatch (finitePattern diagonalEater) (pulseOffset (-2,-1))) = emptyConfig := by
  have exactness := runPlanarPatch_exact rule backdrop (steady rule supported) 12 0 (pulseOffset (-2,-1))
  change evolve rule 12 (applyPlanarPatch (layer backdrop 0) (pulseOffset (-2,-1))) = emptyConfig
  rw [exactness]
  funext site
  have belongs : (Std.TreeSet.ofList diagonalEater : PlanarPatch).contains site = finitePattern diagonalEater site := by
    apply Bool.eq_iff_iff.mpr
    change site ∈ (Std.TreeSet.ofList diagonalEater : PlanarPatch) ↔ _
    exact Std.TreeSet.mem_ofList
  rw [applyPlanarPatch,← Std.TreeSet.contains_toList,removed rule supported,Std.TreeSet.contains_toList,belongs]
  exact Bool.xor_self _

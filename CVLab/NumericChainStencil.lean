import CVLab.FourSlotStencil

namespace CVLab

private inductive NumericSite where
  | centre (index driver : Nat)
  | west (index : Nat)
  | east (index : Nat)
  deriving DecidableEq

private def coordinateSite (p : Point) : NumericSite :=
  if p.1 = 3 then .east (chainEastSites.idxOf p)
  else if p.1 = -1 then .west (chainWestSites.idxOf p)
  else .centre (fourSlotBoard.cells.idxOf p) (fourSlotBoard.inlet.idxOf p)

private def NumericSite.read (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8) : NumericSite → Bool
  | .centre cell driver => state.val.testBit cell || drive.val.testBit driver
  | .west index => west.val.testBit index
  | .east index => east.val.testBit index

private theorem coordinateSite_exact (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (p : Point) :
    (coordinateSite p).read state drive west east = chainInputConfig state drive west east p := by
  by_cases onEast : p.1 = 3 <;> by_cases onWest : p.1 = -1 <;>
    simp [coordinateSite, NumericSite.read, chainInputConfig, selectSites, rowIsEast, onEast, onWest, decodeSites, tileInput]

private def derivedNeighborhoods : List (NumericSite × List NumericSite) :=
  fourSlotBoard.cells.map fun p => (coordinateSite p, moore.map fun d => coordinateSite (add p d))

private def numericNeighborhoods : List (NumericSite × List NumericSite) := [
  (.centre 0 1,
    [.west 2, .centre 9 1, .centre 9 1, .west 2, .centre 3 1, .west 0, .centre 1 1, .centre 4 1]),
  (.centre 1 1,
    [.west 2, .centre 0 1, .centre 3 1, .west 0, .centre 4 1, .west 1, .centre 2 1, .centre 5 1]),
  (.centre 2 1,
    [.west 0, .centre 1 1, .centre 4 1, .west 1, .centre 5 1, .west 2, .centre 9 1, .centre 7 1]),
  (.centre 3 1,
    [.centre 9 1, .centre 9 1, .centre 9 1, .centre 0 1, .centre 9 1, .centre 1 1, .centre 4 1, .centre 8 1]),
  (.centre 4 1,
    [.centre 0 1, .centre 3 1, .centre 9 1, .centre 1 1, .centre 8 1, .centre 2 1, .centre 5 1, .centre 6 1]),
  (.centre 5 1,
    [.centre 1 1, .centre 4 1, .centre 8 1, .centre 2 1, .centre 6 1, .centre 9 1, .centre 7 1, .centre 9 1]),
  (.centre 6 1,
    [.centre 4 1, .centre 8 1, .east 1, .centre 5 1, .east 2, .centre 7 1, .centre 9 1, .east 3]),
  (.centre 7 1,
    [.centre 2 1, .centre 5 1, .centre 6 1, .centre 9 1, .centre 9 1, .centre 9 1, .centre 9 1, .centre 9 0]),
  (.centre 8 1,
    [.centre 3 1, .centre 9 1, .east 0, .centre 4 1, .east 1, .centre 5 1, .centre 6 1, .east 2])]

private theorem numericNeighborhoods_exact : numericNeighborhoods = derivedNeighborhoods := by decide +kernel

private def readNeighborhood (rule : Rule) (read : NumericSite → Bool) (row : NumericSite × List NumericSite) : Bool :=
  rule (read row.1) (row.2.countP read)

private theorem readNeighborhood_exact (rule : Rule) (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8)
    (p : Point) :
    readNeighborhood rule (NumericSite.read state drive west east) (coordinateSite p, moore.map (fun d => coordinateSite (add p d))) =
      step rule (chainInputConfig state drive west east) p := by
  change rule ((coordinateSite p).read state drive west east)
    ((moore.map (fun d => coordinateSite (add p d))).countP (NumericSite.read state drive west east)) = _
  rw [List.countP_map]
  simp only [Function.comp_def, coordinateSite_exact, step, neighborCount, List.countP_eq_length_filter]

/-- Evaluate the checked numeric stencil without recomputing any coordinate lookup. -/
def numericChainAdvance (rule : Rule) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (state : Fin 512) : Fin 512 :=
  ⟨packBits (fun i => (numericNeighborhoods[i]?).elim false (readNeighborhood rule (NumericSite.read state drive west east)))
    0 9, packBits_bound _ 9⟩

theorem numericChainAdvance_exact (rule : Rule) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (state : Fin 512) :
    numericChainAdvance rule drive west east state = chainRawAdvance rule drive west east state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 9
  · have fits : i < fourSlotBoard.cells.length := inside
    have lookup : numericNeighborhoods[i]? = some
        (coordinateSite fourSlotBoard.cells[i], moore.map fun d => coordinateSite (add fourSlotBoard.cells[i] d)) := by
      rw [numericNeighborhoods_exact]
      simp [derivedNeighborhoods, List.getElem?_eq_getElem fits]
    simp only [numericChainAdvance, chainRawAdvance, encodeSites, testBit_packBits, Nat.zero_add, Nat.zero_le, true_and,
      if_pos inside, if_pos fits, lookup, List.getElem?_eq_getElem fits, Option.elim_some, Option.getD_some,
      readNeighborhood_exact]
  · have outside : ¬ i < fourSlotBoard.cells.length := inside
    simp only [numericChainAdvance, chainRawAdvance, encodeSites, testBit_packBits, Nat.zero_add, Nat.zero_le, true_and,
      if_neg inside, if_neg outside]

end CVLab

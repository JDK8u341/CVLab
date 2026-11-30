import CVLab.FourSlotChain

namespace CVLab

private inductive ChainRead where
  | centre (cell drive : Nat)
  | west (index : Nat)
  | east (index : Nat)

private def chainReadAt (p : Point) : ChainRead :=
  if p.1 = 3 then .east (chainEastSites.idxOf p)
  else if p.1 = -1 then .west (chainWestSites.idxOf p)
  else .centre (fourSlotBoard.cells.idxOf p) (fourSlotBoard.inlet.idxOf p)

private def ChainRead.eval (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8) : ChainRead → Bool
  | .centre cell driver => state.val.testBit cell || drive.val.testBit driver
  | .west index => west.val.testBit index
  | .east index => east.val.testBit index

private theorem chainReadAt_correct (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (p : Point) :
    (chainReadAt p).eval state drive west east = chainInputConfig state drive west east p := by
  by_cases onEast : p.1 = 3 <;> by_cases onWest : p.1 = -1 <;>
    simp [chainReadAt, ChainRead.eval, chainInputConfig, selectSites, rowIsEast, onEast, onWest, decodeSites, tileInput]

private def chainStencils : List (ChainRead × List ChainRead) :=
  fourSlotBoard.cells.map fun p => (chainReadAt p, moore.map fun d => chainReadAt (add p d))

private def stencilBit (rule : Rule) (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8)
    (stencil : ChainRead × List ChainRead) : Bool :=
  rule (stencil.1.eval state drive west east) (stencil.2.countP (ChainRead.eval state drive west east))

private theorem stencilBit_correct (rule : Rule) (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (p : Point) :
    stencilBit rule state drive west east (chainReadAt p, moore.map (fun d => chainReadAt (add p d))) =
      step rule (chainInputConfig state drive west east) p := by
  change rule ((chainReadAt p).eval state drive west east)
      ((moore.map fun d => chainReadAt (add p d)).countP (ChainRead.eval state drive west east)) = _
  rw [List.countP_map]
  simp only [Function.comp_def, chainReadAt_correct, step, neighborCount, List.countP_eq_length_filter]

/-- The local lookup schedule hoists all coordinate searches out of the repeated transition checks. -/
def chainStencilAdvance (rule : Rule) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (state : Fin 512) : Fin 512 :=
  ⟨packBits (fun i => (chainStencils[i]?).elim false (stencilBit rule state drive west east)) 0 9, packBits_bound _ 9⟩

theorem chainStencilAdvance_correct (rule : Rule) (drive : Fin 2) (west : Fin 4) (east : Fin 8) (state : Fin 512) :
    chainStencilAdvance rule drive west east state = chainRawAdvance rule drive west east state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 9
  · have fits : i < fourSlotBoard.cells.length := inside
    have lookup : chainStencils[i]? = some
        (chainReadAt fourSlotBoard.cells[i], moore.map fun d => chainReadAt (add fourSlotBoard.cells[i] d)) := by
      simp [chainStencils, List.getElem?_eq_getElem fits]
    simp only [chainStencilAdvance, chainRawAdvance, encodeSites, testBit_packBits, Nat.zero_add, Nat.zero_le, true_and,
      if_pos inside, if_pos fits, lookup, List.getElem?_eq_getElem fits, Option.elim_some, Option.getD_some, stencilBit_correct]
  · have outside : ¬ i < fourSlotBoard.cells.length := inside
    simp only [chainStencilAdvance, chainRawAdvance, encodeSites, testBit_packBits, Nat.zero_add, Nat.zero_le, true_and,
      if_neg inside, if_neg outside]

end CVLab

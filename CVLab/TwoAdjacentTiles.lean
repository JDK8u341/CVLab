import CVLab.AdjacentChainHistory
import CVLab.WireLasso

namespace CVLab

open BoundaryMachine

abbrev AdjacentTileState := Fin 512 × Fin 512
abbrev AdjacentTileSnapshot := Fin 128 × Fin 128

def adjacentLeftDrive (command : Fin 4) : Fin 2 := ⟨command.val % 2, Nat.mod_lt _ (by decide)⟩
def adjacentRightDrive (command : Fin 4) : Fin 2 := ⟨command.val / 2, by have := command.isLt; omega⟩

def tileSnapshot (state : Fin 512) : Fin 128 := ⟨state.val / 4, by have := state.isLt; omega⟩

def twoAdjacentTiles (rule : Rule) : BoundaryMachine AdjacentTileState (Fin 4) AdjacentTileSnapshot where
  emit state := (tileSnapshot state.1, tileSnapshot state.2)
  advance command state :=
    (chainRawAdvance rule (adjacentLeftDrive command) 0 (chainRawToWest state.2) state.1,
     chainRawAdvance rule (adjacentRightDrive command) (chainToEast state.1) 0 state.2)

def twoAdjacentPlanar (rule : Rule) : BoundaryMachine AdjacentTileState (Fin 4) AdjacentTileSnapshot where
  emit state :=
    let visible := (placedFourSlotMachine 2 3 rule).emit (fourSlotPairValues state.1 state.2)
    (visible 0, visible 1)
  advance command state :=
    let next := (placedFourSlotMachine 2 3 rule).advance
      (fourSlotPairValues (adjacentLeftDrive command) (adjacentRightDrive command)) (fourSlotPairValues state.1 state.2)
    (next 0, next 1)

theorem twoAdjacentTiles_planar (rule : Rule) : twoAdjacentTiles rule = twoAdjacentPlanar rule := by
  apply (BoundaryMachine.mk.injEq ..).mpr
  constructor
  · funext command state
    apply Prod.ext
    · change _ = (placedFourSlotMachine 2 3 rule).advance _ _ 0
      rw [placedFourSlot_raw_advance]
      rfl
    · change _ = (placedFourSlotMachine 2 3 rule).advance _ _ 1
      rw [placedFourSlot_raw_advance]
      rfl
  · funext state
    have read (s : Fin 512) : (fourSlotSource rule).emit s = tileSnapshot s :=
      (by decide +kernel : ∀ s : Fin 512, (fourSlotSource life).emit s = tileSnapshot s) s
    apply Prod.ext
    · change _ = (placedFourSlotMachine 2 3 rule).emit _ 0
      rw [placedFourSlot_chain_emit, read]
      rfl
    · change _ = (placedFourSlotMachine 2 3 rule).emit _ 1
      rw [placedFourSlot_chain_emit, read]
      rfl

def adjacentTileSeeds : List AdjacentTileState :=
  fourSlotSeeds.flatMap fun a => fourSlotSeeds.map fun b => (a,b)

def twoTileHistory (rule : Rule) : List AdjacentTileSnapshot → Prop :=
  (twoAdjacentTiles rule).TraceAllowed (twoAdjacentTiles rule).emit ((twoAdjacentTiles rule).ReachFrom adjacentTileSeeds)

def adjacentFibre (snapshot : AdjacentTileSnapshot) : List AdjacentTileState :=
  (List.finRange 4).flatMap fun a => (List.finRange 4).map fun b =>
    (decodeChainTile snapshot.1 a, decodeChainTile snapshot.2 b)

theorem adjacentFibre_covers (rule : Rule) (state : AdjacentTileState) :
    state ∈ adjacentFibre ((twoAdjacentTiles rule).emit state) := by
  let a : Fin 4 := ⟨state.1.val % 4, Nat.mod_lt _ (by decide)⟩
  let b : Fin 4 := ⟨state.2.val % 4, Nat.mod_lt _ (by decide)⟩
  apply List.mem_flatMap.mpr
  refine ⟨a, mem_finRange a, List.mem_map.mpr ⟨b, mem_finRange b, ?_⟩⟩
  apply Prod.ext
  · apply Fin.ext
    change 4 * (state.1.val / 4) + state.1.val % 4 = state.1.val
    omega
  · apply Fin.ext
    change 4 * (state.2.val / 4) + state.2.val % 4 = state.2.val
    omega

def adjacentLeftView (snapshot : AdjacentTileSnapshot) : Nat := snapshot.1.val
def adjacentRightView (snapshot : AdjacentTileSnapshot) : Nat := snapshot.2.val

def adjacentEraseLeft (column : Nat) (snapshot : AdjacentTileSnapshot) : Nat :=
  128 * (snapshot.1.val &&& (127 - 2 ^ column)) + snapshot.2.val

end CVLab

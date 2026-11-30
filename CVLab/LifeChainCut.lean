import CVLab.AdjacentLifeForbidden
import CVLab.FourSlotStencil

namespace CVLab

open BoundaryMachine

abbrev LifeChainState (extra : Nat) := Fin (extra + 3) → Fin 512
abbrev LifeChainSnapshot (extra : Nat) := Fin (extra + 3) → Fin 128

def chainFirst (extra : Nat) : Fin (extra + 3) := ⟨0, by omega⟩
def chainSecond (extra : Nat) : Fin (extra + 3) := ⟨1, by omega⟩
def chainThird (extra : Nat) : Fin (extra + 3) := ⟨2, by omega⟩

def padAdjacentPair {α : Type} (extra : Nat) (fallback : α) (pair : α × α) (i : Fin (extra + 3)) : α :=
  if i.val = 0 then pair.1 else if i.val = 1 then pair.2 else fallback

private theorem prev_first {α : Type} (extra : Nat) (fallback : α) (source : Fin (extra + 3) → α) :
    chainPrevious fallback source (chainFirst extra) = fallback := by simp [chainPrevious, chainFirst]

private theorem prev_second {α : Type} (extra : Nat) (fallback : α) (source : Fin (extra + 3) → α) :
    chainPrevious fallback source (chainSecond extra) = source (chainFirst extra) := by
  simp [chainPrevious, chainFirst, chainSecond]

private theorem prev_third {α : Type} (extra : Nat) (fallback : α) (source : Fin (extra + 3) → α) :
    chainPrevious fallback source (chainThird extra) = source (chainSecond extra) := by
  simp [chainPrevious, chainThird, chainSecond]

private theorem next_first {α : Type} (extra : Nat) (fallback : α) (source : Fin (extra + 3) → α) :
    chainNext fallback source (chainFirst extra) = source (chainSecond extra) := by
  have fits : 1 < extra + 3 := by omega
  simp [chainNext, chainFirst, chainSecond, fits]

private theorem next_second {α : Type} (extra : Nat) (fallback : α) (source : Fin (extra + 3) → α) :
    chainNext fallback source (chainSecond extra) = source (chainThird extra) := by
  have fits : 2 < extra + 3 := by omega
  simp [chainNext, chainSecond, chainThird, fits]

def unpackChainDrive {n : Nat} (drive : Fin (2 ^ n)) (i : Fin n) : Fin 2 :=
  if drive.val.testBit i.val then 1 else 0

def packChainDrive {n : Nat} (drive : Fin n → Fin 2) : Fin (2 ^ n) :=
  ⟨packBits (fun i => if fits : i < n then (drive ⟨i,fits⟩).val.testBit 0 else false) 0 n, packBits_bound _ n⟩

theorem unpackChainDrive_pack {n : Nat} (drive : Fin n → Fin 2) : unpackChainDrive (packChainDrive drive) = drive := by
  funext i
  have sensible : ∀ x : Fin 2, (if x.val.testBit 0 then (1 : Fin 2) else 0) = x := by decide
  simpa [unpackChainDrive, packChainDrive, testBit_packBits, i.isLt] using sensible (drive i)

def packedLifeChain (extra : Nat) : BoundaryMachine (LifeChainState extra) (Fin (2 ^ (extra + 3))) (LifeChainSnapshot extra) where
  emit := (placedFourSlotMachine (extra + 3) 3 life).emit
  advance drive := (placedFourSlotMachine (extra + 3) 3 life).advance (unpackChainDrive drive)

def padAdjacentDrive (extra : Nat) (drive : Fin 4) : Fin (2 ^ (extra + 3)) :=
  packChainDrive (padAdjacentPair extra 0 (adjacentLeftDrive drive, adjacentRightDrive drive))

private theorem clear_tile (west : Fin 4) :
    chainRawAdvance life 0 west 0 0 = 0 :=
  (by decide +kernel : ∀ west : Fin 4, chainRawAdvance life 0 west 0 0 = 0) west

private theorem rawZero : chainRawToWest (0 : Fin 512) = 0 := by decide +kernel

private theorem no_east_beyond_first (state : AdjacentTileState) (extra : Nat) (i : Fin (extra + 3))
    (outside : 1 ≤ i.val) :
    chainNext 0 (chainRawToWest ∘ padAdjacentPair extra 0 state) i = 0 := by
  unfold chainNext
  split
  · change chainRawToWest (padAdjacentPair extra 0 state ⟨i.val + 1, _⟩) = 0
    have first : i.val + 1 ≠ 0 := by omega
    have second : i.val + 1 ≠ 1 := by omega
    simp [padAdjacentPair, first, second, rawZero]
  · rfl

theorem padAdjacent_advance (extra : Nat) (drive : Fin 4) (state : AdjacentTileState) :
    (packedLifeChain extra).advance (padAdjacentDrive extra drive) (padAdjacentPair extra 0 state) =
      padAdjacentPair extra 0 ((twoAdjacentTiles life).advance drive state) := by
  funext i
  change (placedFourSlotMachine (extra + 3) 3 life).advance (unpackChainDrive (padAdjacentDrive extra drive)) _ i = _
  rw [placedFourSlot_raw_advance, padAdjacentDrive, unpackChainDrive_pack]
  by_cases first : i.val = 0
  · have eq : i = chainFirst extra := Fin.ext first
    subst i
    rw [prev_first, next_first]
    simp [padAdjacentPair, chainFirst, chainSecond, twoAdjacentTiles]
  · by_cases second : i.val = 1
    · have eq : i = chainSecond extra := Fin.ext second
      subst i
      rw [prev_second, no_east_beyond_first _ _ _ (show 1 ≤ (1 : Nat) from Nat.le_refl _)]
      simp [padAdjacentPair, chainFirst, chainSecond, twoAdjacentTiles]
    · rw [no_east_beyond_first _ _ _ (by omega)]
      simp [padAdjacentPair, first, second, clear_tile]

private theorem physicalTileSnapshot (rule : Rule) (state : Fin 512) :
    (fourSlotSource rule).emit state = tileSnapshot state :=
  (by decide +kernel : ∀ s : Fin 512, (fourSlotSource life).emit s = tileSnapshot s) state

theorem padAdjacent_emit (extra : Nat) (state : AdjacentTileState) :
    (packedLifeChain extra).emit (padAdjacentPair extra 0 state) =
      padAdjacentPair extra 0 ((twoAdjacentTiles life).emit state) := by
  funext i
  change (placedFourSlotMachine (extra + 3) 3 life).emit _ i = _
  rw [placedFourSlot_chain_emit, physicalTileSnapshot]
  by_cases first : i.val = 0 <;> by_cases second : i.val = 1 <;>
    simp [padAdjacentPair, first, second, twoAdjacentTiles, tileSnapshot]

abbrev LifeCutState := AdjacentTileState × Fin 8
abbrev LifeCutSnapshot := AdjacentTileSnapshot × Fin 128

private def fromCut (summary : Fin 8) : Fin 512 := Fin.castLE (by decide) summary

private theorem rawFirstColumn (state : Fin 512) :
    (chainRawToWest state).val = state.val % 8 :=
  (by decide +kernel : ∀ state : Fin 512, (chainRawToWest state).val = state.val % 8) state

private theorem tileSnapshot_fromCut (state : Fin 512) (empty : tileSnapshot state = 0) :
    fromCut (chainRawToWest state) = state := by
  apply Fin.ext
  change (chainRawToWest state).val = state.val
  rw [rawFirstColumn]
  have size : state.val / 4 = 0 := congrArg Fin.val empty
  omega

private theorem west_column_advance (state : Fin 512) (drive : Fin 2) (west : Fin 4) (east : Fin 8) :
    chainRawToWest (chainRawAdvance life drive west east state) =
      chainRawToWest (chainRawAdvance life 0 west 0 state) := by
  unfold chainRawToWest
  apply encodeSites_congr
  intro p inColumn
  have belongs : sub p (3,0) ∈ fourSlotBoard.cells := by
    simp only [chainEastSites, List.mem_cons, List.not_mem_nil, or_false] at inColumn
    rcases inColumn with rfl | rfl | rfl <;> decide
  have x : (sub p (3,0)).1 = 0 := by
    simp only [chainEastSites, List.mem_cons, List.not_mem_nil, or_false] at inColumn
    rcases inColumn with rfl | rfl | rfl <;> decide
  unfold chainRawAdvance
  rw [decodeSites_encode_at _ _ belongs, decodeSites_encode_at _ _ belongs]
  apply step_local
  intro q near
  have noEast : q.1 ≠ 3 := by omega
  have noDrive : q ∉ fourSlotBoard.inlet := by
    have off : q.1 ≠ 2 := by omega
    intro present
    exact off (congrArg Prod.fst (List.mem_singleton.mp present))
  simp [chainInputConfig, selectSites, rowIsEast, noEast, tileInput, decodeSites_outside _ _ noDrive]

def lifeChainCut : BoundaryMachine LifeCutState (Fin 4) LifeCutSnapshot where
  emit state := ((tileSnapshot state.1.1, tileSnapshot state.1.2), tileSnapshot (fromCut state.2))
  advance command state :=
    ((chainStencilAdvance life (adjacentLeftDrive command) 0 (chainRawToWest state.1.2) state.1.1,
      chainStencilAdvance life (adjacentRightDrive command) (chainToEast state.1.1) state.2 state.1.2),
      chainRawToWest (chainStencilAdvance life 0 (chainToEast state.1.2) 0 (fromCut state.2)))

def readLifeCut {extra : Nat} (snapshot : LifeChainSnapshot extra) : LifeCutSnapshot :=
  ((snapshot (chainFirst extra), snapshot (chainSecond extra)), snapshot (chainThird extra))

def lifeCutState {extra : Nat} (state : LifeChainState extra) : LifeCutState :=
  ((state (chainFirst extra), state (chainSecond extra)), chainRawToWest (state (chainThird extra)))

def lifeCutCommand {extra : Nat} (drive : Fin (2 ^ (extra + 3))) : Fin 4 :=
  ⟨(unpackChainDrive drive (chainFirst extra)).val + 2 * (unpackChainDrive drive (chainSecond extra)).val, by
    have a := (unpackChainDrive drive (chainFirst extra)).isLt
    have b := (unpackChainDrive drive (chainSecond extra)).isLt
    omega⟩

private theorem cut_drives {extra : Nat} (drive : Fin (2 ^ (extra + 3))) :
    adjacentLeftDrive (lifeCutCommand drive) = unpackChainDrive drive (chainFirst extra) ∧
      adjacentRightDrive (lifeCutCommand drive) = unpackChainDrive drive (chainSecond extra) := by
  have a := (unpackChainDrive drive (chainFirst extra)).isLt
  have b := (unpackChainDrive drive (chainSecond extra)).isLt
  constructor <;> apply Fin.ext <;> simp only [lifeCutCommand, adjacentLeftDrive, adjacentRightDrive] <;> omega

private theorem cut_emit {extra : Nat} (state : LifeChainState extra)
    (zero : (packedLifeChain extra).emit state (chainThird extra) = 0) :
    lifeChainCut.emit (lifeCutState state) = readLifeCut ((packedLifeChain extra).emit state) := by
  have report (i : Fin (extra + 3)) : (packedLifeChain extra).emit state i = tileSnapshot (state i) := by
    exact (placedFourSlot_chain_emit life state i).trans (physicalTileSnapshot life _)
  have zeroRaw : tileSnapshot (state (chainThird extra)) = 0 := (report _).symm.trans zero
  simp only [lifeChainCut, lifeCutState, readLifeCut, report, tileSnapshot_fromCut _ zeroRaw]

private theorem cut_advance {extra : Nat} (state : LifeChainState extra) (drive : Fin (2 ^ (extra + 3)))
    (zero : (packedLifeChain extra).emit state (chainThird extra) = 0) :
    lifeChainCut.advance (lifeCutCommand drive) (lifeCutState state) = lifeCutState ((packedLifeChain extra).advance drive state) := by
  have zeroRaw : tileSnapshot (state (chainThird extra)) = 0 := by
    change (placedFourSlotMachine (extra + 3) 3 life).emit state (chainThird extra) = 0 at zero
    rw [placedFourSlot_chain_emit, physicalTileSnapshot] at zero
    exact zero
  have step (i : Fin (extra + 3)) :=
    placedFourSlot_raw_advance life state (unpackChainDrive drive) i
  obtain ⟨drive0, drive1⟩ := cut_drives drive
  change ((chainStencilAdvance life _ _ _ _, chainStencilAdvance life _ _ _ _),
      chainRawToWest (chainStencilAdvance life _ _ _ _)) =
    (((placedFourSlotMachine (extra + 3) 3 life).advance _ _ (chainFirst extra),
      (placedFourSlotMachine (extra + 3) 3 life).advance _ _ (chainSecond extra)),
      chainRawToWest ((placedFourSlotMachine (extra + 3) 3 life).advance _ _ (chainThird extra)))
  rw [step (chainFirst extra), step (chainSecond extra), step (chainThird extra)]
  simp only [chainStencilAdvance_correct, drive0, drive1, prev_first, prev_second, prev_third, next_first, next_second,
    lifeCutState, tileSnapshot_fromCut _ zeroRaw, west_column_advance, Function.comp_apply]

/-- Any history with a dark third tile restricts to the same finite cut, irrespective of the rest of the chain. -/
theorem lifeCut_history {extra : Nat} (state : LifeChainState extra) (commands : List (Fin (2 ^ (extra + 3))))
    (zero : ∀ snapshot ∈ (packedLifeChain extra).wireTrace (packedLifeChain extra).emit state commands,
      snapshot (chainThird extra) = 0) :
    lifeChainCut.wireTrace lifeChainCut.emit (lifeCutState state) (commands.map lifeCutCommand) =
      ((packedLifeChain extra).wireTrace (packedLifeChain extra).emit state commands).map readLifeCut := by
  induction commands generalizing state with
  | nil =>
    exact congrArg (fun x => [x]) (cut_emit state (zero _ (by simp [wireTrace])))
  | cons drive rest ih =>
    have dark := zero _ (by simp [wireTrace] : (packedLifeChain extra).emit state ∈
      (packedLifeChain extra).wireTrace (packedLifeChain extra).emit state (drive :: rest))
    simp only [List.map_cons, wireTrace]
    rw [cut_emit state dark, cut_advance state drive dark]
    exact congrArg ((readLifeCut ((packedLifeChain extra).emit state)) :: ·)
      (ih _ (fun snapshot member => zero snapshot (List.mem_cons_of_mem _ member)))

end CVLab

import CVLab.FourSlotChain
import CVLab.WireLasso

namespace CVLab

open BoundaryMachine

def unpackChainDrive {n : Nat} (drive : Fin (2 ^ n)) (i : Fin n) : Fin 2 :=
  if drive.val.testBit i.val then 1 else 0

def packChainDrive {n : Nat} (drive : Fin n → Fin 2) : Fin (2 ^ n) :=
  ⟨packBits (fun i => if fits : i < n then (drive ⟨i,fits⟩).val.testBit 0 else false) 0 n, packBits_bound _ n⟩

theorem unpackChainDrive_pack {n : Nat} (drive : Fin n → Fin 2) : unpackChainDrive (packChainDrive drive) = drive := by
  funext i
  have sensible : ∀ x : Fin 2, (if x.val.testBit 0 then (1 : Fin 2) else 0) = x := by decide
  simpa [unpackChainDrive, packChainDrive, testBit_packBits, i.isLt] using sensible (drive i)

def packedFourSlotChain (rule : Rule) (size : Nat) :
    BoundaryMachine (Fin size → Fin 512) (Fin (2 ^ size)) (Fin size → Fin 128) where
  emit := (placedFourSlotMachine size 3 rule).emit
  advance drive := (placedFourSlotMachine size 3 rule).advance (unpackChainDrive drive)

/-- Extension of a word of tile values by identical values on the right. -/
def padChainRight {α : Type} {size : Nat} (extra : Nat) (blank : α) (word : Fin size → α)
    (i : Fin (size + extra)) : α :=
  if inside : i.val < size then word ⟨i.val, inside⟩ else blank

private theorem predecessor_pad {α β : Type} {size extra : Nat} (read : α → β) (fallback : β)
    (blank : α) (word : Fin size → α) (i : Fin (size + extra)) (inside : i.val < size) :
    chainPrevious fallback (read ∘ padChainRight extra blank word) i =
      chainPrevious fallback (read ∘ word) ⟨i.val, inside⟩ := by
  by_cases neighbor : 0 < i.val
  · have previous : i.val - 1 < size := by omega
    simp [chainPrevious, padChainRight, neighbor, previous]
  · simp [chainPrevious, neighbor]

private theorem successor_pad {α β : Type} {size extra : Nat} (read : α → β) (fallback : β)
    (blank : α) (readsBlank : read blank = fallback) (word : Fin size → α) (i : Fin (size + extra)) :
    chainNext fallback (read ∘ padChainRight extra blank word) i =
      if neighbor : i.val + 1 < size then read (word ⟨i.val + 1, neighbor⟩) else fallback := by
  by_cases small : i.val + 1 < size
  · have large : i.val + 1 < size + extra := by omega
    simp [chainNext, padChainRight, small, large]
  · by_cases large : i.val + 1 < size + extra <;>
      simp [chainNext, padChainRight, small, large, readsBlank]

def padChainRightDrive {size : Nat} (extra : Nat) (drive : Fin (2 ^ size)) : Fin (2 ^ (size + extra)) :=
  packChainDrive (padChainRight extra 0 (unpackChainDrive drive))

private theorem rawWest_zero : chainRawToWest 0 = 0 := by decide +kernel

/-- If a dark tile stays dark under any incoming west message alone, appending dark
tiles with zero drive preserves the evolution on the original chain. -/
theorem padChainRight_advance (rule : Rule)
    (dark : ∀ west : Fin 4, chainRawAdvance rule 0 west 0 0 = 0)
    {size : Nat} (extra : Nat) (state : Fin size → Fin 512) (command : Fin (2 ^ size)) :
    (packedFourSlotChain rule (size + extra)).advance (padChainRightDrive extra command) (padChainRight extra 0 state) =
      padChainRight extra 0 ((packedFourSlotChain rule size).advance command state) := by
  funext i
  change (placedFourSlotMachine (size + extra) 3 rule).advance (unpackChainDrive (padChainRightDrive extra command)) _ i = _
  rw [placedFourSlot_raw_advance, padChainRightDrive, unpackChainDrive_pack,
    successor_pad chainRawToWest 0 0 rawWest_zero state i]
  by_cases inside : i.val < size
  · rw [predecessor_pad chainToEast 0 0 state i inside]
    simp only [padChainRight, dif_pos inside]
    change _ = (placedFourSlotMachine size 3 rule).advance (unpackChainDrive command) state ⟨i.val, inside⟩
    rw [placedFourSlot_raw_advance]
    rfl
  · have ends : ¬ i.val + 1 < size := by omega
    simpa only [padChainRight, dif_neg inside, dif_neg ends] using dark
      (chainPrevious 0 (chainToEast ∘ padChainRight extra 0 state) i)

theorem padChainRight_emit (rule : Rule) {size : Nat} (extra : Nat) (state : Fin size → Fin 512) :
    (packedFourSlotChain rule (size + extra)).emit (padChainRight extra 0 state) =
      padChainRight extra 0 ((packedFourSlotChain rule size).emit state) := by
  funext i
  change (placedFourSlotMachine (size + extra) 3 rule).emit _ i = _
  rw [placedFourSlot_chain_emit]
  by_cases inside : i.val < size
  · simp only [padChainRight, dif_pos inside]
    exact (placedFourSlot_chain_emit rule state ⟨i.val, inside⟩).symm
  · simp only [padChainRight, dif_neg inside]
    exact (by decide +kernel : (fourSlotSource life).emit 0 = 0)

def chainFromSparseSeeds (rule : Rule) (size : Nat) (state : Fin size → Fin 512) : Prop :=
  ∃ seed : Fin size → Fin 512, (∀ i, seed i ∈ fourSlotSeeds) ∧
    ∃ commands, (packedFourSlotChain rule size).run seed commands = state

def sparseChainHistory (rule : Rule) (size : Nat) : List (Fin size → Fin 128) → Prop :=
  (packedFourSlotChain rule size).TraceAllowed (packedFourSlotChain rule size).emit (chainFromSparseSeeds rule size)

theorem padChainRight_run (rule : Rule) (dark : ∀ west : Fin 4, chainRawAdvance rule 0 west 0 0 = 0)
    {size : Nat} (extra : Nat) (state : Fin size → Fin 512) (commands : List (Fin (2 ^ size))) :
    (packedFourSlotChain rule (size + extra)).run (padChainRight extra 0 state) (commands.map (padChainRightDrive extra)) =
      padChainRight extra 0 ((packedFourSlotChain rule size).run state commands) := by
  induction commands generalizing state with
  | nil => rfl
  | cons command rest ih =>
    simp only [List.map_cons, run, padChainRight_advance rule dark, ih]

private theorem padChainRight_trace (rule : Rule) (dark : ∀ west : Fin 4, chainRawAdvance rule 0 west 0 0 = 0)
    {size : Nat} (extra : Nat) (state : Fin size → Fin 512) (commands : List (Fin (2 ^ size))) :
    (packedFourSlotChain rule (size + extra)).wireTrace (packedFourSlotChain rule (size + extra)).emit
      (padChainRight extra 0 state) (commands.map (padChainRightDrive extra)) =
      ((packedFourSlotChain rule size).wireTrace (packedFourSlotChain rule size).emit state commands).map (padChainRight extra 0) := by
  induction commands generalizing state with
  | nil => simp only [List.map_nil, wireTrace, padChainRight_emit, List.map_cons]
  | cons command rest ih =>
    simp only [List.map_cons, wireTrace, padChainRight_emit, padChainRight_advance rule dark, ih]

/-- Every reachable history extends by a dark right tail, including the startup from seeds. -/
theorem sparseChainHistory_pad_right (rule : Rule)
    (dark : ∀ west : Fin 4, chainRawAdvance rule 0 west 0 0 = 0)
    {size : Nat} (extra : Nat) (word : List (Fin size → Fin 128)) (allowed : sparseChainHistory rule size word) :
    sparseChainHistory rule (size + extra) (word.map (padChainRight extra 0)) := by
  obtain ⟨state, ⟨seed, given, startup, rfl⟩, trace⟩ := allowed
  have blank : (0 : Fin 512) ∈ fourSlotSeeds := by decide +kernel
  have paddedSeed (i : Fin (size + extra)) : padChainRight extra 0 seed i ∈ fourSlotSeeds := by
    unfold padChainRight
    split
    · exact given _
    · exact blank
  refine ⟨padChainRight extra 0 _, ⟨padChainRight extra 0 seed, paddedSeed, startup.map (padChainRightDrive extra),
    padChainRight_run rule dark extra seed startup⟩, ?_⟩
  rcases trace with rfl | ⟨commands, witnessed⟩
  · exact .inl rfl
  · exact .inr ⟨commands.map (padChainRightDrive extra),
      (padChainRight_trace rule dark extra _ commands).trans (congrArg (List.map (padChainRight extra 0)) witnessed)⟩

end CVLab

import CVLab.TiledFourSlot
import CVLab.NeighborSignatures

namespace CVLab

open BoundaryMachine

def chainWestSites : List Point := [(-1,1), (-1,2)]
def chainEastSites : List Point := [(3,0), (3,1), (3,2)]

/-- The right column sends two bits east. The left column sends three raw bits west. -/
def chainToEast (state : Fin 512) : Fin 4 :=
  encodeSites chainWestSites (fun q => decodeSites fourSlotBoard.cells state (add q (3,0)))

def chainRawToWest (state : Fin 512) : Fin 8 :=
  encodeSites chainEastSites (fun q => decodeSites fourSlotBoard.cells state (sub q (3,0)))

private def rowIsEast (p : Point) : Bool := decide (p.1 = 3)

def chainInputConfig (state : Fin 512) (driver : Fin 2) (fromWest : Fin 4) (fromEast : Fin 8) : Config :=
  selectSites rowIsEast (decodeSites chainEastSites fromEast) fun p =>
    if p.1 = -1 then decodeSites chainWestSites fromWest p else tileInput state driver p

def chainRawAdvance (rule : Rule) (driver : Fin 2) (fromWest : Fin 4) (fromEast : Fin 8) (state : Fin 512) : Fin 512 :=
  encodeSites fourSlotBoard.cells (step rule (chainInputConfig state driver fromWest fromEast))

def chainPrevious {copies : Nat} {α : Type} (fallback : α) (read : Fin copies → α) (i : Fin copies) : α :=
  if bound : 0 < i.val then read ⟨i.val - 1, by omega⟩ else fallback

def chainNext {copies : Nat} {α : Type} (fallback : α) (read : Fin copies → α) (i : Fin copies) : α :=
  if bound : i.val + 1 < copies then read ⟨i.val + 1, bound⟩ else fallback

private theorem west_owned_at (y : Int) :
    ((2,y) : Point) ∈ fourSlotBoard.cells ↔ y = 1 ∨ y = 2 := by
  simp [fourSlotBoard, cornerBoard, cornerCore, or_comm]

private theorem east_owned_at (y : Int) :
    ((0,y) : Point) ∈ fourSlotBoard.cells ↔ y = 0 ∨ y = 1 ∨ y = 2 := by
  simp [fourSlotBoard, cornerBoard, cornerCore]

private theorem west_read (state : Fin 512) (driver : Fin 2) (y : Int) (belowDriver : y ≤ 3) :
    decodeSites chainWestSites (chainToEast state) (-1,y) = tileInput state driver (2,y) := by
  have driverOff : ((2,y) : Point) ∉ fourSlotBoard.inlet := by
    have different : y ≠ 4 := by omega
    simp [fourSlotBoard, different]
  have owned : ((-1,y) : Point) ∈ chainWestSites ↔ ((2,y) : Point) ∈ fourSlotBoard.cells := by
    simp [chainWestSites, west_owned_at]
  rw [tileInput, decodeSites_outside _ _ driverOff, Bool.or_false]
  by_cases present : ((-1,y) : Point) ∈ chainWestSites
  · unfold chainToEast
    rw [decodeSites_encode_at _ _ present]
    simp [add]
  · rw [decodeSites_outside _ _ present, decodeSites_outside _ _ (fun m => present (owned.mpr m))]

private theorem east_read (state : Fin 512) (driver : Fin 2) (y : Int) :
    decodeSites chainEastSites (chainRawToWest state) (3,y) = tileInput state driver (0,y) := by
  have driverOff : ((0,y) : Point) ∉ fourSlotBoard.inlet := by simp [fourSlotBoard]
  have owned : ((3,y) : Point) ∈ chainEastSites ↔ ((0,y) : Point) ∈ fourSlotBoard.cells := by
    simp [chainEastSites, east_owned_at]
  rw [tileInput, decodeSites_outside _ _ driverOff, Bool.or_false]
  by_cases present : ((3,y) : Point) ∈ chainEastSites
  · unfold chainRawToWest
    rw [decodeSites_encode_at _ _ present]
    simp [sub]
  · rw [decodeSites_outside _ _ present, decodeSites_outside _ _ (fun m => present (owned.mpr m))]

private theorem left_edge_below_driver (p : Point) (owned : p ∈ fourSlotBoard.cells) (onLeft : p.1 = 0) : p.2 ≤ 2 := by
  have check : fourSlotBoard.cells.all (fun q => decide (q.1 = 0 → q.2 ≤ 2)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp check p owned) onLeft

private theorem raw_agreement {copies : Nat} (states : Fin copies → Fin 512) (commands : Fin copies → Fin 2)
    (i : Fin copies) (p : Point) (owned : p ∈ fourSlotBoard.cells) :
    agreeWithin 1 (add p (tileOffset 3 i)) (placedFourSlotConfig 3 states commands)
      (shift (tileOffset 3 i) (chainInputConfig (states i) (commands i)
        (chainPrevious 0 (chainToEast ∘ states) i) (chainNext 0 (chainRawToWest ∘ states) i))) := by
  intro world near
  let q := sub world (tileOffset 3 i)
  have worldEq : world = add q (tileOffset 3 i) := by
    apply Prod.ext <;> simp [q, add, sub]
  have nearLocal : within 1 p q := by
    simp only [q, within, add, sub, tileOffset] at near ⊢
    omega
  have x := fourSlot_owned_x p owned
  have range : -1 ≤ q.1 ∧ q.1 ≤ 3 := by omega
  change placedFourSlotConfig 3 states commands world = chainInputConfig _ _ _ _ q
  by_cases left : q.1 = -1
  · have onLeft : p.1 = 0 := by omega
    have y := left_edge_below_driver p owned onLeft
    have below : q.2 ≤ 3 := by omega
    have notEast : q.1 ≠ 3 := by omega
    simp only [chainInputConfig, selectSites, rowIsEast, decide_eq_false notEast, Bool.false_eq_true, if_false, if_pos left]
    by_cases hasWest : 0 < i.val
    · let j : Fin copies := ⟨i.val - 1, by omega⟩
      have here : world = add (2,q.2) (tileOffset 3 j) := by
        rw [worldEq]
        apply Prod.ext <;> simp only [add, tileOffset, j] <;> omega
      rw [here, placedFourSlot_at_tile states commands j _ (by change 0 ≤ (2 : Int) ∧ (2 : Int) ≤ 2; decide),
        chainPrevious, dif_pos hasWest]
      have qEq : q = (-1,q.2) := Prod.ext left rfl
      exact (west_read (states j) (commands j) q.2 below).symm.trans
        (congrArg (decodeSites chainWestSites (chainToEast (states j))) qEq.symm)
    · have outside : world.1 < 0 := by
        rw [worldEq]
        simp only [add, tileOffset]
        omega
      rw [placedFourSlot_outside_chain states commands _ (.inl outside), chainPrevious, dif_neg hasWest]
      exact (Nat.zero_testBit _).symm
  · by_cases right : q.1 = 3
    · simp only [chainInputConfig, selectSites, rowIsEast, decide_eq_true right, if_true]
      by_cases hasEast : i.val + 1 < copies
      · let j : Fin copies := ⟨i.val + 1, hasEast⟩
        have here : world = add (0,q.2) (tileOffset 3 j) := by
          rw [worldEq]
          apply Prod.ext <;> simp only [add, tileOffset, j] <;> omega
        rw [here, placedFourSlot_at_tile states commands j _ (by change 0 ≤ (0 : Int) ∧ (0 : Int) ≤ 2; decide),
          chainNext, dif_pos hasEast]
        have qEq : q = (3,q.2) := Prod.ext right rfl
        exact (east_read (states j) (commands j) q.2).symm.trans
          (congrArg (decodeSites chainEastSites (chainRawToWest (states j))) qEq.symm)
      · have outside : 3 * (copies : Int) ≤ world.1 := by
          rw [worldEq]
          simp only [add, tileOffset]
          omega
        rw [placedFourSlot_outside_chain states commands _ (.inr outside), chainNext, dif_neg hasEast]
        exact (Nat.zero_testBit _).symm
    · rw [worldEq, placedFourSlot_at_tile states commands i q (by omega)]
      simp [chainInputConfig, selectSites, rowIsEast, right, left]

theorem placedFourSlot_raw_advance {copies : Nat} (rule : Rule) (states : Fin copies → Fin 512)
    (commands : Fin copies → Fin 2) (i : Fin copies) :
    (placedFourSlotMachine copies 3 rule).advance commands states i =
      chainRawAdvance rule (commands i) (chainPrevious 0 (chainToEast ∘ states) i)
        (chainNext 0 (chainRawToWest ∘ states) i) (states i) := by
  simp only [placedFourSlotMachine, chainRawAdvance]
  apply encodeSites_congr
  intro p owned
  have localStep := step_local rule (raw_agreement states commands i p owned)
  rwa [step_shift, shift, sub_add_offset] at localStep

theorem placedFourSlot_chain_emit {copies : Nat} (rule : Rule) (states : Fin copies → Fin 512) (i : Fin copies) :
    (placedFourSlotMachine copies 3 rule).emit states i = (fourSlotSource rule).emit (states i) := by
  simp only [placedFourSlotMachine, fourSlotSource, patchMachine]
  apply encodeSites_congr
  intro p outlet
  have localValue := placedFourSlot_at_tile states (fun _ => 0) i p (fourSlot_outlet_x p outlet)
  have ambientOff : decodeSites fourSlotBoard.inlet (0 : Fin 2) p = false := Nat.zero_testBit _
  simpa [tileInput, ambientOff] using localValue

/-- The one-way message records the first bit and the sum of the last two bits. -/
def chainEastCounts (raw : Fin 8) : Fin 6 :=
  ⟨bit (raw.val.testBit 0) + 2 * (bit (raw.val.testBit 1) + bit (raw.val.testBit 2)), by
    have bound : ∀ a b c : Bool, bit a + 2 * (bit b + bit c) < 6 := by decide
    exact bound _ _ _⟩

def chainEastRepresentative (counts : Fin 6) : Fin 8 :=
  (#[0,1,2,3,6,7] : Array (Fin 8))[counts.val]!

theorem chainEastCounts_representative (counts : Fin 6) : chainEastCounts (chainEastRepresentative counts) = counts :=
  (by decide +kernel : ∀ value : Fin 6, chainEastCounts (chainEastRepresentative value) = value) counts

private theorem east_counts_sufficient (point : Point) (owned : point ∈ fourSlotBoard.cells) (raw : Fin 8) :
    maskedNeighborCount rowIsEast (decodeSites chainEastSites (chainEastRepresentative (chainEastCounts raw))) point =
      maskedNeighborCount rowIsEast (decodeSites chainEastSites raw) point := by
  have checked : fourSlotBoard.cells.all (fun p => decide (∀ raw : Fin 8,
      maskedNeighborCount rowIsEast (decodeSites chainEastSites (chainEastRepresentative (chainEastCounts raw))) p =
        maskedNeighborCount rowIsEast (decodeSites chainEastSites raw) p)) = true := by decide +kernel
  exact (of_decide_eq_true (List.all_eq_true.mp checked point owned)) raw

/-- A tile can update from the six-class count message on its eastern side. -/
def chainAdvance (rule : Rule) (driver : Fin 2) (fromWest : Fin 4) (fromEast : Fin 6) (state : Fin 512) : Fin 512 :=
  chainRawAdvance rule driver fromWest (chainEastRepresentative fromEast) state

theorem chainAdvance_eq_raw (rule : Rule) (driver : Fin 2) (west : Fin 4) (raw : Fin 8) (state : Fin 512) :
    chainAdvance rule driver west (chainEastCounts raw) state = chainRawAdvance rule driver west raw state := by
  unfold chainAdvance chainRawAdvance
  apply encodeSites_congr
  intro p owned
  have notEast : rowIsEast p = false := decide_eq_false (by have := fourSlot_owned_x p owned; omega)
  rw [step, step, chainInputConfig, chainInputConfig, neighborCount_select, neighborCount_select, east_counts_sufficient p owned]
  simp [selectSites, notEast]

structure ChainInput where
  driver : Fin 2
  fromWest : Fin 4
  fromEast : Fin 6

structure ChainOutput where
  visible : Fin 128
  toEast : Fin 4
  toWest : Fin 6

def chainTile (rule : Rule) : BoundaryMachine (Fin 512) ChainInput ChainOutput where
  emit state := ⟨(fourSlotSource rule).emit state, chainToEast state, chainEastCounts (chainRawToWest state)⟩
  advance input state := chainAdvance rule input.driver input.fromWest input.fromEast state

def chainWire {copies : Nat} (commands : Fin copies → Fin 2) (outputs : Fin copies → ChainOutput)
    (i : Fin copies) : ChainInput :=
  ⟨commands i, chainPrevious 0 (ChainOutput.toEast ∘ outputs) i, chainNext 0 (ChainOutput.toWest ∘ outputs) i⟩

def chainVisible {copies : Nat} (outputs : Fin copies → ChainOutput) (i : Fin copies) : Fin 128 :=
  (outputs i).visible

def fourSlotChain (copies : Nat) (rule : Rule) :=
  feedbackMachine (fun _ : Fin copies => chainTile rule) (chainWire (copies := copies))

theorem fourSlotChain_physical (copies : Nat) (rule : Rule) :
    placedFourSlotMachine copies 3 rule = (fourSlotChain copies rule).mapOutput chainVisible := by
  apply (BoundaryMachine.mk.injEq ..).mpr
  constructor
  · funext commands states i
    have merge : chainNext 0 (fun j => chainEastCounts (chainRawToWest (states j))) i =
        chainEastCounts (chainNext 0 (chainRawToWest ∘ states) i) := by
      unfold chainNext
      split <;> rfl
    change (placedFourSlotMachine copies 3 rule).advance commands states i =
      chainAdvance rule (commands i) (chainPrevious 0 (chainToEast ∘ states) i)
        (chainNext 0 (fun j => chainEastCounts (chainRawToWest (states j))) i) (states i)
    rw [merge, chainAdvance_eq_raw]
    exact placedFourSlot_raw_advance rule states commands i
  · funext states i
    exact placedFourSlot_chain_emit rule states i

private theorem mapOutput_history {State Input Output Visible : Type} (machine : BoundaryMachine State Input Output)
    (read : Output → Visible) (start : State) (commands : List Input) :
    (machine.mapOutput read).outputHistory start commands = (machine.outputHistory start commands).map read := by
  induction commands generalizing start with
  | nil => rfl
  | cons command rest ih => exact congrArg (read (machine.emit start) :: ·) (ih (machine.advance command start))

/-- Gluing the typed messages is sufficient and necessary, for every finite command and observed history. -/
theorem fourSlotChain_history {copies : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    (commands : List (Fin copies → Fin 2)) (word : List (Fin copies → Fin 128)) :
    (placedFourSlotMachine copies 3 rule).HasHistory (fun states => ∀ i, starts i (states i)) commands word ↔
      ∃ transcript : List (Fin copies → ChainOutput), transcript.map chainVisible = word ∧
        transcript.length = commands.length + 1 ∧ ∀ i,
          (chainTile rule).HasHistory (starts i) (suppliedInputs chainWire commands transcript i) (transcript.map (· i)) := by
  rw [fourSlotChain_physical]
  simp only [HasHistory, mapOutput_history]
  exact feedback_projected_history_iff (fun _ => chainTile rule) chainWire chainVisible starts commands word

private theorem distinct_east_responses (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ a b : Fin 6, (chainAdvance rule 0 0 a 384, chainAdvance rule 0 0 a 264) =
      (chainAdvance rule 0 0 b 384, chainAdvance rule 0 0 b 264) → a = b := by
  rcases supported with rfl | rfl <;> decide +kernel

theorem chain_east_response_iff (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Fin 8) :
    (∀ driver west state, chainRawAdvance rule driver west a state = chainRawAdvance rule driver west b state) ↔
      chainEastCounts a = chainEastCounts b := by
  constructor
  · intro responds
    apply distinct_east_responses rule supported
    simp only [chainAdvance_eq_raw]
    exact Prod.ext (responds 0 0 384) (responds 0 0 264)
  · intro equal driver west state
    rw [← chainAdvance_eq_raw, ← chainAdvance_eq_raw, equal]

private theorem distinct_west_responses (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ∀ a b : Fin 4, chainAdvance rule 0 a 0 3 = chainAdvance rule 0 b 0 3 → a = b := by
  rcases supported with rfl | rfl <;> decide +kernel

theorem chain_west_response_iff (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b : Fin 4) :
    (∀ driver east state, chainAdvance rule driver a east state = chainAdvance rule driver b east state) ↔ a = b := by
  constructor
  · intro responds
    exact distinct_west_responses rule supported a b (responds 0 0 3)
  · rintro rfl
    intros
    rfl

end CVLab

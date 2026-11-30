import CVLab.AdjacentPastRank

namespace CVLab

open BoundaryMachine

private def pairConfig (state : AdjacentTileState) (command : Fin 4) : Config :=
  placedFourSlotConfig 3 (fourSlotPairValues state.1 state.2)
    (fourSlotPairValues (adjacentLeftDrive command) (adjacentRightDrive command))

private def pairOffset {copies : Nat} (i : Fin copies) : Point := (7 * (i.val : Int),0)

private def parallelAdjacentConfig {copies : Nat} (states : Fin copies → AdjacentTileState)
    (commands : Fin copies → Fin 4) : Config :=
  fun p => (List.finRange copies).any fun i => shift (pairOffset i) (pairConfig (states i) (commands i)) p

private theorem parallel_near {copies : Nat} (states : Fin copies → AdjacentTileState)
    (commands : Fin copies → Fin 4) (i : Fin copies) (p : Point) (inside : 0 ≤ p.1 ∧ p.1 < 6) :
    agreeWithin 1 (add p (pairOffset i)) (parallelAdjacentConfig states commands)
      (shift (pairOffset i) (pairConfig (states i) (commands i))) := by
  intro q near
  apply Bool.eq_iff_iff.mpr
  unfold parallelAdjacentConfig
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, _, live⟩
    by_cases same : j = i
    · exact same ▸ live
    · have different : (j.val : Int) ≠ (i.val : Int) :=
        fun equal => same (Fin.ext (Int.ofNat_inj.mp equal))
      have outside : (sub q (pairOffset j)).1 < 0 ∨ 6 ≤ (sub q (pairOffset j)).1 := by
        simp only [within, sub, add, pairOffset] at near ⊢
        omega
      have dead := placedFourSlot_outside_chain
        (fourSlotPairValues (states j).1 (states j).2)
        (fourSlotPairValues (adjacentLeftDrive (commands j)) (adjacentRightDrive (commands j)))
        (sub q (pairOffset j)) outside
      change pairConfig (states j) (commands j) (sub q (pairOffset j)) = true at live
      exact False.elim ((by decide : false ≠ true) (dead.symm.trans live))
  · intro live
    exact ⟨i, mem_finRange i, live⟩

private def pairCell {copies : Nat} (i : Fin copies) (tile : Fin 2) (p : Point) : Point :=
  add (add p (tileOffset 3 tile)) (pairOffset i)

private theorem inPair (tile : Fin 2) (p : Point) (inside : 0 ≤ p.1 ∧ p.1 ≤ 2) :
    0 ≤ (add p (tileOffset 3 tile)).1 ∧ (add p (tileOffset 3 tile)).1 < 6 := by
  have bound : (tile.val : Int) < 2 := by have := tile.isLt; omega
  simp only [add, tileOffset]
  omega

/-- Evaluate all pairs in a single planar update. Successive pair origins are seven cells apart. -/
def parallelAdjacentPlanar (copies : Nat) (rule : Rule) :
    BoundaryMachine (Fin copies → AdjacentTileState) (Fin copies → Fin 4) (Fin copies → AdjacentTileSnapshot) where
  emit states i :=
    let read := fun tile => encodeSites fourSlotBoard.outlet
      (fun p => parallelAdjacentConfig states (fun _ => 0) (pairCell i tile p))
    (read 0, read 1)
  advance commands states i :=
    let update := fun tile => encodeSites fourSlotBoard.cells
      (fun p => step rule (parallelAdjacentConfig states commands) (pairCell i tile p))
    (update 0, update 1)

/-- A one-cell clamped gap suffices for independent updates of the coupled pairs. -/
theorem parallelAdjacentPlanar_independent (copies : Nat) (rule : Rule) :
    parallelAdjacentPlanar copies rule = independentMachine (fun _ : Fin copies => twoAdjacentTiles rule) := by
  simp only [twoAdjacentTiles_planar]
  apply (BoundaryMachine.mk.injEq ..).mpr
  constructor
  · funext commands states i
    have localProof (tile : Fin 2) :
        encodeSites fourSlotBoard.cells (fun p => step rule (parallelAdjacentConfig states commands) (pairCell i tile p)) =
          (placedFourSlotMachine 2 3 rule).advance
            (fourSlotPairValues (adjacentLeftDrive (commands i)) (adjacentRightDrive (commands i)))
            (fourSlotPairValues (states i).1 (states i).2) tile := by
      change _ = encodeSites fourSlotBoard.cells (fun p =>
        step rule (pairConfig (states i) (commands i)) (add p (tileOffset 3 tile)))
      apply encodeSites_congr
      intro p owned
      have after := step_local rule (parallel_near states commands i
        (add p (tileOffset 3 tile)) (inPair tile p (fourSlot_owned_x p owned)))
      rw [step_shift, shift, sub_add_offset] at after
      exact after
    exact Prod.ext (localProof 0) (localProof 1)
  · funext states i
    have localRead (tile : Fin 2) :
        encodeSites fourSlotBoard.outlet (fun p => parallelAdjacentConfig states (fun _ => 0) (pairCell i tile p)) =
          (placedFourSlotMachine 2 3 rule).emit (fourSlotPairValues (states i).1 (states i).2) tile := by
      change _ = encodeSites fourSlotBoard.outlet (fun p =>
        placedFourSlotConfig 3 (fourSlotPairValues (states i).1 (states i).2) (fun _ => 0) (add p (tileOffset 3 tile)))
      apply encodeSites_congr
      intro p outlet
      have near := parallel_near states (fun _ => 0) i (add p (tileOffset 3 tile))
        (inPair tile p (fourSlot_outlet_x p outlet)) (pairCell i tile p) (by
          dsimp only [within, pairCell]
          omega)
      rw [pairCell, shift, sub_add_offset] at near
      change _ = placedFourSlotConfig 3 (fourSlotPairValues (states i).1 (states i).2)
        (fourSlotPairValues (adjacentLeftDrive 0) (adjacentRightDrive 0)) _ at near
      have zeroCmd : fourSlotPairValues (adjacentLeftDrive 0) (adjacentRightDrive 0) = (fun _ => 0) := by
        funext tile
        exact (by decide +kernel : ∀ t : Fin 2, fourSlotPairValues (adjacentLeftDrive 0) (adjacentRightDrive 0) t = 0) tile
      rwa [zeroCmd] at near
    exact Prod.ext (localRead 0) (localRead 1)

def parallelAdjacentSeamReport {copies : Nat} (states : Fin copies → AdjacentTileState)
    (i : Fin copies) : AdjacentSeamLetter := adjacentSeamReport (states i)

def parallelAdjacentPastPossible (rule : Rule) (copies : Nat) (past : List (Fin copies → AdjacentSeamLetter))
    (state : Fin copies → AdjacentTileState) : Prop :=
  ∃ seeds : Fin copies → AdjacentTileState, (∀ i, seeds i ∈ adjacentTileSeeds) ∧ ∃ commands,
    (parallelAdjacentPlanar copies rule).pastReports parallelAdjacentSeamReport seeds commands = past ∧
      (parallelAdjacentPlanar copies rule).run seeds commands = state

private theorem parallelReportedEdge (rule : Rule) (copies : Nat) (letter : Fin copies → AdjacentSeamLetter)
    (a b : Fin copies → AdjacentTileState) :
    (parallelAdjacentPlanar copies rule).reportedEdge parallelAdjacentSeamReport letter a b ↔
      ∀ i, (twoAdjacentTiles rule).reportedEdge adjacentSeamReport (letter i) (a i) (b i) := by
  rw [parallelAdjacentPlanar_independent]
  constructor
  · rintro ⟨rfl, commands, rfl⟩ i
    exact ⟨rfl, commands i, rfl⟩
  · intro each
    refine ⟨funext (fun i => (each i).1), fun i => Classical.choose (each i).2, ?_⟩
    funext i
    exact Classical.choose_spec (each i).2

theorem parallelAdjacentPastPossible_iff (rule : Rule) (copies : Nat) (past : List (Fin copies → AdjacentSeamLetter))
    (state : Fin copies → AdjacentTileState) :
    parallelAdjacentPastPossible rule copies past state ↔
      ∀ i, adjacentPastPossible rule (past.map (· i)) (state i) := by
  unfold parallelAdjacentPastPossible
  rw [← (parallelAdjacentPlanar copies rule).pastEndpoints_iff_runs parallelAdjacentSeamReport
    (fun seeds => ∀ i, seeds i ∈ adjacentTileSeeds) past state,
    pastEndpoints_congr (parallelReportedEdge rule copies)]
  refine (pastEndpoints_product (fun i letter => (twoAdjacentTiles rule).reportedEdge adjacentSeamReport (letter i))
    (fun _ => (· ∈ adjacentTileSeeds)) past state).trans ?_
  constructor
  · intro each i
    unfold adjacentPastPossible
    rw [← (twoAdjacentTiles rule).pastEndpoints_iff_runs adjacentSeamReport, pastEndpoints_map]
    exact each i
  · intro each i
    have localProof := each i
    unfold adjacentPastPossible at localProof
    rw [← (twoAdjacentTiles rule).pastEndpoints_iff_runs adjacentSeamReport, pastEndpoints_map] at localProof
    exact localProof

def parallelLeftCoordinates : (copies : Nat) → Fin (512 ^ copies) → Fin copies → Fin 512
  | 0, _, i => Fin.elim0 i
  | copies + 1, state, i =>
    if first : i.val = 0 then tensorRight (n := 512 ^ copies) (m := 512) state
    else parallelLeftCoordinates copies (tensorLeft (n := 512 ^ copies) (m := 512) state) ⟨i.val - 1, by omega⟩

private theorem parallelZeroSeamEndpoint_each (rule : Rule) (logs : List (List AdjacentSeamLetter))
    (state : Fin (512 ^ logs.length)) :
    parallelZeroSeamEndpoint rule logs state ↔
      ∀ i : Fin logs.length, adjacentZeroSeamEndpoint rule logs[i.val] (parallelLeftCoordinates logs.length state i) := by
  induction logs with
  | nil => exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | cons past rest ih =>
    change (parallelZeroSeamEndpoint rule rest (tensorLeft (m := 512) state) ∧
      adjacentZeroSeamEndpoint rule past (tensorRight (n := 512 ^ rest.length) state)) ↔ _
    rw [ih]
    constructor
    · rintro ⟨tail, head⟩ i
      cases i using Fin.cases with
      | zero => exact head
      | succ previous =>
        simpa only [List.getElem_cons_succ, parallelLeftCoordinates, Fin.val_succ, Nat.succ_ne_zero, dif_neg,
          Nat.succ_sub_one] using tail previous
    · intro each
      refine ⟨fun i => ?_, each (⟨0, Nat.succ_pos _⟩ : Fin (past :: rest).length)⟩
      simpa only [List.getElem_cons_succ, parallelLeftCoordinates, Fin.val_succ, Nat.succ_ne_zero, dif_neg,
        Nat.succ_sub_one] using each i.succ

/-- One 512-bit row per pair suffices when the joint readout can take a conjunction. -/
def parallelZeroSeamCode (rule : Rule) (logs : List (List AdjacentSeamLetter)) :
    Fin logs.length → Fin (2 ^ 512) :=
  fun i => ⟨adjacentZeroSeamRow rule logs[i.val], adjacentZeroSeamRow_bound rule logs[i.val]⟩

def parallelZeroSeamDecode (copies : Nat) (code : Fin copies → Fin (2 ^ 512)) (state : Fin (512 ^ copies)) : Bool :=
  (List.finRange copies).all fun i => (code i).val.testBit (parallelLeftCoordinates copies state i).val

theorem parallelZeroSeamDecode_exact (rule : Rule) (logs : List (List AdjacentSeamLetter))
    (state : Fin (512 ^ logs.length)) :
    parallelZeroSeamDecode logs.length (parallelZeroSeamCode rule logs) state = true ↔
      parallelZeroSeamEndpoint rule logs state := by
  rw [parallelZeroSeamEndpoint_each, parallelZeroSeamDecode, List.all_eq_true]
  simp only [mem_finRange, true_implies, parallelZeroSeamCode]
  exact forall_congr' (fun i => adjacentZeroSeamRow_exact rule logs[i.val] (parallelLeftCoordinates logs.length state i))

def assembleAdjacentSeamLogs (logs : List (List AdjacentSeamLetter)) (duration : Nat)
    (sameLength : ∀ i : Fin logs.length, logs[i.val].length = duration) : List (Fin logs.length → AdjacentSeamLetter) :=
  List.ofFn fun t : Fin duration => fun i => logs[i.val][t.val]'(by rw [sameLength i]; exact t.isLt)

private theorem assembleAdjacentSeamLogs_column (logs : List (List AdjacentSeamLetter)) (duration : Nat)
    (sameLength : ∀ i : Fin logs.length, logs[i.val].length = duration) (i : Fin logs.length) :
    (assembleAdjacentSeamLogs logs duration sameLength).map (· i) = logs[i.val] := by
  apply List.ext_getElem
  · simp [assembleAdjacentSeamLogs, sameLength i]
  · intro j _ _
    simp [assembleAdjacentSeamLogs]

/-- The product query used in the GF(2) bound is exactly one synchronous planar run
with the prescribed common duration, an empty right tile in each pair, and zero current seam reports. -/
theorem parallelZeroSeamEndpoint_planar (rule : Rule) (logs : List (List AdjacentSeamLetter)) (duration : Nat)
    (sameLength : ∀ i : Fin logs.length, logs[i.val].length = duration) (state : Fin (512 ^ logs.length)) :
    let endpoint := fun i => (parallelLeftCoordinates logs.length state i, (0 : Fin 512))
    parallelZeroSeamEndpoint rule logs state ↔
      parallelAdjacentPastPossible rule logs.length (assembleAdjacentSeamLogs logs duration sameLength) endpoint ∧
        ∀ i, adjacentSeamReport (endpoint i) = (0,0) := by
  dsimp only
  rw [parallelZeroSeamEndpoint_each, parallelAdjacentPastPossible_iff]
  simp only [assembleAdjacentSeamLogs_column, adjacentZeroSeamEndpoint]
  constructor
  · intro each
    exact ⟨fun i => (each i).1, fun i => (each i).2⟩
  · rintro ⟨possible, reports⟩ i
    exact ⟨possible i, reports i⟩

end CVLab

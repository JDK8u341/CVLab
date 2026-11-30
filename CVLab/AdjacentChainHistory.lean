import CVLab.AdjacentChainInformation
import CVLab.HistoryTimeline

namespace CVLab

open BoundaryMachine

def decodeChainTile (visible : Fin 128) (hidden : Fin 4) : Fin 512 :=
  ⟨4 * visible.val + hidden.val, by have := visible.isLt; have := hidden.isLt; omega⟩

private def chainHidden (state : Fin 512) : Fin 4 := ⟨state.val % 4, Nat.mod_lt _ (by decide)⟩

private theorem tile_visible_value (rule : Rule) (state : Fin 512) :
    ((fourSlotSource rule).emit state).val = state.val / 4 :=
  (by decide +kernel : ∀ s : Fin 512, ((fourSlotSource life).emit s).val = s.val / 4) state

theorem decodeChainTile_visible (rule : Rule) (visible : Fin 128) (hidden : Fin 4) :
    (fourSlotSource rule).emit (decodeChainTile visible hidden) = visible := by
  apply Fin.ext
  rw [tile_visible_value]
  change (4 * visible.val + hidden.val) / 4 = visible.val
  have := hidden.isLt
  omega

private theorem decodeChainTile_roundtrip (rule : Rule) (state : Fin 512) :
    decodeChainTile ((fourSlotSource rule).emit state) (chainHidden state) = state := by
  apply Fin.ext
  change 4 * ((fourSlotSource rule).emit state).val + state.val % 4 = state.val
  rw [tile_visible_value]
  omega

abbrev ChainColumn (steps : Nat) := Fin (steps + 1) → Fin 4

def chainColumnStep {copies steps : Nat} (rule : Rule) (visible : Fin (steps + 1) → Fin copies → Fin 128)
    (i : Fin copies) (column nextColumn : ChainColumn steps) (s : Fin steps) (drive : Fin 2) : Prop :=
  chainRawAdvance rule drive (chainPrevious 0 (eastFromVisible ∘ visible s.castSucc) i)
    (chainNext 0 (fun j => chainRawToWest (decodeChainTile (visible s.castSucc j) (nextColumn s.castSucc))) i)
    (decodeChainTile (visible s.castSucc i) (column s.castSucc)) =
  decodeChainTile (visible s.succ i) (column s.succ)

def chainColumnFits {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    (commands : Fin steps → Fin copies → Fin 2) (visible : Fin (steps + 1) → Fin copies → Fin 128)
    (i : Fin copies) (column nextColumn : ChainColumn steps) : Prop :=
  starts i (decodeChainTile (visible 0 i) (column 0)) ∧
  ∀ s, chainColumnStep rule visible i column nextColumn s (commands s i)

private theorem adjacent_east_column {copies : Nat} (visible : Fin copies → Fin 128)
    (columns : Fin (copies + 1) → Fin 4) (i : Fin copies) :
    chainNext 0 (fun j => chainRawToWest (decodeChainTile (visible j) (columns j.castSucc))) i =
      chainNext 0 (fun j => chainRawToWest (decodeChainTile (visible j) (columns i.succ))) i := by
  unfold chainNext
  split <;> rfl

private theorem adjacent_west_column {copies : Nat} (rule : Rule) (states : Fin copies → Fin 512)
    (visible : Fin copies → Fin 128) (agrees : ∀ i, (fourSlotSource rule).emit (states i) = visible i) (i : Fin copies) :
    chainPrevious 0 (chainToEast ∘ states) i = chainPrevious 0 (eastFromVisible ∘ visible) i := by
  unfold chainPrevious
  split
  · simp only [Function.comp_apply, chainToEast_visible rule, agrees]
  · rfl

/-- For given commands and public snapshots the hidden history is an adjacent-column path. -/
theorem fourSlotChain_column_history {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    (commands : Fin steps → Fin copies → Fin 2) (visible : Fin (steps + 1) → Fin copies → Fin 128) :
    (placedFourSlotMachine copies 3 rule).HasHistory (fun states => ∀ i, starts i (states i))
        (List.ofFn commands) (List.ofFn visible) ↔
      ∃ columns : Fin (copies + 1) → ChainColumn steps,
        ∀ i : Fin copies, chainColumnFits rule starts commands visible i (columns i.castSucc) (columns i.succ) := by
  rw [hasHistory_iff_timeline]
  constructor
  · rintro ⟨states, initial, advances, reports⟩
    let columns : Fin (copies + 1) → ChainColumn steps := fun j t =>
      if inside : j.val < copies then chainHidden (states t ⟨j.val, inside⟩) else 0
    have report (t : Fin (steps + 1)) (i : Fin copies) :
        (fourSlotSource rule).emit (states t i) = visible t i := by
      simpa only [placedFourSlot_chain_emit] using congrFun (reports t) i
    have reconstruct (t : Fin (steps + 1)) (i : Fin copies) :
        decodeChainTile (visible t i) (columns i.castSucc t) = states t i := by
      have inside : i.castSucc.val < copies := i.isLt
      unfold columns
      rw [dif_pos inside, ← report]
      exact decodeChainTile_roundtrip rule _
    refine ⟨columns, fun i => ⟨by rw [reconstruct]; exact initial i, fun t => ?_⟩⟩
    have actual := congrFun (advances t) i
    rw [placedFourSlot_raw_advance, adjacent_west_column rule _ _ (report t.castSucc)] at actual
    have east : chainNext 0 (chainRawToWest ∘ states t.castSucc) i =
        chainNext 0 (fun j => chainRawToWest (decodeChainTile (visible t.castSucc j) (columns i.succ t.castSucc))) i := by
      rw [← adjacent_east_column _ (fun j => columns j t.castSucc)]
      simp only [reconstruct, Function.comp_def]
    rw [east] at actual
    simpa only [chainColumnStep, reconstruct] using actual
  · rintro ⟨columns, fits⟩
    let states (t : Fin (steps + 1)) (i : Fin copies) := decodeChainTile (visible t i) (columns i.castSucc t)
    refine ⟨states, fun i => (fits i).1, fun t => ?_, fun t => ?_⟩
    · funext i
      rw [placedFourSlot_raw_advance, adjacent_west_column rule _ _ (fun j => decodeChainTile_visible rule _ _)]
      have east : chainNext 0 (chainRawToWest ∘ states t.castSucc) i =
          chainNext 0 (fun j => chainRawToWest (decodeChainTile (visible t.castSucc j) (columns i.succ t.castSucc))) i :=
        adjacent_east_column _ (fun j => columns j t.castSucc) i
      rw [east]
      exact (fits i).2 t
    · funext i
      rw [placedFourSlot_chain_emit]
      exact decodeChainTile_visible rule _ _

private def hiddenTimelines : (snapshots : Nat) → List (Fin snapshots → Fin 4)
  | 0 => [fun i => Fin.elim0 i]
  | snapshots + 1 => (List.finRange 4).flatMap fun value =>
      (hiddenTimelines snapshots).map (Fin.cases value)

private theorem hiddenTimelines_complete (snapshots : Nat) (timeline : Fin snapshots → Fin 4) :
    timeline ∈ hiddenTimelines snapshots := by
  induction snapshots with
  | zero =>
    have equal : timeline = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    simp [hiddenTimelines, equal]
  | succ n ih =>
    apply List.mem_flatMap.mpr
    refine ⟨timeline 0, mem_finRange _, List.mem_map.mpr ⟨fun i => timeline i.succ, ih _, ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun j => rfl) i

private theorem hiddenTimelines_length (snapshots : Nat) : (hiddenTimelines snapshots).length = 4 ^ snapshots := by
  induction snapshots with
  | zero => rfl
  | succ n ih =>
    simp [hiddenTimelines, List.length_flatMap, List.map_const', ih, Nat.pow_succ, Nat.mul_comm]
    omega

@[nospecialize] private def feasibleColumns {Column : Type} (pool : List Column) (layers : List (Column → Column → Bool)) : List Column :=
  layers.foldr (fun fits suffixes => pool.filter (fun a => suffixes.any (fits a))) pool

private theorem feasibleColumns_correct {Column : Type} (pool : List Column) (covers : ∀ c, c ∈ pool)
    {copies : Nat} (layers : Fin copies → Column → Column → Bool) (start : Column) :
    start ∈ feasibleColumns pool (List.ofFn layers) ↔
      ∃ columns : Fin (copies + 1) → Column, columns 0 = start ∧
        ∀ i, layers i (columns i.castSucc) (columns i.succ) = true := by
  induction copies generalizing start with
  | zero =>
    constructor
    · intro _
      exact ⟨fun _ => start, rfl, fun i => Fin.elim0 i⟩
    · intro _
      exact covers start
  | succ n ih =>
    unfold feasibleColumns
    rw [List.ofFn_succ, List.foldr_cons, List.mem_filter, List.any_eq_true]
    change start ∈ pool ∧ (∃ next ∈ feasibleColumns pool (List.ofFn (fun i => layers i.succ)), layers 0 start next = true) ↔ _
    constructor
    · rintro ⟨_, next, feasible, fits⟩
      obtain ⟨tail, initial, links⟩ := (ih _ next).mp feasible
      let columns : Fin (n + 2) → Column := Fin.cases start tail
      refine ⟨columns, rfl, fun i => Fin.cases ?_ (fun j => ?_) i⟩
      · change layers 0 start (tail 0) = true
        rw [initial]
        exact fits
      · exact links j
    · rintro ⟨cols, initial, links⟩
      refine ⟨covers start, cols ((0 : Fin (n + 1)).succ), (ih _ _).mpr ⟨fun i => cols i.succ, rfl, fun i => links i.succ⟩, ?_⟩
      have first := links 0
      change layers 0 (cols 0) (cols ((0 : Fin (n + 1)).succ)) = true at first
      rwa [initial] at first

private instance fits_decidable {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [readStart : ∀ i, DecidablePred (starts i)]
    (commands : Fin steps → Fin copies → Fin 2) (visible : Fin (steps + 1) → Fin copies → Fin 128)
    (i : Fin copies) (a b : ChainColumn steps) : Decidable (chainColumnFits rule starts commands visible i a b) := by
  unfold chainColumnFits chainColumnStep
  infer_instance

@[nospecialize] private def chainLayers {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (commands : Fin steps → Fin copies → Fin 2) (visible : Fin (steps + 1) → Fin copies → Fin 128)
    (i : Fin copies) (a b : ChainColumn steps) : Bool :=
  decide (chainColumnFits rule starts commands visible i a b)

@[nospecialize] private def chainColumnsCheck {copies steps : Nat} (layers : Fin copies → ChainColumn steps → ChainColumn steps → Bool) : Bool :=
  !(feasibleColumns (hiddenTimelines (steps + 1)) (List.ofFn layers)).isEmpty

private theorem chainColumnsCheck_correct {copies steps : Nat}
    (layers : Fin copies → ChainColumn steps → ChainColumn steps → Bool) :
    chainColumnsCheck layers = true ↔ ∃ columns : Fin (copies + 1) → ChainColumn steps,
      ∀ i, layers i (columns i.castSucc) (columns i.succ) = true := by
  simp only [chainColumnsCheck, Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · intro nonempty
    obtain ⟨start, found⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨columns, _, links⟩ := (feasibleColumns_correct _ (hiddenTimelines_complete _) layers start).mp found
    exact ⟨columns, links⟩
  · rintro ⟨columns, fits⟩
    have member := (feasibleColumns_correct _ (hiddenTimelines_complete _) layers (columns 0)).mpr ⟨columns, rfl, fits⟩
    exact List.ne_nil_of_mem member

/-- Enumerate time columns and propagate feasible suffixes through the chain. -/
@[nospecialize] def chainHistoryCheck {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (commands : Fin steps → Fin copies → Fin 2) (visible : Fin (steps + 1) → Fin copies → Fin 128) : Bool :=
  chainColumnsCheck (chainLayers rule starts commands visible)

theorem chainHistoryCheck_correct {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (commands : Fin steps → Fin copies → Fin 2) (visible : Fin (steps + 1) → Fin copies → Fin 128) :
    chainHistoryCheck rule starts commands visible = true ↔
      (placedFourSlotMachine copies 3 rule).HasHistory (fun states => ∀ i, starts i (states i))
        (List.ofFn commands) (List.ofFn visible) := by
  simp only [chainHistoryCheck, chainColumnsCheck_correct, fourSlotChain_column_history, chainLayers, decide_eq_true_eq]

private def chainColumnFitsAllowed {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) (visible : Fin (steps + 1) → Fin copies → Fin 128)
    (i : Fin copies) (column nextColumn : ChainColumn steps) : Prop :=
  starts i (decodeChainTile (visible 0 i) (column 0)) ∧
  ∀ s, ∃ drive : Fin 2, allowed s i drive ∧ chainColumnStep rule visible i column nextColumn s drive

private instance {copies steps : Nat} (rule : Rule) (visible : Fin (steps + 1) → Fin copies → Fin 128)
    (i : Fin copies) (a b : ChainColumn steps) (s : Fin steps) (drive : Fin 2) :
    Decidable (chainColumnStep rule visible i a b s drive) := by
  unfold chainColumnStep
  infer_instance

@[nospecialize] private def chainAllowedLayer {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) [∀ s i, DecidablePred (allowed s i)]
    (visible : Fin (steps + 1) → Fin copies → Fin 128) (i : Fin copies) (a b : ChainColumn steps) : Bool :=
  decide (starts i (decodeChainTile (visible 0 i) (a 0))) &&
    (List.finRange steps).all fun s => (List.finRange 2).any fun drive =>
      decide (allowed s i drive ∧ chainColumnStep rule visible i a b s drive)

private theorem chainAllowedLayer_correct {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) [∀ s i, DecidablePred (allowed s i)]
    (visible : Fin (steps + 1) → Fin copies → Fin 128) (i : Fin copies) (a b : ChainColumn steps) :
    chainAllowedLayer rule starts allowed visible i a b = true ↔ chainColumnFitsAllowed rule starts allowed visible i a b := by
  simp only [chainAllowedLayer, chainColumnFitsAllowed, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, mem_finRange, true_and, true_implies]

/-- The drive at each tile and time may be fixed, hidden, or restricted by its own predicate. -/
@[nospecialize] def chainHistoryAllowedCheck {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) [∀ s i, DecidablePred (allowed s i)]
    (visible : Fin (steps + 1) → Fin copies → Fin 128) : Bool :=
  chainColumnsCheck (chainAllowedLayer rule starts allowed visible)

theorem chainHistoryAllowedCheck_correct {copies steps : Nat} (rule : Rule) (starts : Fin copies → Fin 512 → Prop)
    [∀ i, DecidablePred (starts i)]
    (allowed : Fin steps → Fin copies → Fin 2 → Prop) [∀ s i, DecidablePred (allowed s i)]
    (visible : Fin (steps + 1) → Fin copies → Fin 128) :
    chainHistoryAllowedCheck rule starts allowed visible = true ↔
      ∃ commands : Fin steps → Fin copies → Fin 2, (∀ s i, allowed s i (commands s i)) ∧
        (placedFourSlotMachine copies 3 rule).HasHistory (fun states => ∀ i, starts i (states i))
          (List.ofFn commands) (List.ofFn visible) := by
  simp only [chainHistoryAllowedCheck, chainColumnsCheck_correct, chainAllowedLayer_correct, fourSlotChain_column_history]
  constructor
  · rintro ⟨columns, fits⟩
    let commands s i := Classical.choose ((fits i).2 s)
    exact ⟨commands, fun s i => (Classical.choose_spec ((fits i).2 s)).1, columns,
      fun i => ⟨(fits i).1, fun s => (Classical.choose_spec ((fits i).2 s)).2⟩⟩
  · rintro ⟨commands, legal, columns, fits⟩
    exact ⟨columns, fun i => ⟨(fits i).1, fun s => ⟨commands s i, legal s i, (fits i).2 s⟩⟩⟩

private theorem feasibleColumns_size {Column : Type} (pool : List Column) (layers : List (Column → Column → Bool)) :
    (feasibleColumns pool layers).length ≤ pool.length := by
  cases layers with
  | nil => exact Nat.le_refl _
  | cons fits rest => exact List.length_filter_le _ _

/-- Every active suffix list in the search has at most one full pool of time columns. -/
theorem chainHistory_layer_width (steps : Nat) (layers : List (ChainColumn steps → ChainColumn steps → Bool)) :
    (feasibleColumns (hiddenTimelines (steps + 1)) layers).length ≤ 4 ^ (steps + 1) := by
  rw [← hiddenTimelines_length (steps + 1)]
  exact feasibleColumns_size _ _

private def adjacentExample (rule : Rule) (leftFinal : Fin 128) : Bool :=
  chainHistoryCheck rule (fun i s => s = fourSlotPairValues 0 7 i) (fun _ : Fin 1 => fun _ => 0)
    (fun t => if t = 0 then fourSlotPairValues 0 1 else fourSlotPairValues leftFinal 4)

theorem adjacentChainHistory_example (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    adjacentExample rule 64 = true ∧ adjacentExample rule 0 = false := by
  rcases supported with rfl | rfl <;> decide +kernel

private def driveExample (rule : Rule) (unrecorded : Bool) : Bool :=
  chainHistoryAllowedCheck rule (fun i s => s = fourSlotPairValues 36 0 i)
    (fun (_ : Fin 1) i u => (unrecorded = true ∧ i = 0) ∨ u = 0)
    (fun t => if t = 0 then fourSlotPairValues 9 0 else fourSlotPairValues 32 0)

theorem adjacentChain_driveExample (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    driveExample rule true = true ∧ driveExample rule false = false := by
  rcases supported with rfl | rfl <;> decide +kernel

end CVLab

import CVLab.QuietHistory
import CVLab.TileEndState
import CVLab.TwoStepSpatial
import CVLab.PackedEndpointBits

namespace CVLab

abbrev QuietSample (later : Nat) := Fin 512 × QuietPort later
abbrev TileAdvance := Fin 2 → Fin 4 → Fin 6 → Fin 512 → Fin 512

private def sampleEast (state : Fin 512) : Fin 4 :=
  ⟨bit (state.val.testBit 8) + 2 * bit (state.val.testBit 6),
    by
      have checked : ∀ a b : Bool, bit a + 2 * bit b < 4 := by decide
      exact checked _ _⟩

private def sampleWest (state : Fin 512) : Fin 6 :=
  chainEastCounts ⟨state.val % 8, Nat.mod_lt _ (by decide)⟩

private theorem sampleEast_exact (state : Fin 512) : sampleEast state = chainToEast state :=
  (by decide +kernel : ∀ s : Fin 512, sampleEast s = chainToEast s) state

private theorem sampleWest_exact (state : Fin 512) : sampleWest state = seedWestMessage state :=
  (by decide +kernel : ∀ s : Fin 512, sampleWest s = seedWestMessage s) state

/-- Extend cached hidden states by one step, appending the emitted pair to the west history. -/
@[nospecialize] def extendQuietSamples {later : Nat} (advance : TileAdvance) (pool : List (QuietSample later))
    (right : SeamLetter) : List (QuietSample (later + 1)) :=
  spatialDistinct (pool.flatMap fun (state,earlier) =>
    if sampleEast state = right.1 then
      (List.finRange 4).flatMap fun west => (List.finRange 2).map fun drive =>
        (advance drive west right.2 state, quietAppend earlier (west,sampleWest state))
    else [])

theorem extendQuietSamples_member {later : Nat} (advance : TileAdvance) (pool : List (QuietSample later))
    (right : SeamLetter) (sample : QuietSample (later + 1)) :
    sample ∈ extendQuietSamples advance pool right ↔
      ∃ row ∈ pool, chainToEast row.1 = right.1 ∧ ∃ west drive,
        sample = (advance drive west right.2 row.1, quietAppend row.2 (west,seedWestMessage row.1)) := by
  simp only [extendQuietSamples, mem_spatialDistinct, List.mem_flatMap]
  constructor
  · rintro ⟨⟨state,earlier⟩,present,produced⟩
    by_cases emits : chainToEast state = right.1
    · simp only [sampleEast_exact, sampleWest_exact, emits, if_true, List.mem_flatMap, List.mem_map,
        mem_finRange, true_and] at produced
      obtain ⟨west,drive,eq⟩ := produced
      exact ⟨(state,earlier),present,emits,west,drive,eq.symm⟩
    · simp [sampleEast_exact, emits] at produced
  · rintro ⟨⟨state,earlier⟩,present,emits,west,drive,rfl⟩
    refine ⟨(state,earlier),present,?_⟩
    simp only [sampleEast_exact, sampleWest_exact, emits, if_true, List.mem_flatMap, List.mem_map,
      mem_finRange, true_and]
    exact ⟨west,drive,rfl⟩

theorem extendQuietSamples_congr {later : Nat} (advance other : TileAdvance) (pool : List (QuietSample later))
    (right : SeamLetter) (checked : ∀ row ∈ pool, chainToEast row.1 = right.1 →
      ∀ d w, advance d w right.2 row.1 = other d w right.2 row.1) :
    extendQuietSamples advance pool right = extendQuietSamples other pool right := by
  unfold extendQuietSamples
  apply congrArg spatialDistinct
  simp only [List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  rintro ⟨state,earlier⟩ present
  by_cases sends : sampleEast state = right.1
  · simp only [if_pos sends]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro west _
    apply List.map_congr_left
    intro drive _
    rw [checked (state,earlier) present ((sampleEast_exact state).symm.trans sends)]
  · simp only [if_neg sends]

@[nospecialize] def checkQuietUses {later : Nat} (available : Fin 512 → Fin 6 → Bool)
    (pool : List (QuietSample later)) (right : SeamLetter) : Bool :=
  pool.all fun row => if sampleEast row.1 = right.1 then available row.1 right.2 else true

theorem checkQuietUses_available {later : Nat} (available : Fin 512 → Fin 6 → Bool)
    (pool : List (QuietSample later)) (right : SeamLetter) (checked : checkQuietUses available pool right = true)
    (row : QuietSample later) (present : row ∈ pool) (sends : chainToEast row.1 = right.1) :
    available row.1 right.2 = true := by
  have found := List.all_eq_true.mp checked row present
  simpa only [sampleEast_exact, if_pos sends] using found

@[nospecialize] def quietTileSamples (rule : Rule) : (later : Nat) → QuietPort later → List (QuietSample later)
  | 0, right => middleSamples rule right
  | n + 1, right => extendQuietSamples (fastChainAdvance rule) (quietTileSamples rule n (quietPrefix right)) (quietLast right)

set_option maxRecDepth 2500 in
theorem quietTileSamples_exact (rule : Rule) (later : Nat) (left right : QuietPort later) (state : Fin 512) :
    (state,left) ∈ quietTileSamples rule later right ↔
      TileEndState rule (· ∈ fourSlotSeeds) (quietHistory later left) (quietHistory later right) state := by
  induction later generalizing state with
  | zero =>
    change (state,left) ∈ middleSamples rule right ↔
      TileEndState rule (· ∈ fourSlotSeeds) (quietHistory 0 left) (quietHistory 0 right) state
    rw [middleSamples_exact rule right (state,left), tileEndState_single]
    simp only [quietHistory, TileMove, Prod.mk.injEq, fastChainAdvance_exact]
    constructor
    · rintro ⟨seed,seeded,drive,ends,sends⟩
      exact ⟨seed,seeded,drive,ends.symm,(fourSlotSeeds_silent seed seeded).symm,sends⟩
    · rintro ⟨seed,seeded,drive,ends,_,sends⟩
      exact ⟨seed,seeded,drive,ends.symm,sends⟩
  | succ n ih =>
    rw [quietTileSamples, extendQuietSamples_member, tileEndState_last]
    simp only [quietHistory_prefix, quietHistory_last, TileMove, fastChainAdvance_exact]
    constructor
    · rintro ⟨⟨mid,earlier⟩,present,east,west,drive,equal⟩
      have port : left = quietAppend earlier (west,seedWestMessage mid) := congrArg Prod.snd equal
      have base : quietPrefix left = earlier := by rw [port, quietPrefix_append]
      have letter : quietLast left = (west,seedWestMessage mid) := by rw [port, quietLast_append]
      refine ⟨mid,(ih _ _ _).mp (by rwa [base]),drive,?_⟩
      rw [letter]
      exact ⟨(congrArg Prod.fst equal).symm,east.symm,rfl⟩
    · rintro ⟨mid,previous,drive,ends,east,west⟩
      refine ⟨(mid,quietPrefix left),(ih _ _ _).mpr previous,east.symm,(quietLast left).1,drive,?_⟩
      apply Prod.ext
      · exact ends.symm
      · rw [← west]
        exact (quietAppend_parts left).symm

def quietSamplesColumn {later : Nat} (samples : List (QuietSample later)) : PortColumn :=
  samples.map fun (state,port) => (tileSnapshot state, 2 ^ port.val)

theorem quietSamplesColumn_member {later : Nat} (samples : List (QuietSample later))
    (label : Fin 128) (left : QuietPort later) :
    (readLabelMask (labelMasks (quietSamplesColumn samples)) label).testBit left.val = true ↔
      ∃ state, (state,left) ∈ samples ∧ tileSnapshot state = label := by
  simp only [quietSamplesColumn, labelMasks_member, List.mem_map, Prod.exists, Prod.mk.injEq,
    Nat.testBit_two_pow, decide_eq_true_eq]
  constructor
  · rintro ⟨mask,⟨state,port,present,report,rfl⟩,bit⟩
    have same : port = left := Fin.ext (by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using bit)
    exact ⟨state,same ▸ present,report⟩
  · rintro ⟨state,present,report⟩
    exact ⟨2 ^ left.val,⟨state,left,present,report,rfl⟩,by simp [Nat.testBit_two_pow]⟩

theorem quietSamplesColumn_exact (rule : Rule) (later : Nat) (label : Fin 128) (left right : QuietPort later) :
    (readLabelMask (labelMasks (quietSamplesColumn (quietTileSamples rule later right))) label).testBit left.val = true ↔
      SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
        (quietHistory later left) (quietHistory later right) label := by
  rw [quietSamplesColumn_member, tileEndpoint_iff_endState]
  simp only [quietTileSamples_exact]

end CVLab

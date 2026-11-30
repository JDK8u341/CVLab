import CVLab.FourSlotWindowResults
import CVLab.IndependentWindows
import CVLab.IndependentRecognizer
import CVLab.TiledFourSlot

namespace CVLab

open BoundaryMachine

def fourSlotLanguage (rule : Rule) : List (Fin 128) → Prop :=
  let source := fourSlotSource rule
  source.WireAllowed source.emit (source.reachableStates fourSlotSeeds)

def tiledFourSlotLanguage (copies : Nat) (rule : Rule) : List (Fin copies → Fin 128) → Prop :=
  (tiledFourSlotMachine copies rule).HistoryAllowed fun states =>
    ∀ i, states i ∈ (fourSlotSource rule).reachableStates fourSlotSeeds

abbrev FourSlotPair (copies : Nat) := IndependentView (Fin copies) (Fin 6) (Fin 4)

def FourSlotPair.read {copies : Nat} : FourSlotPair copies → (Fin copies → Fin 128) → Nat :=
  IndependentView.read fourSlotView fourSlotSingleView (fun first second => first + 16 * second)

theorem tiledFourSlotLanguage_iff (copies : Nat) (rule : Rule) (word : List (Fin copies → Fin 128)) :
    tiledFourSlotLanguage copies rule word ↔ independentLanguage (fun _ => fourSlotLanguage rule) word := by
  unfold tiledFourSlotLanguage
  rw [tiledFourSlotMachine_independent, independent_historyAllowed_iff]
  simp only [independentLanguage, fourSlotLanguage, historyAllowed_iff_wireAllowed]

private theorem fourSlot_language_factor (rule : Rule) {factor word : List (Fin 128)}
    (inside : factor <:+: word) (legal : fourSlotLanguage rule word) : fourSlotLanguage rule factor :=
  (fourSlotSource rule).wireAllowed_factor _ ((fourSlotSource rule).reachable_list_closed fourSlotSeeds _ rfl) inside legal

private theorem life_language : fourSlotLanguage life = LifeFourSlot.source.WireAllowed LifeFourSlot.source.emit LifeFourSlot.states := by
  change LifeFourSlot.source.WireAllowed _ (LifeFourSlot.source.reachableStates _) = _
  rw [LifeFourSlot.search]
  rfl

private theorem highLife_language :
    fourSlotLanguage highLife = HighLifeFourSlot.source.WireAllowed HighLifeFourSlot.source.emit HighLifeFourSlot.states := by
  change HighLifeFourSlot.source.WireAllowed _ (HighLifeFourSlot.source.reachableStates _) = _
  rw [HighLifeFourSlot.search]
  rfl

private theorem fixed_history (source : BoundaryMachine (Fin 512) (Fin 2) (Fin 128))
    (states : List (Fin 512)) (start : Fin 512) (command : Fin 2) (label : Fin 128)
    (member : start ∈ states) (fixed : source.advance command start = start) (reports : source.emit start = label)
    (length : Nat) : source.WireAllowed source.emit states (List.replicate length label) := by
  apply (source.historyAllowed_iff_wireAllowed states _).mp
  refine ⟨start, member, ?_⟩
  cases length with
  | zero => exact .inl rfl
  | succ length =>
    refine .inr ⟨List.replicate length command, ?_⟩
    induction length with
    | zero => simp [outputHistory, reports]
    | succ n ih =>
      change source.emit start :: source.outputHistory (source.advance command start) (List.replicate n command) =
        label :: List.replicate (n + 1) label
      rw [reports, fixed, ih]

set_option maxRecDepth 30000 in
private theorem fourSlot_constant (rule : Rule) (supported : rule = life ∨ rule = highLife) (length : Nat) :
    fourSlotLanguage rule (List.replicate length 0) := by
  rcases supported with rfl | rfl
  · rw [life_language]
    exact fixed_history _ _ 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) length
  · rw [highLife_language]
    exact fixed_history _ _ 0 0 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) length

private theorem tiled_check_transport {copies : Nat} (rule : Rule) (selected : List (FourSlotPair copies)) (bound : Nat) :
    WindowComplete (tiledFourSlotLanguage copies rule) (selected.map FourSlotPair.read) bound ↔
      WindowComplete (independentLanguage (fun _ : Fin copies => fourSlotLanguage rule)) (selected.map FourSlotPair.read) bound := by
  simp only [WindowComplete, ProjectsTo, tiledFourSlotLanguage_iff]

private theorem individual_checks_of_tiled {copies : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (selected : List (FourSlotPair copies)) (bound : Nat)
    (complete : WindowComplete (tiledFourSlotLanguage copies rule) (selected.map FourSlotPair.read) bound)
    (i : Fin copies) :
    WindowComplete (fourSlotLanguage rule)
      (((IndependentView.localChoices i selected).map fourSlotView) ++ fourSlotSingles) bound :=
  local_windowComplete_of_independent (fun _ => fourSlotLanguage rule) (fun _ => 0) fourSlotView fourSlotSingleView
    (fun x y => x + 16 * y) selected bound (fun _ => fourSlot_language_factor rule)
    (fun _ => fourSlot_constant rule supported) (List.finRange 4) mem_finRange ((tiled_check_transport rule _ _).mp complete) i

private theorem tiled_of_individual_checks {copies : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife) (selected : List (FourSlotPair copies)) (bound : Nat)
    (complete : ∀ i, WindowComplete (fourSlotLanguage rule) ((IndependentView.localChoices i selected).map fourSlotView) bound) :
    WindowComplete (tiledFourSlotLanguage copies rule) (selected.map FourSlotPair.read) bound :=
  (tiled_check_transport rule _ _).mpr
    (independent_windowComplete_of_local (fun _ => fourSlotLanguage rule) (fun _ => 0) fourSlotView fourSlotSingleView
      (fun x y => x + 16 * y) selected bound (fun _ => fourSlot_language_factor rule)
      (fun _ => fourSlot_constant rule supported) complete)

/-- For every number of separated Life tiles, each tile needs its own core/third-satellite pair. -/
theorem tiledLifeWindowTwo {copies : Nat} (selected : List (FourSlotPair copies)) :
    WindowComplete (tiledFourSlotLanguage copies life) (selected.map FourSlotPair.read) 2 ↔
      ∀ i : Fin copies, IndependentView.within i (2 : Fin 6) ∈ selected := by
  constructor
  · intro complete i
    have necessary := individual_checks_of_tiled life (.inl rfl) selected 2 complete i
    rw [life_language] at necessary
    exact (IndependentView.mem_localChoices i selected _).mp (lifeFourSlot_necessary_with_singles _ necessary)
  · intro chosen
    apply tiled_of_individual_checks life (.inl rfl) selected 2
    intro i
    rw [life_language, windowComplete_iff_completeWindows]
    exact (lifeFourSlotWindowTwo _).mpr ((IndependentView.mem_localChoices i selected _).mpr (chosen i))

/-- HighLife needs two independent pairs per tile even when arbitrary cross-tile pairs are available. -/
theorem tiledHighLifeWindowTwo {copies : Nat} (selected : List (FourSlotPair copies)) :
    WindowComplete (tiledFourSlotLanguage copies highLife) (selected.map FourSlotPair.read) 2 ↔
      ∀ i : Fin copies, IndependentView.within i (2 : Fin 6) ∈ selected ∧
        (IndependentView.within i (0 : Fin 6) ∈ selected ∨ IndependentView.within i (1 : Fin 6) ∈ selected) := by
  constructor
  · intro complete i
    have necessary := individual_checks_of_tiled highLife (.inr rfl) selected 2 complete i
    rw [highLife_language] at necessary
    simpa only [IndependentView.mem_localChoices] using highLifeFourSlot_necessary_with_singles _ necessary
  · intro chosen
    apply tiled_of_individual_checks highLife (.inr rfl) selected 2
    intro i
    rw [highLife_language, windowComplete_iff_completeWindows]
    exact (highLifeFourSlotWindowTwo _).mpr (by simpa only [IndependentView.mem_localChoices] using chosen i)

theorem tiledLife_pair_count {copies : Nat} (selected : List (FourSlotPair copies))
    (complete : WindowComplete (tiledFourSlotLanguage copies life) (selected.map FourSlotPair.read) 2) :
    copies ≤ selected.length := by
  classical
  let necessary : List (FourSlotPair copies) := (List.finRange copies).map (fun i => IndependentView.within i 2)
  have unique : necessary.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct copies).imp fun distinct equal => distinct (IndependentView.within.inj equal).1
  have belongs : ∀ entry ∈ necessary, entry ∈ selected := by
    intro entry present
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
    exact (tiledLifeWindowTwo selected).mp complete i
  simpa [necessary] using nodup_length_of_subset necessary selected unique belongs

theorem tiledHighLife_pair_count {copies : Nat} (selected : List (FourSlotPair copies))
    (complete : WindowComplete (tiledFourSlotLanguage copies highLife) (selected.map FourSlotPair.read) 2) :
    2 * copies ≤ selected.length := by
  classical
  have needed := (tiledHighLifeWindowTwo selected).mp complete
  let extra (i : Fin copies) : Fin 6 := if IndependentView.within i 0 ∈ selected then 0 else 1
  have extraChosen (i : Fin copies) : IndependentView.within i (extra i) ∈ selected := by
    rcases (needed i).2 with zero | one
    · simp [extra, zero]
    · by_cases zero : IndependentView.within i 0 ∈ selected <;> simp [extra, zero, one]
  have extraDistinct (i : Fin copies) : (2 : Fin 6) ≠ extra i := by unfold extra; split <;> decide
  let group (i : Fin copies) : List (FourSlotPair copies) := [IndependentView.within i 2, IndependentView.within i (extra i)]
  let necessary := (List.finRange copies).flatMap group
  have unique : necessary.Nodup := by
    apply List.pairwise_flatMap.mpr
    refine ⟨fun i _ => ?_, (finRange_distinct copies).imp ?_⟩
    · simp [group, extraDistinct i]
    · intro i j different a inFirst b inSecond
      simp only [group, List.mem_cons, List.not_mem_nil, or_false] at inFirst inSecond
      rcases inFirst with rfl | rfl <;> rcases inSecond with rfl | rfl <;>
        exact fun eq => different (IndependentView.within.inj eq).1
  have belongs : ∀ entry ∈ necessary, entry ∈ selected := by
    intro entry present
    obtain ⟨i, _, belongs⟩ := List.mem_flatMap.mp present
    simp only [group, List.mem_cons, List.not_mem_nil, or_false] at belongs
    rcases belongs with rfl | rfl
    · exact (needed i).1
    · exact extraChosen i
  have count := nodup_length_of_subset necessary selected unique belongs
  simpa [necessary, group, List.length_flatMap, List.map_const', Nat.mul_comm] using count

theorem tiledLife_optimal_pairs (copies : Nat) :
    ∃ selected : List (FourSlotPair copies), selected.length = copies ∧
      WindowComplete (tiledFourSlotLanguage copies life) (selected.map FourSlotPair.read) 2 := by
  let selected : List (FourSlotPair copies) := (List.finRange copies).map (fun i => IndependentView.within i 2)
  exact ⟨selected, by simp [selected], (tiledLifeWindowTwo selected).mpr fun i => List.mem_map_of_mem (mem_finRange i)⟩

theorem tiledHighLife_optimal_pairs (copies : Nat) :
    ∃ selected : List (FourSlotPair copies), selected.length = 2 * copies ∧
      WindowComplete (tiledFourSlotLanguage copies highLife) (selected.map FourSlotPair.read) 2 := by
  let group (i : Fin copies) : List (FourSlotPair copies) := [IndependentView.within i 2, IndependentView.within i 0]
  let selected := (List.finRange copies).flatMap group
  refine ⟨selected, by simp [selected, group, List.length_flatMap, List.map_const', Nat.mul_comm],
    (tiledHighLifeWindowTwo selected).mpr fun i => ⟨?_, Or.inl ?_⟩⟩
  · exact List.mem_flatMap.mpr ⟨i, mem_finRange i, by simp [group]⟩
  · exact List.mem_flatMap.mpr ⟨i, mem_finRange i, by simp [group]⟩

set_option maxRecDepth 30000 in
private theorem separation_witness (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    fourSlotLanguage rule [0,0] ∧ fourSlotLanguage rule [1,0] ∧ fourSlotLanguage rule [1,4] ∧
      ¬ fourSlotLanguage rule [0,4] := by
  rcases supported with rfl | rfl
  · rw [life_language]
    unfold WireAllowed
    decide +kernel
  · rw [highLife_language]
    unfold WireAllowed
    decide +kernel

/-- Explicit deterministic recognition of the full tiled language has at least exponentially many states. -/
theorem tiledFourSlot_recognizer_lower (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (copies : Nat) {size : Nat} (recognizer : BoundaryMachine (Fin size) (Fin copies → Fin 128) Bool)
    (initial : Fin size) (recognizes : ∀ word, recognizer.emit (recognizer.run initial word) = true ↔
      tiledFourSlotLanguage copies rule word) : 2 ^ copies ≤ size := by
  obtain ⟨baseZero, baseOne, markOne, markZero⟩ := separation_witness rule supported
  exact independent_recognizer_lower (fourSlotLanguage rule) 0 1 0 4 baseZero baseOne markOne markZero
    copies recognizer initial (fun word => (recognizes word).trans (tiledFourSlotLanguage_iff copies rule word))

end CVLab

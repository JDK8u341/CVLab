import CVLab.Certificates.FourSlotFrontier

namespace CVLab

open BoundaryMachine

private abbrev FourSlotMachine := BoundaryMachine (Fin 512) (Fin 2) (Fin 128)

private def CheckedRejection (source : FourSlotMachine) (states : List (Fin 512))
    (required : List (Fin 6)) (before : List (Fin 128)) (last : Fin 128) : Prop :=
  source.WireAllowed source.emit states before ∧
  ¬ source.WireAllowed source.emit states (before ++ [last]) ∧
  source.WireAllowed source.emit states (before ++ [last]).tail ∧
  ∀ i : Fin 6, i ∉ required →
    source.WireAllowed (fourSlotView i ∘ source.emit) states ((before ++ [last]).map (fourSlotView i))

private theorem cover_rejection (source : FourSlotMachine) (states : List (Fin 512))
    (closed : ∀ s ∈ states, ∀ u, source.advance u s ∈ states)
    {required : List (Fin 6)} {before : List (Fin 128)} {last : Fin 128}
    (checked : CheckedRejection source states required before last) (long : 2 < (before ++ [last]).length)
    (indices : List (Fin 6)) (complete : source.CompleteWindows source.emit states (indices.map fourSlotView) 2) :
    ∃ i ∈ indices, i ∈ required := by
  obtain ⟨prefixOK, rejects, tailOK, requiredToReject⟩ := checked
  have minimal := (source.minimallyForbidden_snoc_iff source.emit states closed before last).mpr ⟨prefixOK, rejects, tailOK⟩
  obtain ⟨view, member, rejected⟩ :=
    (source.completeWindows_iff_hits source.emit states (indices.map fourSlotView) closed 2).mp complete _ minimal long
  obtain ⟨i, selected, rfl⟩ := List.mem_map.mp member
  exact ⟨i, selected, Classical.byContradiction fun absent => rejected (requiredToReject i absent)⟩

private theorem sufficient_of_pairs (source : FourSlotMachine) (states : List (Fin 512))
    (closed : ∀ s ∈ states, ∀ u, source.advance u s ∈ states)
    {chosen wanted : List (Fin 6)} (includes : ∀ i ∈ chosen, i ∈ wanted)
    (complete : source.CompleteWindows source.emit states (chosen.map fourSlotView) 2) :
    source.CompleteWindows source.emit states (wanted.map fourSlotView) 2 := by
  apply source.completeWindows_mono source.emit states _ closed _ (Nat.le_refl 2) complete
  intro view present
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp present
  exact List.mem_map_of_mem (includes i member)

set_option maxRecDepth 30000 in
private theorem life_lower : CheckedRejection LifeFourSlot.source LifeFourSlot.states [2] [2,6] 0 := by
  unfold CheckedRejection WireAllowed
  decide +kernel

set_option maxRecDepth 30000 in
private theorem highLife_lower :
    CheckedRejection HighLifeFourSlot.source HighLifeFourSlot.states [2] [2,6] 0 ∧
    CheckedRejection HighLifeFourSlot.source HighLifeFourSlot.states [0,1] [85,115] 114 := by
  unfold CheckedRejection WireAllowed
  decide +kernel

/-- The two-time windows for the four-slot Life network require exactly the core/third-satellite pair. -/
theorem lifeFourSlotWindowTwo (indices : List (Fin 6)) :
    LifeFourSlot.source.CompleteWindows LifeFourSlot.source.emit LifeFourSlot.states (indices.map fourSlotView) 2 ↔
      (2 : Fin 6) ∈ indices := by
  let machine := LifeFourSlot.source
  let states := LifeFourSlot.states
  have closed := machine.reachable_list_closed fourSlotSeeds states LifeFourSlot.search
  constructor
  · intro complete
    obtain ⟨i, present, only⟩ := cover_rejection machine states closed life_lower (by decide) indices complete
    simpa only [List.mem_singleton.mp only] using present
  · intro needed
    apply sufficient_of_pairs machine states closed (chosen := [2]) _ LifeFourSlot.Views2.exact
    intro i present
    simpa only [List.mem_singleton.mp present] using needed

/-- HighLife also needs the core paired with at least one of the original two satellites. -/
theorem highLifeFourSlotWindowTwo (indices : List (Fin 6)) :
    HighLifeFourSlot.source.CompleteWindows HighLifeFourSlot.source.emit HighLifeFourSlot.states (indices.map fourSlotView) 2 ↔
      (2 : Fin 6) ∈ indices ∧ ((0 : Fin 6) ∈ indices ∨ (1 : Fin 6) ∈ indices) := by
  let machine := HighLifeFourSlot.source
  let states := HighLifeFourSlot.states
  have closed := machine.reachable_list_closed fourSlotSeeds states HighLifeFourSlot.search
  constructor
  · intro complete
    obtain ⟨i, present, only⟩ := cover_rejection machine states closed highLife_lower.1 (by decide) indices complete
    obtain ⟨j, selected, covered⟩ := cover_rejection machine states closed highLife_lower.2 (by decide) indices complete
    refine ⟨by simpa only [List.mem_singleton.mp only] using present, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
    rcases covered with rfl | rfl
    · exact Or.inl selected
    · exact Or.inr selected
  · rintro ⟨third, first | second⟩
    · apply sufficient_of_pairs machine states closed (chosen := [0,2]) _ HighLifeFourSlot.Views02.exact
      intro i present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact first
      · exact third
    · apply sufficient_of_pairs machine states closed (chosen := [1,2]) _ HighLifeFourSlot.Views12.exact
      intro i present
      simp only [List.mem_cons, List.not_mem_nil, or_false] at present
      rcases present with rfl | rfl
      · exact second
      · exact third

end CVLab

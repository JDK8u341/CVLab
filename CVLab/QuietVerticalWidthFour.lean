import CVLab.QuietVerticalPacked
import CVLab.Certificates.QuietWidthFour

namespace CVLab

set_option Elab.async false
set_option maxRecDepth 45000
set_option maxHeartbeats 45000000

private abbrev Label4 := QuietVerticalLabel 4
private abbrev Parent4 := QuietVerticalParent 4

private def widthFourRow (label : Label4) (parent : Parent4) : Nat :=
  (widthFourTransitionBlocks label >>> (64*parent.val)) &&& (2^64-1)

private theorem widthFourRow_verified :
    ∀ (label : Label4) (parent : Parent4), widthFourRow label parent = tabulate (quietVerticalEdge label parent) := by
  decide +kernel

private def widthFourAdvance (pool : Nat) (label : Label4) : Nat :=
  selectMaskUnion (List.finRange 64) pool (widthFourRow label)

private theorem widthFourAdvance_eq (pool : Nat) (label : Label4) :
    widthFourAdvance pool label = quietVerticalPackedAdvance pool label := by
  change selectMaskUnion (List.finRange 64) pool (widthFourRow label) =
    selectMaskUnion (List.finRange 64) pool (fun parent : Parent4 => tabulate (quietVerticalEdge label parent))
  apply congrArg (selectMaskUnion (List.finRange 64) pool)
  funext parent
  exact widthFourRow_verified label parent

private def widthFourLatest (label : Label4) : Nat :=
  widthFourAdvance (quietVerticalPackedInitial 4) label

private theorem widthFourLatest_next :
    ∀ first second : Label4, widthFourAdvance (widthFourLatest first) second = widthFourLatest second := by
  decide +kernel

private theorem widthFourLatest_live : ∀ label : Label4, widthFourLatest label ≠ 0 := by
  decide +kernel

private theorem widthFourTrace_pool (labels : List Label4) (pool : Nat)
    (invariant : pool = quietVerticalPackedInitial 4 ∨ ∃ label, pool = widthFourLatest label) :
    quietVerticalPackedRun pool labels = quietVerticalPackedInitial 4 ∨
      ∃ label, quietVerticalPackedRun pool labels = widthFourLatest label := by
  induction labels generalizing pool with
  | nil => exact invariant
  | cons label rest ih =>
    apply ih
    right
    refine ⟨label,?_⟩
    rw [← widthFourAdvance_eq]
    rcases invariant with rfl | ⟨last,rfl⟩
    · rfl
    · exact widthFourLatest_next last label

/-- After a shared row of width four is imposed, the exact reachable pool
    depends only on that newest row, for an arbitrary earlier prefix. -/
theorem quietVertical_widthFour_latest (before : List Label4) (label : Label4) :
    quietVerticalPackedRun (quietVerticalPackedInitial 4) (before ++ [label]) =
      quietVerticalPackedAdvance (quietVerticalPackedInitial 4) label := by
  rw [quietVerticalPackedRun_append]
  change quietVerticalPackedAdvance (quietVerticalPackedRun (quietVerticalPackedInitial 4) before) label = _
  rcases widthFourTrace_pool before _ (Or.inl rfl) with base | ⟨old,history⟩
  · rw [base]
  · rw [history,← widthFourAdvance_eq, widthFourLatest_next]
    exact widthFourAdvance_eq _ _

theorem quietVertical_widthFour_complete (labels : List (QuietVerticalLabel 4)) : QuietVerticalAccepts labels := by
  apply (quietVerticalAccepts_iff_packed _).mpr
  rcases widthFourTrace_pool labels _ (Or.inl rfl) with base | ⟨latest,reached⟩
  · rw [base]
    decide +kernel
  · rw [reached]
    exact widthFourLatest_live latest

/-- At widths at most four there are no forbidden crops, for any height. -/
theorem quietVertical_small_width_complete {width : Nat} (narrow : width ≤ 4)
    (labels : List (QuietVerticalLabel width)) : QuietVerticalAccepts labels := by
  let liftLabel (label : QuietVerticalLabel width) : QuietVerticalLabel 4 :=
    ⟨label.val,Nat.lt_of_lt_of_le label.isLt (Nat.pow_le_pow_right (by decide) narrow)⟩
  let widened := labels.map liftLabel
  have length : widened.length = labels.length := List.length_map liftLabel
  have reached := quietVertical_widthFour_complete widened
  obtain ⟨rows,quiet,outputs⟩ :=
    (quietVerticalCrop_iff_accepts life (Or.inl rfl) widened length).mpr reached
  apply (quietVerticalCrop_iff_accepts life (Or.inl rfl) labels rfl).mp
  refine ⟨rows,quiet,?_⟩
  intro i x
  let wideRow : Fin widened.length := ⟨i.val,by rw [length]; exact i.isLt⟩
  let wideColumn : Fin 4 := ⟨x.val,by have := x.isLt; omega⟩
  have seen := outputs wideRow wideColumn
  change step life (quietBandConfig rows) (x.val,2*(i.val : Int)+1) =
    (widened[i.val]'wideRow.isLt).val.testBit x.val at seen
  simpa only [widened,List.getElem_map,liftLabel] using seen

end CVLab

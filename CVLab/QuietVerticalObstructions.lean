import CVLab.QuietVerticalPacked

namespace CVLab

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 40000000

private abbrev FiveLabel := QuietVerticalLabel 5
private def bottomTrace : List FiveLabel := [23,14,23,30,23,29,23]
private def topTrace : List FiveLabel := [14,23,30,23,29,23]
private def bottomPool : Nat := 0x200000000000100000
private def topPool : Nat := 0x2840084002300040021002140000

private theorem bottomTrace_run :
    quietVerticalPackedRun (quietVerticalPackedInitial 5) bottomTrace = bottomPool := by
  decide +kernel

private theorem topTrace_run :
    quietVerticalPackedRun (quietVerticalPackedInitial 5) topTrace = topPool := by
  decide +kernel

private theorem bottomPool_cycle :
    quietVerticalPackedRun bottomPool ([23,23] : List FiveLabel) = bottomPool := by
  decide +kernel

private theorem topPool_cycle :
    quietVerticalPackedRun topPool ([23,23] : List FiveLabel) = topPool := by
  decide +kernel

private theorem bottomPool_final :
    quietVerticalPackedRun bottomPool ([9] : List FiveLabel) = 0 := by
  decide +kernel

private theorem topPool_final :
    quietVerticalPackedRun topPool ([9] : List FiveLabel) = 0x1402040200000002002800281400 := by
  decide +kernel

private theorem quietVerticalPackedRun_repeat_pair {width : Nat} (pool : Nat)
    (label : QuietVerticalLabel width) (cycle : quietVerticalPackedRun pool [label,label] = pool)
    (copies : Nat) : quietVerticalPackedRun pool (List.replicate (2*copies) label) = pool := by
  induction copies with
  | zero => rfl
  | succ count ih =>
    rw [show 2*(count+1) = 2+2*count by omega,← List.replicate_append_replicate,quietVerticalPackedRun_append]
    change quietVerticalPackedRun (quietVerticalPackedRun pool [label,label])
      (List.replicate (2*count) label) = pool
    rwa [cycle]

/-- A forbidden band can contain an arbitrary number of extra pairs of shared
    rows while keeping width five. Bits index columns from left to right. -/
def quietFiveObstruction (copies : Nat) : List (QuietVerticalLabel 5) :=
  (bottomTrace ++ List.replicate (2*copies) (23 : FiveLabel)) ++ [9]

@[simp] theorem quietFiveObstruction_length (copies : Nat) :
    (quietFiveObstruction copies).length = 8+2*copies := by
  simp [quietFiveObstruction,bottomTrace]
  omega

theorem quietFiveObstruction_rejected (copies : Nat) :
    ¬ QuietVerticalAccepts (quietFiveObstruction copies) := by
  rw [quietVerticalAccepts_iff_packed,quietFiveObstruction,quietVerticalPackedRun_append,
    quietVerticalPackedRun_append,bottomTrace_run,
    quietVerticalPackedRun_repeat_pair bottomPool 23 bottomPool_cycle,bottomPool_final]
  simp

theorem quietFiveObstruction_dropLast (copies : Nat) :
    QuietVerticalAccepts (quietFiveObstruction copies).dropLast := by
  rw [quietFiveObstruction,List.dropLast_append_cons,quietVerticalAccepts_iff_packed]
  change quietVerticalPackedRun (quietVerticalPackedInitial 5)
    ((bottomTrace ++ List.replicate (2*copies) 23) ++ []) ≠ 0
  rw [List.append_nil,quietVerticalPackedRun_append,bottomTrace_run,
    quietVerticalPackedRun_repeat_pair bottomPool 23 bottomPool_cycle]
  decide

theorem quietFiveObstruction_tail (copies : Nat) :
    QuietVerticalAccepts (quietFiveObstruction copies).tail := by
  have rest : (quietFiveObstruction copies).tail = (topTrace ++ List.replicate (2*copies) 23) ++ [9] := rfl
  rw [rest,quietVerticalAccepts_iff_packed,quietVerticalPackedRun_append,quietVerticalPackedRun_append,
    topTrace_run,quietVerticalPackedRun_repeat_pair topPool 23 topPool_cycle,topPool_final]
  decide

/-- For every even height at least eight, a fixed five-column crop gives a
    simultaneous constraint that all proper projections fail to detect.
    Dropping a row lets exactly that row be filled by the boundary relation. -/
theorem quietFiveObstruction_planar (rule : Rule) (supported : rule = life ∨ rule = highLife) (copies : Nat) :
    let word := quietFiveObstruction copies
    (¬ ∃ rows : QuietBandParents word.length, QuietVerticalCrop rule word rows) ∧
    (∀ (left : List (QuietVerticalLabel 5)) omitted right, word = left ++ omitted :: right →
      ∃ replacement, ∃ rows : QuietBandParents word.length, QuietVerticalCrop rule (left ++ replacement :: right) rows) := by
  let word := quietFiveObstruction copies
  refine ⟨fun witness => quietFiveObstruction_rejected copies
    ((quietVerticalCrop_iff_accepts rule supported word rfl).mp witness),?_⟩
  intro left omitted right splitAt
  change word = left ++ omitted :: right at splitAt
  have front := quietFiveObstruction_dropLast copies
  have back := quietFiveObstruction_tail copies
  change QuietVerticalAccepts word.dropLast at front
  change QuietVerticalAccepts word.tail at back
  obtain ⟨replacement,available⟩ := quietVerticalAccepts_omit_any left right omitted
    (splitAt ▸ front) (splitAt ▸ back)
  have count : (left ++ replacement :: right).length = word.length := by rw [splitAt]; simp
  exact ⟨replacement,(quietVerticalCrop_iff_accepts rule supported _ count).mpr available⟩

/-- Arbitrarily long identical recent outputs leave two quiet crops with
    different continuations. The same next row distinguishes them. -/
theorem quietVertical_no_fixed_suffix (horizon : Nat) :
    ∃ bottom top recent : List (QuietVerticalLabel 5), horizon ≤ recent.length ∧
      QuietVerticalAccepts (bottom ++ recent) ∧ QuietVerticalAccepts (top ++ recent) ∧
      ¬ QuietVerticalAccepts ((bottom ++ recent) ++ [9]) ∧
      QuietVerticalAccepts ((top ++ recent) ++ [9]) := by
  let common := List.replicate (2*horizon) (23 : FiveLabel)
  have front : (quietFiveObstruction horizon).dropLast = bottomTrace ++ common := by
    simp [quietFiveObstruction,common]
  have back : (quietFiveObstruction horizon).tail = (topTrace ++ common) ++ [9] := rfl
  have bottomReady := quietFiveObstruction_dropLast horizon
  have topExtension := quietFiveObstruction_tail horizon
  rw [front] at bottomReady
  rw [back] at topExtension
  exact ⟨bottomTrace,topTrace,common,by simp [common]; omega,bottomReady,
    quietVerticalAccepts_prefix _ _ topExtension,quietFiveObstruction_rejected horizon,topExtension⟩

def QuietVerticalProjection {width : Nat} (rule : Rule) (word : List (QuietVerticalLabel width))
    (kept : Fin word.length → Prop) : Prop :=
  ∃ rows : QuietBandParents word.length, QuietBandParentsQuiet rows ∧
    ∀ (i : Fin word.length) (x : Fin width), kept i →
      step rule (quietBandConfig rows) (x.val,2*(i.val : Int)+1) = word[i.val].val.testBit x.val

theorem quietFiveObstruction_proper_projection (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (copies : Nat) (kept : Fin (quietFiveObstruction copies).length → Prop)
    (omission : ∃ i, ¬ kept i) : QuietVerticalProjection rule (quietFiveObstruction copies) kept := by
  let word := quietFiveObstruction copies
  obtain ⟨omitted,missing⟩ := omission
  have splitAt : word = word.take omitted.val ++ word[omitted.val]'omitted.isLt :: word.drop (omitted.val+1) := by
    rw [← List.drop_eq_getElem_cons omitted.isLt,List.take_append_drop]
  obtain ⟨replacement,rows,available⟩ := (quietFiveObstruction_planar rule supported copies).2 _ _ _ splitAt
  have sameWord : word.set omitted.val replacement = word.take omitted.val ++ replacement :: word.drop (omitted.val+1) := by
    rw [List.set_eq_take_append_cons_drop,if_pos omitted.isLt]
  change QuietVerticalCrop rule (word.take omitted.val ++ replacement :: word.drop (omitted.val+1)) rows at available
  rw [← sameWord] at available
  refine ⟨rows,available.1,?_⟩
  intro i x active
  have different : omitted.val ≠ i.val := fun equal => missing ((Fin.ext equal).symm ▸ active)
  let j : Fin (word.set omitted.val replacement).length := ⟨i.val,by simpa only [List.length_set] using i.isLt⟩
  have seen := available.2 j x
  change step rule (quietBandConfig rows) (x.val,2*(i.val : Int)+1) =
    ((word.set omitted.val replacement)[i.val]'j.isLt).val.testBit x.val at seen
  rwa [List.getElem_set_ne different] at seen

/-- No fixed number of output rows suffices for testing simultaneous
    realizability by projection, even with horizontal width fixed at five. -/
theorem quietVertical_no_fixed_projection_arity (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (arity : Nat) :
    ∃ word : List (QuietVerticalLabel 5), arity < word.length ∧
      (¬ ∃ rows : QuietBandParents word.length, QuietVerticalCrop rule word rows) ∧
      ∀ selected : List (Fin word.length), selected.length ≤ arity →
        QuietVerticalProjection rule word (· ∈ selected) := by
  let word := quietFiveObstruction arity
  have larger : arity < word.length := by simp [word]; omega
  refine ⟨word,larger,(quietFiveObstruction_planar rule supported arity).1,?_⟩
  intro selected size
  apply quietFiveObstruction_proper_projection rule supported arity
  apply Classical.byContradiction
  intro impossible
  have all (i : Fin word.length) : i ∈ selected := by
    apply Classical.byContradiction
    exact fun missing => impossible ⟨i,missing⟩
  have order := nodup_length_of_subset (List.finRange word.length) selected (finRange_distinct _)
    (fun i _ => all i)
  simp only [List.length_finRange] at order
  omega

end CVLab

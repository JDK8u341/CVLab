import CVLab.PackedWindow
import CVLab.QuietVerticalComposition

namespace CVLab

def quietVerticalPackedInitial (width : Nat) : Nat := tabulate (@quietVerticalQuiet width)

def quietVerticalPackedAdvance {width : Nat} (pool : Nat) (label : QuietVerticalLabel width) : Nat :=
  selectMaskUnion (List.finRange (2^(width+2))) pool
    (fun start => tabulate (quietVerticalEdge label start))

def quietVerticalPackedRun {width : Nat} (pool : Nat) (labels : List (QuietVerticalLabel width)) : Nat :=
  labels.foldl quietVerticalPackedAdvance pool

theorem quietVerticalPackedRun_append {width : Nat} (pool : Nat)
    (front rear : List (QuietVerticalLabel width)) :
    quietVerticalPackedRun pool (front ++ rear) =
      quietVerticalPackedRun (quietVerticalPackedRun pool front) rear :=
  List.foldl_append

theorem quietVerticalPackedRun_member {width : Nat} (pool : Nat) (states : List (QuietVerticalParent width))
    (related : ∀ p : QuietVerticalParent width, p ∈ states ↔ pool.testBit p.val = true)
    (labels : List (QuietVerticalLabel width)) (finish : QuietVerticalParent width) :
    finish ∈ relationRun (List.finRange (2^(width+2))) quietVerticalEdge states labels ↔
      (quietVerticalPackedRun pool labels).testBit finish.val = true := by
  induction labels generalizing states pool with
  | nil => exact related _
  | cons label rest ih =>
    apply ih
    intro p
    have entry (source : QuietVerticalParent width) :
        (tabulate (quietVerticalEdge label source)).testBit p.val = quietVerticalEdge label source p :=
      congrFun (tabulate_observation (quietVerticalEdge label source)) p
    simp only [relationAdvance, mem_finRange, List.mem_filter, true_and, List.any_eq_true,
      related,quietVerticalPackedAdvance,selectMaskUnion_bit,entry]

private theorem quietVerticalPackedRun_bound {width : Nat} (pool : Nat)
    (inRange : pool < 2^(2^(width+2))) (labels : List (QuietVerticalLabel width)) :
    quietVerticalPackedRun pool labels < 2^(2^(width+2)) := by
  induction labels generalizing pool with
  | nil => exact inRange
  | cons label rest ih =>
    apply ih
    apply Nat.lt_pow_two_of_testBit
    intro i outside
    apply Bool.eq_false_iff.mpr
    intro present
    obtain ⟨start,_,_,edge⟩ := (selectMaskUnion_bit _ _ _ _).mp present
    have limit : tabulate (quietVerticalEdge label start) < 2^(2^(width+2)) := packBits_bound _ _
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le limit (Nat.pow_le_pow_right (by decide) outside))] at edge
    contradiction

theorem quietVerticalAccepts_iff_packed {width : Nat} (labels : List (QuietVerticalLabel width)) :
    QuietVerticalAccepts labels ↔ quietVerticalPackedRun (quietVerticalPackedInitial width) labels ≠ 0 := by
  let initial := (List.finRange (2^(width+2))).filter quietVerticalQuiet
  have sameStates (p : QuietVerticalParent width) :
      p ∈ initial ↔ (quietVerticalPackedInitial width).testBit p.val = true := by
    change p ∈ initial ↔ rowObservation _ (tabulate quietVerticalQuiet) p = true
    rw [tabulate_observation]
    simp [initial,mem_finRange]
  have accesses := quietVerticalPackedRun_member _ initial sameStates labels
  constructor
  · intro accepted empty
    obtain ⟨p,reachable,_⟩ := (quietVerticalAccepts_iff_run labels).mp accepted
    have active := (accesses p).mp reachable
    simp [empty] at active
  · intro nonzero
    have witness : ∃ p : QuietVerticalParent width,
        (quietVerticalPackedRun (quietVerticalPackedInitial width) labels).testBit p.val = true := by
      apply Classical.byContradiction
      intro missing
      apply nonzero
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases inside : j < 2^(width+2)
      · apply Bool.eq_false_iff.mpr
        exact fun present => missing ⟨⟨j,inside⟩,present⟩
      · apply Nat.testBit_lt_two_pow
        apply Nat.lt_of_lt_of_le (quietVerticalPackedRun_bound _ (packBits_bound _ _) labels)
        exact Nat.pow_le_pow_right (by decide) (by omega)
    obtain ⟨p,active⟩ := witness
    have included := (accesses p).mpr active
    obtain ⟨start,starts,path⟩ :=
      (relationRun_member (List.finRange (2^(width+2))) quietVerticalEdge mem_finRange initial labels p).mp included
    have clean : quietVerticalQuiet start = true := (List.mem_filter.mp starts).2
    exact ⟨start,p,clean,quietVerticalTrace_end labels start p clean path,path⟩

end CVLab

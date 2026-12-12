import CVLab.FrontSixthHorizonForm
import CVLab.FrontSixthResetAction

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (SegmentForm phaseOf)
open FrontFifth.History.Segment (blockBits blockBits_length)
open FrontFifth.History.ShortTail

private theorem run_effect (q : BlockProgram rule v) (late : 60 ≤ v)
    (input : Input) (ok : 7 ≤ finalLive input ∨ finalLive input = FrontStream.span input)
    (code : CompactCode rule v) :
    (Form.run (finalLive input)).effect q late (FrontStream.span input) code =
      q.advance late code input := by
  rcases ok with long | full
  · exact (advance_finalLive q late input long code).symm
  rw [Form.effect,if_pos full]
  rcases suffix_split input with ⟨_,shift⟩ | ⟨dead,_⟩
  · exact (shift q late code).symm
  · omega

/-- A single block scan produces a valid description and retains the
    terminal count. It acts like the word for every late age and rule. -/
theorem analyze_spec (q : BlockProgram rule v) (late : 60 ≤ v) (input : Input) :
    (analyze input).Valid (FrontStream.span input) ∧
    (analyze input).last = finalLive input ∧
    ∀ code, (analyze input).effect q late (FrontStream.span input) code =
      q.advance late code input := by
  have w := split_span 7 input
  have h := tail_span 7 input
  have n := split_finalLive 7 input
  have step := split_advance q late 7 input
  unfold analyze
  generalize splitTail 7 input = pair at w h n step ⊢
  obtain ⟨left,right⟩ := pair
  dsimp only at w h n step ⊢
  have tailLength := SegmentForm.ofBlocks_span right
  have tailCount := form_suffix right
  have run (code : CompactCode rule v) :
      (SegmentForm.ofBlocks right).runWith (q.guarded late) (q.advance late code left) =
        q.advance late code input :=
    (SegmentForm.ofBlocks_runWith (q.guarded late) _ right).trans (step code).symm
  have bound := finalLive_le left
  rw [finalLive_append] at n
  cases form : SegmentForm.ofBlocks right with
  | live length =>
    rw [form] at tailLength tailCount
    have whole : finalLive right = FrontStream.span right := by
      change 0+length = finalLive right at tailCount
      change length + 0 = FrontStream.span right at tailLength
      omega
    rw [if_pos whole] at n
    have ok : 7 ≤ finalLive input ∨ finalLive input = FrontStream.span input := by omega
    exact ⟨⟨finalLive_le input,ok⟩,rfl,run_effect q late input ok⟩
  | mixed leading tail =>
    rw [form] at tailLength tailCount
    change leading+(1+FrontStream.span tail) = FrontStream.span right at tailLength
    change finalLive tail = finalLive right at tailCount
    have fits := finalLive_le tail
    rw [if_neg (by omega : finalLive right ≠ FrontStream.span right)] at n
    have short : FrontStream.span tail ≤ 6 := by omega
    dsimp only
    rw [dif_pos short]
    let shape := profile (blockBits tail) (by rwa [blockBits_length])
    have elapsed : shape.1.val = FrontStream.span tail := blockBits_length _
    have last : shape.2.val = finalLive input := by
      rw [n,← tailCount]
      exact profile_suffix tail short
    by_cases allLive : finalLive left = FrontStream.span left
    · rw [if_pos allLive]
      refine ⟨?_,last,?_⟩
      · change finalLive left + leading + 1 + shape.1.val = _
        omega
      intro code
      have first := run code
      rw [form,run_open q late left allLive] at first
      exact (six_mixed_profile q late (finalLive left + leading) tail short code).symm.trans first
    · rw [if_neg allLive]
      have wide : 7 ≤ finalLive left + leading + 1 + FrontStream.span tail := by omega
      refine ⟨?_,last,?_⟩
      · change 7 ≤ finalLive left + leading + 1 + shape.1.val ∧
          finalLive left + leading + 1 + shape.1.val < _
        omega
      intro code
      have first := run code
      rw [form] at first
      exact (run_reset q late left (by omega) leading tail short wide code).symm.trans first

theorem analyze_valid (input : Input) : (analyze input).Valid (FrontStream.span input) :=
  (analyze_spec (BlockProgram.prepare (t := 60) (Compiled.prepare false (phaseOf 60))) (by decide) input).1

theorem analyze_last (input : Input) : (analyze input).last = finalLive input :=
  (analyze_spec (BlockProgram.prepare (t := 60) (Compiled.prepare false (phaseOf 60))) (by decide) input).2.1

theorem analyze_rank {q : BlockProgram rule v} {late : 60 ≤ v}
    (after : Directory q late) (input : Input) :
    (analyze input).rank after (FrontStream.span input) = after.encode input := by
  apply after.extensional
  intro code
  rw [Form.rank_effect,after.encode_exact]
  exact (analyze_spec q late input).2.2 code

end CVLab.FrontSixth.History.ActionRank.Horizon

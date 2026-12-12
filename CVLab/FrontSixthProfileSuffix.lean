import CVLab.FrontActionSaturated
import CVLab.FrontProfileRank

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (SegmentForm phaseOf)
open FrontFifth.History.Segment (blockBits blockBits_length)
open FrontFifth.History.ShortTail (profile)

private theorem live_prefix (n : Nat) (bits : List Bool)
    (short : (List.replicate n true ++ bits).length ≤ 6) :
    (profile (List.replicate n true ++ bits) short).2.val =
      (profile bits (by simp at short; omega)).2.val+n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : (List.replicate n true ++ bits).length ≤ 6 := by
      simp at short ⊢
      omega
    change (profile (List.replicate n true ++ bits) h).2.val+1 = _
    rw [ih,Nat.add_assoc]

/-- The profile in reverse chronological order records exactly the
    terminal live length of the sparse word, including zero-size blocks. -/
theorem profile_suffix (tail : Input) (short : FrontStream.span tail ≤ 6) :
    (profile (blockBits tail) (by rwa [blockBits_length])).2.val = finalLive tail := by
  revert short
  rw [← List.reverse_reverse tail]
  generalize tail.reverse = rev
  induction rev with
  | nil => intro; rfl
  | cons b rest ih =>
    intro short
    obtain ⟨bit,n⟩ := b
    have last : finalLive ((⟨bit,n⟩ : FrontStream.Block) :: rest).reverse =
        if bit then finalLive rest.reverse + n else if n = 0 then finalLive rest.reverse else 0 := by
      rw [List.reverse_cons,finalLive,List.foldl_append]
      rfl
    rw [last]
    have bits : blockBits ((⟨bit,n⟩ : FrontStream.Block) :: rest).reverse =
        List.replicate n bit ++ blockBits rest.reverse := by
      simp only [blockBits,List.reverse_reverse,List.flatMap_cons]
    have bound : (List.replicate n bit ++ blockBits rest.reverse).length ≤ 6 := by
      rwa [← bits,blockBits_length]
    have h : FrontStream.span rest.reverse ≤ 6 := by
      simp only [List.length_append,List.length_replicate,blockBits_length] at bound
      omega
    have step : (profile (blockBits ((⟨bit,n⟩ : FrontStream.Block) :: rest).reverse)
        (by rwa [blockBits_length])).2.val =
        (profile (List.replicate n bit ++ blockBits rest.reverse) bound).2.val := by
      simp only [profile,bits]
    rw [step]
    cases bit with
    | true =>
      simp only [if_true]
      rw [live_prefix,ih h]
    | false =>
      cases n with
      | zero => exact ih h
      | succ n => rfl

/-- A single auxiliary age above the span prevents truncation, so the
    existing semantic preservation theorem yields an exact suffix. -/
theorem form_suffix (input : Input) :
    finalLive (SegmentForm.ofBlocks input).blocks = finalLive input := by
  let v := 60 + FrontStream.span input
  let q := BlockProgram.prepare (t := v) (Compiled.prepare false (phaseOf v))
  have late : 60 ≤ v := by unfold v; omega
  have same : (fun code => q.advance late code (SegmentForm.ofBlocks input).blocks) =
      (fun code => q.advance late code input) := by
    funext code
    have h := SegmentForm.ofBlocks_runWith (q.guarded late) code input
    cases e : SegmentForm.ofBlocks input <;> rw [e] at h <;> exact h
  have suffix := congrArg (q.liveLength late) same
  rw [liveLength_advance,liveLength_advance] at suffix
  have a := finalLive_le input
  have b := finalLive_le (SegmentForm.ofBlocks input).blocks
  rw [SegmentForm.ofBlocks_span] at b
  unfold v at suffix
  omega

end CVLab.FrontSixth.History.ActionRank.Horizon

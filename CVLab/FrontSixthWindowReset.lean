import CVLab.FrontActionSaturated
import CVLab.FrontProfileRank

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (SegmentForm)
open FrontFifth.History.ShortTail
open FrontFifth.History.Segment (blockBits blockBits_length bitBlocks)

/-- At offset fifteen or greater the old interval cannot reach any
    early response. This cap is independent of the rule and the age. -/
theorem output_cap (shape : Profile) (a b : Nat) (eq : min 15 a = min 15 b) :
    output shape a = output shape b := by
  by_cases small : a < 15
  · rw [show a = b by omega]
  · simp only [output,dif_neg small,dif_neg (by omega : ¬ b < 15)]

/-- For an empty incoming history one offset formula covers all leading
    run lengths, including those too short to create a long history. -/
theorem reset_mixed (q : BlockProgram rule v) (late : 60 ≤ v) (leading : Nat)
    (tail : Input) (short : FrontStream.span tail ≤ 6) :
    let shape := profile (blockBits tail) (by rwa [blockBits_length])
    (SegmentForm.mixed leading tail).runWith (q.guarded late) (q.catalog.compress (.inr ⟨0,none⟩)) =
      .inr (q.catalog.index (output shape (2*v-1-leading))) := by
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  let shape := profile (blockBits tail) (by rwa [blockBits_length])
  have fits : shape.bits.length ≤ 6 := by
    rw [shape.bits_length]
    exact Nat.le_of_lt_succ shape.1.isLt
  refine (six_mixed_profile q late leading tail short blank).trans ?_
  by_cases wide : 7 ≤ leading
  · have zero : ((q.witness blank).suffix (by omega)).val = 0 := by
      exact (liveLength_advance q late []).trans (Nat.min_zero _)
    have step := six_wide_prefix_phase q late leading wide shape.bits fits blank
    dsimp only at step
    rw [shape.realized,zero,Nat.zero_add] at step
    exact step
  · have step := six_mixed_low_phase q late ⟨0,none⟩ leading (by omega) shape.bits fits
    rw [shape.realized] at step
    have eq : lowOutput ⟨0,none⟩ leading shape = output shape (2*v-1-leading) := by
      simp only [lowOutput,output,dif_neg (by omega : ¬ 2*v-1-leading < 15)]
    rw [eq] at step
    exact step

end CVLab.FrontSixth.History.ActionRank.Horizon

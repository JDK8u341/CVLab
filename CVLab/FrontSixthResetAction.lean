import CVLab.FrontSixthWindowReset

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History (SegmentForm)
open FrontFifth.History.ShortTail
open FrontFifth.History.Segment (blockBits blockBits_length)

private theorem join_live (q : BlockProgram rule v) (late : 60 ≤ v) (code : CompactCode rule v)
    (n leading : Nat) (tail : Input) :
    (SegmentForm.mixed leading tail).runWith (q.guarded late) (q.appendBlock late code true n) =
      (SegmentForm.mixed (n + leading) tail).runWith (q.guarded late) code := by
  change q.advance late
    (q.appendBlock late (q.appendBlock late (q.appendBlock late code true n) true leading) false 1)
    tail = _
  rw [q.appendBlock_merge]
  rfl

/-- An all-live left segment preserves the dependence on the incoming
    history. Its length is added to the leading run of the right segment. -/
theorem run_open (q : BlockProgram rule v) (late : 60 ≤ v) (left : Input)
    (live : finalLive left = FrontStream.span left) (leading : Nat) (tail : Input)
    (code : CompactCode rule v) :
    (SegmentForm.mixed leading tail).runWith (q.guarded late) (q.advance late code left) =
      (SegmentForm.mixed (finalLive left + leading) tail).runWith (q.guarded late) code := by
  rcases suffix_split left with ⟨_,shift⟩ | ⟨dead,_⟩
  · rw [shift q late code,join_live]
  · omega

/-- If at least seven cells follow the last dead cell of the left
    segment, only the two merged live lengths and the short tail profile
    can affect the mixed action. -/
theorem run_reset (q : BlockProgram rule v) (late : 60 ≤ v) (left : Input)
    (dead : finalLive left < FrontStream.span left) (leading : Nat) (tail : Input)
    (short : FrontStream.span tail ≤ 6)
    (wide : 7 ≤ finalLive left + leading + 1 + FrontStream.span tail)
    (code : CompactCode rule v) :
    let shape := profile (blockBits tail) (by rwa [blockBits_length])
    (SegmentForm.mixed leading tail).runWith (q.guarded late) (q.advance late code left) =
      .inr (q.catalog.index (output shape (2*v-1-(finalLive left + leading)))) := by
  rcases suffix_split left with ⟨live,_⟩ | ⟨_,reset⟩
  · omega
  obtain ⟨prior,last⟩ := reset q late code
  rw [last,join_live]
  let form := SegmentForm.mixed (finalLive left + leading) tail
  have size : 7 ≤ FrontStream.span form.blocks := by
    change 7 ≤ finalLive left + leading + (1 + FrontStream.span tail)
    omega
  have guard := (q.guarded late).advance_dead_guard prior (q.appendBlock late code false 7)
    form.blocks size
  change q.advance late (q.appendBlock late prior false 1) form.blocks =
    q.advance late (q.appendBlock late (q.appendBlock late code false 7) false 1) form.blocks at guard
  rw [q.appendBlock_merge,q.appendBlock_dead late code (by decide : 8 ≤ 7+1)] at guard
  exact guard.trans (reset_mixed q late _ tail short)

end CVLab.FrontSixth.History.ActionRank.Horizon

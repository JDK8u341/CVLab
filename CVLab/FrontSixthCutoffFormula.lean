import CVLab.FrontSixthRelativePowers
import CVLab.FrontSixthRightZero

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

open FrontFifth.History (SegmentForm)
open FrontFifth.History.Segment (bitBlocks blockBits blockBits_length)
open FrontFifth.History.ShortTail (profile)

/-- The distance from the first dead cell to the relative cut
    determines whether every incoming history is forgotten. -/
theorem rightZero_mixed (m : Nat) (tail : Input) :
    RightZero (compile (SegmentForm.mixed m tail).blocks) ↔ 7 ≤ FrontStream.span tail := by
  constructor
  · intro zero
    apply Nat.le_of_not_lt
    intro short
    let s := profile (blockBits tail) (by rw [blockBits_length]; omega)
    let f := Form.tip m s
    let w := m+1+s.1.val
    have ok : f.Valid w := rfl
    let a : Word := ⟨w,⟨number f,number_bound _ ok⟩,by rw [unpack_number _ ok]; exact ok⟩
    have form : a.form = f := unpack_number f ok
    have agree : compile (SegmentForm.mixed m tail).blocks = ordinal a := by
      rw [compile,exact]
      intro rule t q late code
      change (encode (SegmentForm.mixed m tail).blocks).apply q late code = a.apply q late code
      rw [apply_encode,Word.apply,form]
      exact six_mixed_profile q late m tail (by omega) code
    rw [agree,rightZero_ordinal,form] at zero
    exact zero True.intro
  · intro wide x
    rw [compile,← ordinal_restore x,append_ordinal,exact]
    intro rule t q late code
    let b := encode (SegmentForm.mixed m tail).blocks
    change ((restore x).append b).apply q late code = b.apply q late code
    rw [Word.apply_append]
    unfold b
    rw [apply_encode,apply_encode]
    exact SegmentForm.long_tail_constant (q.guarded late) m tail wide _ _

private theorem mixed_span (m : Nat) (tail : Input) :
    FrontStream.span (SegmentForm.mixed m tail).blocks = m+1+FrontStream.span tail :=
  (Nat.add_assoc _ _ _).symm

/-- In a positive power only the first dead cell of the first copy
    matters. All later copies lie entirely to its right. -/
theorem rightZero_copies (m : Nat) (tail : Input) (n : Nat) :
    RightZero (power (compile (SegmentForm.mixed m tail).blocks) (n+1)) ↔
      7 ≤ FrontStream.span tail + n*(m+1+FrontStream.span tail) := by
  let a := (SegmentForm.mixed m tail).blocks
  have split : copies a (n+1) = (SegmentForm.mixed m (tail ++ copies a n)).blocks := rfl
  rw [← compile_power,split,rightZero_mixed,span_append,copies_width]
  unfold a
  rw [mixed_span]

private theorem mixed_dead (m : Nat) (tail : Input) :
    finalLive (SegmentForm.mixed m tail).blocks < FrontStream.span (SegmentForm.mixed m tail).blocks := by
  rw [mixed_span]
  change finalLive tail < m+1+FrontStream.span tail
  have := finalLive_le tail
  omega

theorem firstStable_mixed (m : Nat) (tail : Input) :
    firstStable (compile (SegmentForm.mixed m tail).blocks) =
      extra (m+1+FrontStream.span tail) (FrontStream.span tail)+1 := by
  let a := (SegmentForm.mixed m tail).blocks
  let w := m+1+FrontStream.span tail
  have dead : finalLive a < FrontStream.span a := mixed_dead m tail
  have pos : 0 < w := by unfold w; omega
  have test (s : Nat) : firstStable (compile a) ≤ s+1 ↔ extra w (FrontStream.span tail) ≤ s :=
    (append_power_iff a dead _).symm.trans
      ((rightZero_copies m tail s).trans (extra_iff pos _ s).symm)
  have lower := (firstStable_le_extra a dead).1
  have before := (test (firstStable (compile a)-1)).mp (by omega)
  have after := (test _).mpr (Nat.le_refl _)
  change firstStable (compile a) = extra w (FrontStream.span tail)+1
  omega

theorem cutoff_segment (m : Nat) (tail : Input) :
    powerCutoff (compile (SegmentForm.mixed m tail).blocks) =
      some (extra (m+1+FrontStream.span tail) (FrontStream.span tail)+1) := by
  rw [cutoff_mixed _ (mixed_dead m tail),firstStable_mixed]

/-- A direct query on sparse input. The length of the tail after the
    first dead cell includes both live and dead cells. -/
def inputCutoff (a : Input) : Option Nat :=
  match SegmentForm.ofBlocks a with
  | .live n => if n = 0 then some 0 else none
  | .mixed m tail =>
    let h := FrontStream.span tail
    some (extra (m+1+h) h+1)

theorem inputCutoff_eq (a : Input) : inputCutoff a = powerCutoff (compile a) := by
  have agree : compile a = compile (SegmentForm.ofBlocks a).blocks := by
    rw [compile,compile,exact]
    intro rule t q late code
    change (encode a).apply q late code = (encode (SegmentForm.ofBlocks a).blocks).apply q late code
    rw [apply_encode,apply_encode]
    have run := SegmentForm.ofBlocks_runWith (q.guarded late) code a
    cases eq : SegmentForm.ofBlocks a <;> rw [eq] at run <;> exact run.symm
  rw [agree,inputCutoff]
  cases SegmentForm.ofBlocks a with
  | live n =>
    by_cases empty : n = 0
    · subst n; exact (cutoff_empty _ rfl).symm
    · have live : finalLive (SegmentForm.live n).blocks = FrontStream.span (SegmentForm.live n).blocks :=
        Nat.zero_add n
      have pos : 0 < FrontStream.span (SegmentForm.live n).blocks := by change 0 < n+0; omega
      simp only [if_neg empty,cutoff_live _ live pos]
  | mixed m tail => exact (cutoff_segment m tail).symm

/-- With a form already available, the query uses only its tag and
    integer fields. In a tip, the elapsed length is the first component
    of the profile, independently of the terminal live count. -/
def cutoffForm (w : Nat) : Form → Option Nat
  | .run n => if n = w then (if n = 0 then some 0 else none) else some 1
  | .tip _ s => some (extra w s.1.val+1)
  | .reset _ _ => some 1

private theorem replay_ordinal (a : Word) : compile a.replay = ordinal a := by
  rw [compile,exact]
  intro rule t q late code
  change (encode a.replay).apply q late code = a.apply q late code
  rw [apply_encode,Word.apply_replay]

theorem cutoff_closed (a : Word) (closed : ¬ Open.IsOpen a.width a.form) :
    powerCutoff (ordinal a) = some 1 := by
  have dead : finalLive a.replay < FrontStream.span a.replay := by
    rw [a.span,Word.replay,Form.replay_last]
    have ok : a.form.Valid a.width := a.valid
    generalize a.form = f at ok closed ⊢
    cases f with
    | run n =>
      simp only [Form.Valid,Open.IsOpen,Form.last] at ok closed ⊢
      omega
    | tip => exact False.elim (closed True.intro)
    | reset m s =>
      have := s.2.isLt
      simp only [Form.Valid,Form.last] at ok ⊢
      omega
  have zero := (rightZero_ordinal a).mpr closed
  have enough : firstStable (compile a.replay) ≤ 1 := by
    apply (append_power_iff _ dead _).mp
    rw [← compile_power,copies,copies,List.append_nil,replay_ordinal]
    exact zero
  rw [← replay_ordinal a,cutoff_mixed _ dead,Nat.le_antisymm enough (firstStable_le_extra _ dead).1]

theorem cutoffForm_eq (a : Word) : cutoffForm a.width a.form = powerCutoff (ordinal a) := by
  by_cases opened : Open.IsOpen a.width a.form
  · rw [← replay_ordinal a,Word.replay]
    have ok : a.form.Valid a.width := a.valid
    generalize a.form = f at ok opened ⊢
    cases f with
    | run n =>
      change n = a.width at opened
      have full : finalLive ((Form.run n).replay a.width) = FrontStream.span ((Form.run n).replay a.width) := by
        rw [Form.replay_last,Form.replay_span _ ok]
        exact opened
      simp only [cutoffForm,if_pos opened]
      by_cases empty : n = 0
      · rw [if_pos empty,cutoff_empty _ (by rw [Form.replay_span _ ok]; omega)]
      · rw [if_neg empty,cutoff_live _ full (by rw [Form.replay_span _ ok]; omega)]
    | tip m s =>
      change m+1+s.1.val = a.width at ok
      rw [cutoffForm,Form.replay,cutoff_segment,span_bits,s.bits_length,ok]
    | reset => contradiction
  · rw [cutoff_closed a opened]
    generalize a.form = f at opened ⊢
    cases f with
    | run => exact if_neg opened
    | tip => exact False.elim (opened True.intro)
    | reset => rfl

/-- Decode one ordinal to its shortest form and evaluate the formula.
    No power, product or repeated input is constructed. -/
def cutoffFast (x : Nat) : Option Nat :=
  let a := restore x
  cutoffForm a.width a.form

theorem cutoffFast_eq (x : Nat) : cutoffFast x = powerCutoff x := by
  rw [cutoffFast,cutoffForm_eq,ordinal_restore]

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Universal

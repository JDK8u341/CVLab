import CVLab.FrontSixthSegment

namespace CVLab.FrontFifth.History

open Segment

private def appendSuffix (state : FrontContinuation.State cap) (bit : Bool) (n : Nat) :
    FrontContinuation.State cap :=
  if n = 0 then state else if bit then FrontContinuation.jumpLive state n else 0

private theorem appendSuffix_fits {past : Int → Bool} {state : FrontContinuation.State cap}
    (fits : FrontContinuation.Fits past 0 state) (bit : Bool) (n : Nat) :
    FrontContinuation.Fits (afterSegment past (fun _ => bit) n) 0 (appendSuffix state bit n) := by
  by_cases zero : n = 0
  · subst n
    simp only [appendSuffix,if_pos rfl]
    intro width within
    have same (z : Int) (neg : z < 0) :
        afterSegment past (fun _ => bit) 0 z = past z := by simp [afterSegment,neg]
    exact ⟨fun h z lo hi => (same z hi).trans ((fits width within).mp h z lo hi),
      fun h => (fits width within).mpr (fun z lo hi => (same z hi).symm.trans (h z lo hi))⟩
  cases bit with
  | false =>
    simp only [appendSuffix,if_neg zero,Bool.false_eq_true,if_false]
    have dark : afterSegment past (fun _ => false) n (0-0-1) = false := by
      simp only [afterSegment,Int.sub_zero,Int.zero_sub,if_neg (by omega : ¬ (n : Int)+(-1) < 0)]
    have exact := FrontContinuation.fits_at_dead (cap := cap) (afterSegment past (fun _ => false) n)
      0 0 dark (fun z lo hi => False.elim (by omega))
    have stays : FrontContinuation.jumpLive (0 : FrontContinuation.State cap) 0 = 0 := by
      apply Fin.ext
      simp [FrontContinuation.jumpLive]
    simpa only [stays] using exact
  | true =>
    simp only [appendSuffix,if_neg zero,if_true]
    let row := FrontPair.join past (fun _ => true)
    have old : FrontContinuation.Fits row 0 state := by
      intro width within
      have samePast (z : Int) (neg : z < 0) : row z = past z := if_pos neg
      exact ⟨fun h z lo hi => (samePast z hi).trans ((fits width within).mp h z lo hi),
        fun h => (fits width within).mpr (fun z lo hi => (samePast z hi).symm.trans (h z lo hi))⟩
    have advanced := FrontContinuation.jumpLive_fits old n
      (fun z lo hi => by dsimp only [row,FrontPair.join]; rw [if_neg (by omega)])
    have translated (z : Int) : afterSegment past (fun _ => true) n z = row ((n : Int)+z) := rfl
    intro width within
    have reads := advanced width within
    exact ⟨fun h z lo hi => (translated z).trans (reads.mp h _ (by omega) (by omega)),
      fun h => reads.mpr (fun z lo hi => by
        have atCell := h (z-(n : Int)) (by omega) (by omega)
        rw [translated,show (n : Int)+(z-(n : Int)) = z by omega] at atCell
        exact atCell)⟩

private def advanceSuffix (state : FrontContinuation.State cap) (input : List FrontStream.Block) :
    FrontContinuation.State cap :=
  input.foldl (fun s block => appendSuffix s block.value block.length) state

private theorem advanceSuffix_fits {cap : Nat} {past : Int → Bool} {state : FrontContinuation.State cap}
    (fits : FrontContinuation.Fits past 0 state) (input : List FrontStream.Block) :
    FrontContinuation.Fits (advancePast past input) 0 (advanceSuffix state input) := by
  induction input generalizing past state with
  | nil => exact fits
  | cons block rest ih => exact ih (appendSuffix_fits fits block.value block.length)

private theorem appendLive_suffix (state : FrontContinuation.State cap) (n : Nat) :
    (appendSuffix state true n).val = min cap (state.val+n) := by
  by_cases zero : n = 0
  · subst n
    have bound := state.isLt
    rw [show appendSuffix state true 0 = state from rfl]
    omega
  · simp only [appendSuffix,if_neg zero,if_true,FrontContinuation.jumpLive]

/-- The final live suffix distinguishes all unsaturated all-live shifts
    from each other and from every action containing a dead cell. -/
theorem allLive_separated (machine : GuardedAdvance α) (t : Nat)
    (separates : ∀ (a b : Int → Bool) (s r : FrontContinuation.State (2*t)),
      FrontContinuation.Fits a 0 s → FrontContinuation.Fits b 0 r →
        machine.encode a = machine.encode b → s = r) :
    (∀ {m n : Fin (2*t)}, (∀ code, (SegmentForm.live m.val).runWith machine code =
      (SegmentForm.live n.val).runWith machine code) → m = n) ∧
    (∀ (n : Fin (2*t)) (value : α),
      ¬ (∀ code, (SegmentForm.live n.val).runWith machine code = value)) ∧
    (∀ (n : Fin (2*t)) (leading : Nat) (tail : List FrontStream.Block),
      ¬ (∀ code, (SegmentForm.live n.val).runWith machine code =
        (SegmentForm.mixed leading tail).runWith machine code)) := by
  let low : FrontContinuation.State (2*t) := 0
  let high : FrontContinuation.State (2*t) := ⟨2*t,by omega⟩
  let blank := canonical low.val
  let full := canonical high.val
  have blankFits : FrontContinuation.Fits blank 0 low := FrontPair.basicPast low
  have fullFits : FrontContinuation.Fits full 0 high := FrontPair.basicPast high
  have unequal (n : Fin (2*t)) :
      appendSuffix low true n.val ≠ appendSuffix high true n.val := by
    intro states
    have values := congrArg (fun s : FrontContinuation.State (2*t) => s.val) states
    dsimp only at values
    rw [appendLive_suffix,appendLive_suffix] at values
    have bn := n.isLt
    change min (2*t) (0+n.val) = min (2*t) (2*t+n.val) at values
    omega
  refine ⟨?_,?_,?_⟩
  · intro m n same
    have eq := same (machine.encode blank)
    change machine.appendBlock (machine.encode blank) true m.val =
      machine.appendBlock (machine.encode blank) true n.val at eq
    rw [machine.append_encode,machine.append_encode] at eq
    have states := separates _ _ _ _ (appendSuffix_fits blankFits true m.val)
      (appendSuffix_fits blankFits true n.val) eq
    have values := congrArg (fun s : FrontContinuation.State (2*t) => s.val) states
    dsimp only at values
    rw [appendLive_suffix,appendLive_suffix] at values
    have bm := m.isLt
    have bn := n.isLt
    change min (2*t) (0+m.val) = min (2*t) (0+n.val) at values
    exact Fin.ext (by omega)
  · intro n value same
    apply unequal n
    have eq := (same (machine.encode blank)).trans (same (machine.encode full)).symm
    change machine.appendBlock (machine.encode blank) true n.val =
      machine.appendBlock (machine.encode full) true n.val at eq
    rw [machine.append_encode,machine.append_encode] at eq
    exact separates _ _ _ _ (appendSuffix_fits blankFits true n.val) (appendSuffix_fits fullFits true n.val) eq
  · intro n lead tail same
    let input : List FrontStream.Block := ⟨true,lead⟩ :: ⟨false,1⟩ :: tail
    have counter (row : Int → Bool) (state : FrontContinuation.State (2*t))
        (fits : FrontContinuation.Fits row 0 state) :
        appendSuffix state true n.val = advanceSuffix 0 tail := by
      have eq := same (machine.encode row)
      change machine.appendBlock (machine.encode row) true n.val = machine.advance (machine.encode row) input at eq
      rw [machine.append_encode,machine.advance_encode] at eq
      exact separates _ _ _ _ (appendSuffix_fits fits true n.val) (advanceSuffix_fits fits input) eq
    exact unequal n ((counter blank low blankFits).trans (counter full high fullFits).symm)

theorem BlockProgram.allLive_separated (program : BlockProgram high t) (late : 28 ≤ t) :
    (∀ {m n : Fin (2*t)}, (∀ code, (SegmentForm.live m.val).run program late code =
      (SegmentForm.live n.val).run program late code) → m = n) ∧
    (∀ (n : Fin (2*t)) (value : CompactCode high t),
      ¬ (∀ code, (SegmentForm.live n.val).run program late code = value)) ∧
    (∀ (n : Fin (2*t)) (leading : Nat) (tail : List FrontStream.Block),
      ¬ (∀ code, (SegmentForm.live n.val).run program late code =
        (SegmentForm.mixed leading tail).run program late code)) := by
  apply FrontFifth.History.allLive_separated (fiveAdvance program late) t
  intro a b s r fitsA fitsB eq
  exact ((equivalent_iff high (by omega) fitsA fitsB).mp ((program.catalog.encode_eq_iff late a b).mp eq)).1

theorem BlockProgram.full_live_constant (program : BlockProgram high t)
    (late : 28 ≤ t) (n : Nat) (long : 2*t ≤ n) (code : CompactCode high t) :
    program.appendBlock late code true n = .inl ⟨2*t-7,by omega⟩ := by
  obtain ⟨i,eq,count⟩ := program.appendBlock_live late code (length := n) (by omega)
  rw [eq]
  apply congrArg Sum.inl
  apply Fin.ext
  change i.val = 2*t-7
  omega

end CVLab.FrontFifth.History

namespace CVLab.FrontSixth.History

open FrontFifth.History (SegmentForm)

theorem BlockProgram.allLive_separated (program : BlockProgram high t) (late : 60 ≤ t) :
    (∀ {m n : Fin (2*t)}, (∀ code, (SegmentForm.live m.val).runWith (program.guarded late) code =
      (SegmentForm.live n.val).runWith (program.guarded late) code) → m = n) ∧
    (∀ (n : Fin (2*t)) (value : CompactCode high t),
      ¬ (∀ code, (SegmentForm.live n.val).runWith (program.guarded late) code = value)) ∧
    (∀ (n : Fin (2*t)) (leading : Nat) (tail : List FrontStream.Block),
      ¬ (∀ code, (SegmentForm.live n.val).runWith (program.guarded late) code =
        (SegmentForm.mixed leading tail).runWith (program.guarded late) code)) := by
  apply FrontFifth.History.allLive_separated (program.guarded late) t
  intro a b s r fitsA fitsB eq
  exact ((equivalent_iff high late fitsA fitsB).mp ((program.catalog.encode_eq_iff late a b).mp eq)).1

theorem BlockProgram.full_live_constant (program : BlockProgram high t)
    (late : 60 ≤ t) (n : Nat) (long : 2*t ≤ n) (code : CompactCode high t) :
    program.appendBlock late code true n = .inl ⟨2*t-7,by omega⟩ := by
  obtain ⟨i,eq,count⟩ := program.appendBlock_live late code (length := n) (by omega)
  rw [eq]
  apply congrArg Sum.inl
  apply Fin.ext
  change i.val = 2*t-7
  omega

/-- Read the suffix after one application to the empty history. This
    recovers the length for all-live shifts up to saturation. -/
def BlockProgram.liveLength (program : BlockProgram high t) (late : 60 ≤ t)
    (f : CompactCode high t → CompactCode high t) : Nat :=
  let blank := program.catalog.compress (.inr ⟨0,none⟩)
  ((program.witness (f blank)).suffix (by omega)).val

theorem BlockProgram.liveLength_capped (program : BlockProgram high t) (late : 60 ≤ t) (n : Nat) :
    program.liveLength late (fun code => program.appendBlock late code true n) = min (2*t) n := by
  let raw : Code t := .inr ⟨0,none⟩
  let blank := program.catalog.compress raw
  let out := program.appendBlock late blank true n
  have input : program.catalog.encode (raw.representative t) = blank := by
    rw [← program.encode_witness late blank,program.catalog.encode_eq_iff late]
    intro future offset
    rw [← representative_exact high late,← program.catalog.exact late,
      program.encode_witness late,program.catalog.decode_compress]
  have seen := (program.encode_witness late out).trans
    ((congrArg (fun code => program.appendBlock late code true n) input.symm).trans
      (program.appendBlock_encode late (raw.representative t) true n))
  have same := (program.catalog.encode_eq_iff late _ _).mp seen
  have states := ((equivalent_iff high late ((program.witness out).representative_fits (by omega))
    (FrontFifth.History.appendSuffix_fits (raw.representative_fits (by omega)) true n)).mp same).1
  change ((program.witness out).suffix (by omega)).val = _
  rw [states,FrontFifth.History.appendLive_suffix]
  change min (2*t) (0+n) = _
  rw [Nat.zero_add]

theorem BlockProgram.liveLength_exact (program : BlockProgram high t) (late : 60 ≤ t) (n : Fin (2*t)) :
    program.liveLength late (fun code => program.appendBlock late code true n.val) = n.val := by
  rw [program.liveLength_capped late,Nat.min_eq_right (Nat.le_of_lt n.isLt)]

end CVLab.FrontSixth.History

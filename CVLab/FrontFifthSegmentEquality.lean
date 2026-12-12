import CVLab.FrontFifthSegment

namespace CVLab.FrontFifth.History

open Segment

/-- Numbered histories have a long branch indexed by the live suffix length. -/
abbrev OrdinalCode (shortCount t : Nat) := Sum (Fin (2*t-6)) (Fin shortCount)

/-- How numbered histories interpret the common raw endpoint codes. -/
structure OrdinalAdvance (shortCount t : Nat) where
  late : 28 ≤ t
  machine : GuardedAdvance (OrdinalCode shortCount t)
  compress : Code t → OrdinalCode shortCount t
  compress_long : ∀ i, compress (.inl i) = .inl i
  append_long : ∀ i bit length, 0 < length →
    machine.appendBlock (.inl i) bit length = compress (Code.appendBlock (.inl i) (by omega) bit length)
  append_short_live : ∀ (i : Fin shortCount) length, 7 ≤ length →
    ∃ j : Fin (2*t-6), machine.appendBlock (.inr i) true length = .inl j ∧ j.val < length

def fiveOrdinal (program : BlockProgram high t) (late : 28 ≤ t) :
    OrdinalAdvance (6+correction high (phaseOf t)) t where
  late := late
  machine := fiveAdvance program late
  compress := program.catalog.compress
  compress_long := fun _ => rfl
  append_long := by
    intro i bit length positive
    change program.appendBlock late (.inl i) bit length = _
    rw [BlockProgram.appendBlock,if_neg (by omega)]
    rfl

  append_short_live := by
    intro i length wide
    obtain ⟨j,result,count⟩ := program.appendBlock_live late (.inr i) wide
    have short : ((program.witness (.inr i)).suffix (by omega)).val < 7 := by
      change ((program.witnesses[i.val]).suffix (by omega)).val < 7
      rw [program.witness_exact i]
      simp only [Compiled.expand,Code.suffix]
      exact Fin.isLt _
    exact ⟨j,result,by omega⟩

/-- The first dead bit separates the initial live block from the remaining
    input. Zero-length blocks have no effect. -/
inductive SegmentForm
  | live (length : Nat)
  | mixed (leading : Nat) (tail : List FrontStream.Block)

namespace SegmentForm

private def fromBlocks : Nat → List FrontStream.Block → SegmentForm
  | leading, [] => .live leading
  | leading, block :: tail =>
    if block.value then fromBlocks (leading+block.length) tail else
    match block.length with
    | 0 => fromBlocks leading tail
    | n+1 => .mixed leading (⟨false,n⟩ :: tail)

def ofSummary (p : Summary) : SegmentForm := fromBlocks 0 p.blocks

def runWith (machine : GuardedAdvance α) (code : α) : SegmentForm → α
  | .live length => machine.appendBlock code true length
  | .mixed leading tail =>
    let shifted := machine.appendBlock code true leading
    machine.advance (machine.appendBlock shifted false 1) tail

def run (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (form : SegmentForm) : CompactCode high t :=
  form.runWith (fiveAdvance program late) code

def blocks : SegmentForm → List FrontStream.Block
  | .live length => [⟨true,length⟩]
  | .mixed leading tail => ⟨true,leading⟩ :: ⟨false,1⟩ :: tail

theorem long_tail_constant (machine : GuardedAdvance α) (leading : Nat)
    (tail : List FrontStream.Block) (wide : 7 ≤ FrontStream.span tail) (a b : α) :
    (SegmentForm.mixed leading tail).runWith machine a = (SegmentForm.mixed leading tail).runWith machine b :=
  machine.advance_dead_guard _ _ tail wide

theorem run_blocks (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (form : SegmentForm) :
    form.run program late code = program.advance late code form.blocks := by
  cases form <;> rfl

private theorem fromBlocks_exact (machine : GuardedAdvance α)
    (code : α) (leading : Nat) (input : List FrontStream.Block) :
    (fromBlocks leading input).runWith machine code =
      machine.advance (machine.appendBlock code true leading) input := by
  induction input generalizing leading with
  | nil => rfl
  | cons block tail ih =>
    obtain ⟨value,length⟩ := block
    cases value
    · cases length with
      | zero => simpa only [fromBlocks,Bool.false_eq_true,if_false,GuardedAdvance.advance,
          List.foldl_cons,machine.zero] using ih leading
      | succ n =>
        simp only [fromBlocks,Bool.false_eq_true,if_false,runWith,GuardedAdvance.advance,List.foldl_cons]
        rw [machine.merge,Nat.add_comm 1 n]
    · simp only [fromBlocks,if_true,ih,GuardedAdvance.advance,List.foldl_cons,machine.merge]

/-- Classify a sparse word by its first dead cell. -/
def ofBlocks (input : List FrontStream.Block) : SegmentForm := fromBlocks 0 input

private theorem fromBlocks_span (leading : Nat) (input : List FrontStream.Block) :
    FrontStream.span (fromBlocks leading input).blocks = leading + FrontStream.span input := by
  induction input generalizing leading with
  | nil => rfl
  | cons block tail ih =>
    obtain ⟨value,length⟩ := block
    cases value
    · cases length with
      | zero => simpa [fromBlocks,FrontStream.span] using ih leading
      | succ n =>
        simp only [fromBlocks,Bool.false_eq_true,if_false,blocks,FrontStream.span,List.map_cons,List.sum_cons]
        omega
    · simp only [fromBlocks,if_true,ih]
      simp only [FrontStream.span,List.map_cons,List.sum_cons,Nat.add_assoc]

/-- Separating the first dead cell preserves the full physical length,
    including leading live runs split across several input blocks. -/
theorem ofBlocks_span (input : List FrontStream.Block) :
    FrontStream.span (ofBlocks input).blocks = FrontStream.span input := by
  rw [ofBlocks,fromBlocks_span,Nat.zero_add]

theorem ofBlocks_runWith (machine : GuardedAdvance α) (code : α) (input : List FrontStream.Block) :
    (ofBlocks input).runWith machine code = machine.advance code input := by
  rw [ofBlocks,fromBlocks_exact,machine.zero]

theorem ofSummary_runWith (machine : GuardedAdvance α) (code : α) (p : Summary) :
    (ofSummary p).runWith machine code = machine.applySummary p code := by
  rw [ofSummary,fromBlocks_exact,machine.zero]
  rfl

theorem ofSummary_exact (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (p : Summary) :
    (ofSummary p).run program late code = p.applyTo program late code :=
  ofSummary_runWith (fiveAdvance program late) code p

private abbrev Long (t : Nat) := Fin (2*t-6)

private def lowest (late : 28 ≤ t) : Long t := ⟨0,by omega⟩

private def highest (late : 28 ≤ t) : Long t := ⟨2*t-7,by omega⟩

def center (t leading : Nat) : Nat := 2*t-8-leading

private def mark (late : 28 ≤ t) (leading distance : Nat) : Long t :=
  ⟨center t leading-distance,by unfold center; omega⟩

private def longProbes (late : 28 ≤ t) : SegmentForm → List (Long t)
  | .live _ => [lowest late,highest late]
  | .mixed leading _ =>
    lowest late :: highest late :: (List.finRange 16).map (fun i => mark late leading i.val)

private theorem low_mem (late : 28 ≤ t) (form : SegmentForm) : lowest late ∈ form.longProbes late := by
  cases form <;> simp [longProbes]

private theorem high_mem (late : 28 ≤ t) (form : SegmentForm) : highest late ∈ form.longProbes late := by
  cases form <;> simp [longProbes]

private theorem mark_mem (late : 28 ≤ t) (leading : Nat) (tail : List FrontStream.Block) (delta : Fin 16) :
    mark late leading delta.val ∈ (SegmentForm.mixed leading tail).longProbes late :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨delta,CVLab.mem_finRange delta,rfl⟩))

theorem live_longWith (ordinal : OrdinalAdvance shortCount t)
    (i : Long t) (length : Nat) :
    (SegmentForm.live length).runWith ordinal.machine (.inl i) = .inl (longIndex i length) := by
  change ordinal.machine.appendBlock (.inl i) true length = _
  by_cases zero : length = 0
  · subst length
    rw [ordinal.machine.zero]
    apply congrArg Sum.inl
    apply Fin.ext
    have bound := i.isLt
    simp only [longIndex]
    omega
  · rw [ordinal.append_long i true length (by omega),Code.appendLive_long,ordinal.compress_long]

theorem live_long (program : BlockProgram high t) (late : 28 ≤ t)
    (i : Long t) (length : Nat) :
    (SegmentForm.live length).run program late (.inl i) = .inl (longIndex i length) :=
  live_longWith (fiveOrdinal program late) i length

theorem mixed_longWith (ordinal : OrdinalAdvance shortCount t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block) :
    (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) =
      ordinal.machine.advance (ordinal.compress (firstDeadCode t (center t leading-i.val))) tail := by
  change ordinal.machine.advance
    (ordinal.machine.appendBlock ((SegmentForm.live leading).runWith ordinal.machine (.inl i)) false 1) tail = _
  rw [live_longWith ordinal,ordinal.append_long _ false 1 (by decide),Code.appendDead_long]
  have offset : 2*t-8-(longIndex i leading).val = center t leading-i.val := by
    simp only [longIndex,center]
    have index := i.isLt
    omega
  rw [offset]

private theorem mixed_long (program : BlockProgram high t) (late : 28 ≤ t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block) :
    (SegmentForm.mixed leading tail).run program late (.inl i) =
      program.advance late (program.catalog.compress (firstDeadCode t (center t leading-i.val))) tail :=
  mixed_longWith (fiveOrdinal program late) i leading tail

theorem mixed_lowWith (ordinal : OrdinalAdvance shortCount t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block) (low : 15 ≤ center t leading-i.val) :
    (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) =
      ordinal.machine.advance (ordinal.compress (.inr ⟨0,none⟩)) tail := by
  rw [mixed_longWith]
  simp only [firstDeadCode,dif_neg (Nat.not_lt.mpr low)]

theorem mixed_highWith (ordinal : OrdinalAdvance shortCount t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block) (enough : center t leading ≤ i.val) :
    (SegmentForm.mixed leading tail).runWith ordinal.machine (.inl i) =
      ordinal.machine.advance (ordinal.compress (firstDeadCode t 0)) tail := by
  rw [mixed_longWith,Nat.sub_eq_zero_of_le enough]

theorem mixed_shortWith (ordinal : OrdinalAdvance shortCount t)
    (i : Fin shortCount) (leading : Nat) (tail : List FrontStream.Block)
    (large : 7 ≤ leading) (small : leading ≤ 2*t-22) :
    (SegmentForm.mixed leading tail).runWith ordinal.machine (.inr i) =
      ordinal.machine.advance (ordinal.compress (.inr ⟨0,none⟩)) tail := by
  obtain ⟨j,shifted,short⟩ := ordinal.append_short_live i leading large
  change ordinal.machine.advance (ordinal.machine.appendBlock
    (ordinal.machine.appendBlock (.inr i) true leading) false 1) tail = _
  rw [shifted,ordinal.append_long j false 1 (by decide),Code.appendDead_long]
  simp only [firstDeadCode,dif_neg (by omega : ¬ 2*t-8-j.val < 15)]

theorem mixed_low (program : BlockProgram high t) (late : 28 ≤ t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block)
    (low : 15 ≤ center t leading-i.val) :
    (SegmentForm.mixed leading tail).run program late (.inl i) =
      program.advance late (program.catalog.compress (.inr ⟨0,none⟩)) tail :=
  mixed_lowWith (fiveOrdinal program late) i leading tail low

theorem mixed_high (program : BlockProgram high t) (late : 28 ≤ t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block)
    (highEnough : center t leading ≤ i.val) :
    (SegmentForm.mixed leading tail).run program late (.inl i) =
      program.advance late (program.catalog.compress (firstDeadCode t 0)) tail :=
  mixed_highWith (fiveOrdinal program late) i leading tail highEnough

private structure StableRange (late : 28 ≤ t) (form : SegmentForm)
    (apply : Long t → α) (i : Long t) where
  lo : Long t
  hi : Long t
  lo_le : lo.val ≤ i.val
  le_hi : i.val ≤ hi.val
  lo_mem : lo ∈ form.longProbes late
  hi_mem : hi ∈ form.longProbes late
  stable : ∀ j : Long t, lo.val ≤ j.val → j.val ≤ hi.val → apply j = apply i

private def mixedRange (program : BlockProgram high t) (late : 28 ≤ t)
    (i : Long t) (leading : Nat) (tail : List FrontStream.Block) :
    StableRange late (.mixed leading tail) (fun j => (SegmentForm.mixed leading tail).run program late (.inl j)) i := by
  let m := center t leading
  have index := i.isLt
  have cap : m ≤ 2*t-7 := by dsimp [m,center]; omega
  by_cases low : 15 ≤ m-i.val
  · refine ⟨lowest late,mark late leading 15,Nat.zero_le _,?_,low_mem ..,
      mark_mem late leading tail ⟨15,by decide⟩,?_⟩
    · change i.val ≤ m-15
      omega
    · intro j _ upper
      change j.val ≤ m-15 at upper
      rw [mixed_low program late j leading tail (by omega),mixed_low program late i leading tail low]
  · by_cases right : m ≤ i.val
    · refine ⟨mark late leading 0,highest late,?_,?_,mark_mem late leading tail ⟨0,by decide⟩,
        high_mem ..,?_⟩
      · simpa only [mark,Nat.sub_zero] using right
      · change i.val ≤ 2*t-7
        omega
      · intro j lower _
        change m-0 ≤ j.val at lower
        rw [mixed_high program late j leading tail (by omega),mixed_high program late i leading tail right]
    · let delta : Fin 16 := ⟨m-i.val,by omega⟩
      have atMark : i = mark late leading delta.val := by
        apply Fin.ext
        change i.val = m-(m-i.val)
        omega
      have mem : i ∈ (SegmentForm.mixed leading tail).longProbes late := by
        rw [atMark]
        exact mark_mem late leading tail delta
      refine ⟨i,i,Nat.le_refl _,Nat.le_refl _,mem,mem,fun j lo hi => ?_⟩
      rw [show j = i from Fin.ext (by omega)]

private theorem mixed_live_probes (program : BlockProgram high t) (late : 28 ≤ t)
    (leading length : Nat) (tail : List FrontStream.Block) (i : Long t)
    (same : ∀ j ∈ (SegmentForm.mixed leading tail).longProbes late,
      (SegmentForm.mixed leading tail).run program late (.inl j) =
        (SegmentForm.live length).run program late (.inl j)) :
    (SegmentForm.mixed leading tail).run program late (.inl i) =
      (SegmentForm.live length).run program late (.inl i) := by
  let range := mixedRange program late i leading tail
  have lo := range.stable range.lo (Nat.le_refl _) (Nat.le_trans range.lo_le range.le_hi)
  have hi := range.stable range.hi (Nat.le_trans range.lo_le range.le_hi) (Nat.le_refl _)
  have liveSame := (same _ range.lo_mem).symm.trans (lo.trans (hi.symm.trans (same _ range.hi_mem)))
  rw [live_long,live_long] at liveSame
  have values := congrArg (fun j : Long t => j.val) (Sum.inl.inj liveSame)
  change min (2*t-7) (range.lo.val+length) = min (2*t-7) (range.hi.val+length) at values
  have middle : longIndex range.lo length = longIndex i length := by
    apply Fin.ext
    change min (2*t-7) (range.lo.val+length) = min (2*t-7) (i.val+length)
    have lower := range.lo_le
    have upper := range.le_hi
    omega
  exact lo.symm.trans ((same _ range.lo_mem).trans
    (by rw [live_long,live_long,middle]))

private theorem compare_long (program : BlockProgram high t) (late : 28 ≤ t)
    (a b : SegmentForm) (i : Long t)
    (same : ∀ j ∈ a.longProbes late ++ b.longProbes late, a.run program late (.inl j) = b.run program late (.inl j)) :
    a.run program late (.inl i) = b.run program late (.inl i) := by
  have left j (mem : j ∈ a.longProbes late) := same j (List.mem_append_left _ mem)
  have right j (mem : j ∈ b.longProbes late) := same j (List.mem_append_right _ mem)
  cases a with
  | live n =>
    cases b with
    | live m =>
      have bottom := left _ (low_mem late (.live n))
      rw [live_long,live_long] at bottom
      have data := congrArg (fun j : Long t => j.val) (Sum.inl.inj bottom)
      change min (2*t-7) (0+n) = min (2*t-7) (0+m) at data
      rw [live_long,live_long]
      apply congrArg Sum.inl
      apply Fin.ext
      change min (2*t-7) (i.val+n) = min (2*t-7) (i.val+m)
      omega
    | mixed leading tail =>
      exact (mixed_live_probes program late leading n tail i
        (fun j mem => (right j mem).symm)).symm
  | mixed leading tail =>
    cases b with
    | live m => exact mixed_live_probes program late leading m tail i left
    | mixed other rest =>
      let ra := mixedRange program late i leading tail
      let rb := mixedRange program late i other rest
      by_cases lower : ra.lo.val ≤ rb.lo.val
      · exact (ra.stable rb.lo lower (Nat.le_trans rb.lo_le ra.le_hi)).symm.trans
          ((right _ rb.lo_mem).trans (rb.stable rb.lo (Nat.le_refl _) (Nat.le_trans rb.lo_le rb.le_hi)))
      · exact (ra.stable ra.lo (Nat.le_refl _) (Nat.le_trans ra.lo_le ra.le_hi)).symm.trans
          ((left _ ra.lo_mem).trans (rb.stable ra.lo (by omega) (Nat.le_trans ra.lo_le rb.le_hi)))

def probes (high : Bool) (late : 28 ≤ t) (a b : SegmentForm) : List (CompactCode high t) :=
  ((a.longProbes late ++ b.longProbes late).map Sum.inl) ++
    ((List.finRange (6+correction high (phaseOf t))).map Sum.inr)

theorem probes_length (high : Bool) (late : 28 ≤ t) (a b : SegmentForm) :
    (probes high late a b).length ≤ 36+(6+correction high (phaseOf t)) := by
  cases a <;> cases b <;> simp [probes,longProbes] <;> omega

private theorem correction_le (high : Bool) (phase : Fin 4) : correction high phase ≤ 56 := by
  have bound := phase.isLt
  have cases : phase.val = 0 ∨ phase.val = 1 ∨ phase.val = 2 ∨ phase.val = 3 := by omega
  rcases cases with h | h | h | h
  · rw [show phase = 0 from Fin.ext h]
    cases high <;> decide
  · rw [show phase = 1 from Fin.ext h]
    cases high <;> decide
  · rw [show phase = 2 from Fin.ext h]
    cases high <;> decide
  · rw [show phase = 3 from Fin.ext h]
    cases high <;> decide

theorem probes_le_98 (high : Bool) (late : 28 ≤ t) (a b : SegmentForm) :
    (probes high late a b).length ≤ 98 := by
  have bound := probes_length high late a b
  have correctionBound := correction_le high (phaseOf t)
  omega

theorem eq_iff_probes (program : BlockProgram high t) (late : 28 ≤ t) (a b : SegmentForm) :
    (∀ code, a.run program late code = b.run program late code) ↔
      ∀ code ∈ probes high late a b, a.run program late code = b.run program late code := by
  constructor
  · exact fun eq code _ => eq code
  · intro eq code
    cases code with
    | inl i =>
      apply compare_long program late a b i
      intro j mem
      exact eq _ (List.mem_append_left _ (List.mem_map.mpr ⟨j,mem,rfl⟩))
    | inr j =>
      exact eq _ (List.mem_append_right _ (List.mem_map.mpr ⟨j,CVLab.mem_finRange j,rfl⟩))

/-- Produce a distinguishing code, or certify that the two segments act
    equally on every legal code. The probe count is independent of age. -/
def difference (program : BlockProgram high t) (late : 28 ≤ t) (a b : Summary) :
    Option (CompactCode high t) :=
  let left := a.prepareAction program late
  let right := b.prepareAction program late
  (probes high late (ofSummary a) (ofSummary b)).find? fun code =>
    decide (left.run program late code ≠ right.run program late code)

private theorem difference_exact (program : BlockProgram high t) (late : 28 ≤ t) (a b : Summary) :
    difference program late a b =
      (probes high late (ofSummary a) (ofSummary b)).find? (fun code =>
        decide (a.applyTo program late code ≠ b.applyTo program late code)) := by
  simp only [difference,prepareAction_exact]

theorem difference_none_iff (program : BlockProgram high t) (late : 28 ≤ t) (a b : Summary) :
    difference program late a b = none ↔ ∀ code, a.applyTo program late code = b.applyTo program late code := by
  rw [difference_exact,List.find?_eq_none]
  simp only [decide_eq_true_eq,Decidable.not_not]
  simpa only [ofSummary_exact] using (eq_iff_probes program late (ofSummary a) (ofSummary b)).symm

theorem difference_some (program : BlockProgram high t) (late : 28 ≤ t) (a b : Summary) (code)
    (found : difference program late a b = some code) :
    a.applyTo program late code ≠ b.applyTo program late code := by
  rw [difference_exact] at found
  exact of_decide_eq_true
    (List.find?_some (p := fun c => decide (a.applyTo program late c ≠ b.applyTo program late c)) found)

theorem difference_compile_none_iff (program : BlockProgram high t) (late : 28 ≤ t)
    (a b : List FrontStream.Block) :
    difference program late (compile a) (compile b) = none ↔
      ∀ code, program.advance late code a = program.advance late code b := by
  simp only [difference_none_iff,applyTo_compile]

theorem difference_compile_some_physical (program : BlockProgram high t) (late : 28 ≤ t)
    (a b : List FrontStream.Block) (code : CompactCode high t)
    (found : difference program late (compile a) (compile b) = some code) :
    ¬ Equivalent high t (advancePast ((program.witness code).representative t) a)
      (advancePast ((program.witness code).representative t) b) := by
  intro equivalent
  have different := difference_some program late _ _ code found
  rw [applyTo_compile,applyTo_compile] at different
  exact different ((program.advance_eq_iff late code a b).mpr equivalent)

/-- Equivalent segments may be substituted between any shared prefix and suffix. -/
theorem difference_context (program : BlockProgram high t) (late : 28 ≤ t)
    (a b before after : Summary) (equal : difference program late a b = none) :
    difference program late (append 8 (append 8 before a) after) (append 8 (append 8 before b) after) = none := by
  apply (difference_none_iff program late _ _).mpr
  intro code
  simp only [applyTo_append,(difference_none_iff program late a b).mp equal]

private theorem mixed_short_low (program : BlockProgram high t) (late : 28 ≤ t)
    (s : Fin (6+correction high (phaseOf t))) (leading : Nat)
    (large : 7 ≤ leading) (small : leading ≤ 2*t-22) :
    (SegmentForm.mixed leading []).run program late (.inr s) =
      program.catalog.compress (.inr ⟨0,none⟩) :=
  mixed_shortWith (fiveOrdinal program late) s leading [] large small

private def pairLeft (leading : Nat) : SegmentForm := .mixed leading []

private def pairRight (leading : Nat) : SegmentForm := .mixed (leading+1) []

private theorem pair_short_agrees (program : BlockProgram high t) (late : 28 ≤ t)
    (s : Fin (6+correction high (phaseOf t))) (leading : Nat)
    (large : 7 ≤ leading) (small : leading ≤ 2*t-23) :
    (pairLeft leading).run program late (.inr s) = (pairRight leading).run program late (.inr s) := by
  unfold pairLeft pairRight
  rw [mixed_short_low program late s leading large (by omega),
    mixed_short_low program late s (leading+1) (by omega) (by omega)]

private theorem pair_diff_in_band (program : BlockProgram high t) (late : 28 ≤ t)
    (i : Long t) (leading : Nat)
    (different : (pairLeft leading).run program late (.inl i) ≠ (pairRight leading).run program late (.inl i)) :
    (center t leading)-15 ≤ i.val ∧ i.val < center t leading := by
  apply Classical.byContradiction
  intro contrary
  apply different
  unfold pairLeft pairRight
  have rightCenter : center t (leading+1) = center t leading-1 := by unfold center; omega
  by_cases before : i.val < center t leading-15
  · rw [mixed_low program late i leading [] (by omega),mixed_low program late i (leading+1) [] (by omega)]
  · rw [mixed_high program late i leading [] (by omega),mixed_high program late i (leading+1) [] (by omega)]

private theorem pair_probe_in_band (program : BlockProgram high t) (late : 28 ≤ t)
    (code : CompactCode high t) (leading : Nat) (large : 7 ≤ leading) (small : leading ≤ 2*t-23)
    (different : (pairLeft leading).run program late code ≠ (pairRight leading).run program late code) :
    ∃ i : Long t, code = .inl i ∧ center t leading-15 ≤ i.val ∧ i.val < center t leading := by
  cases code with
  | inl i => exact ⟨i,rfl,pair_diff_in_band program late i leading different⟩
  | inr s => exact False.elim (different (pair_short_agrees program late s leading large small))

private theorem pair_distinct (k : Nat) (late : 28 ≤ 4*k+27)
    (program : BlockProgram false (4*k+27)) (leading : Nat) (small : leading ≤ 2*(4*k+27)-23) :
    ∃ code, (pairLeft leading).run program late code ≠ (pairRight leading).run program late code := by
  let t := 4*k+27
  let i := mark late leading 15
  refine ⟨.inl i,?_⟩
  unfold pairLeft pairRight
  rw [mixed_long,mixed_long]
  have leftOff : center t leading-i.val = 15 := by dsimp [i,mark,center,t]; omega
  have rightOff : center t (leading+1)-i.val = 14 := by dsimp [i,mark,center,t]; omega
  change program.catalog.compress (firstDeadCode t (center t leading-i.val)) ≠
    program.catalog.compress (firstDeadCode t (center t (leading+1)-i.val))
  rw [leftOff,rightOff]
  intro same
  have exactRead (offset : Nat) :=
    program.catalog.decode_compress late (firstDeadCode t offset) blankFuture 6
  have read := (exactRead 15).symm.trans
    ((congrArg (fun code => program.catalog.decode code blankFuture 6) same).trans (exactRead 14))
  exact firstDeadCode_cutoff_distinct k (congrArg Prod.snd read.symm)

private def leadingAt (j : Nat) : Nat := 7+15*j

/-- A fixed collection of probes for all pairs requires linearly many
    entries in these Life ages. The proof uses disjoint bands of long
    suffixes and excludes all short suffixes from these witnesses. -/
theorem fixed_probes_lower (k : Nat) (late : 28 ≤ 4*k+27)
    (program : BlockProgram false (4*k+27)) (fixed : List (CompactCode false (4*k+27)))
    (complete : ∀ a b : SegmentForm,
      (∀ code ∈ fixed, a.run program late code = b.run program late code) →
      ∀ code, a.run program late code = b.run program late code) :
    (8*k+24)/15+1 ≤ fixed.length := by
  classical
  let count := (8*k+24)/15+1
  let t := 4*k+27
  have small (j : Fin count) : leadingAt j.val ≤ 2*t-23 := by
    have bound := j.isLt
    dsimp [count] at bound
    dsimp [leadingAt,t]
    omega
  have witness (j : Fin count) : ∃ i : Fin fixed.length,
      (pairLeft (leadingAt j.val)).run program late fixed[i.val] ≠
        (pairRight (leadingAt j.val)).run program late fixed[i.val] := by
    have distinct := pair_distinct k late program (leadingAt j.val) (small j)
    apply Classical.byContradiction
    intro none
    obtain ⟨code,different⟩ := distinct
    apply different
    apply complete
    intro test used
    obtain ⟨idx,within,rfl⟩ := List.mem_iff_getElem.mp used
    exact Classical.byContradiction (fun ne => none ⟨⟨idx,within⟩,ne⟩)
  let position (j : Fin count) := Classical.choose (witness j)
  let observed (j : Fin count) : CompactCode false t := fixed[(position j).val]
  have inBand (j : Fin count) :
      ∃ i : Long t, observed j = .inl i ∧ center t (leadingAt j.val)-15 ≤ i.val ∧
        i.val < center t (leadingAt j.val) := by
    exact pair_probe_in_band program late (observed j) _ (by simp [leadingAt]) (small j)
      (Classical.choose_spec (witness j))
  have injective (a b : Fin count) (eq : position a = position b) : a = b := by
    obtain ⟨i,atA,lo,hi⟩ := inBand a
    obtain ⟨j,atB,lo',hi'⟩ := inBand b
    have same : observed a = observed b :=
      congrArg (fun index : Fin fixed.length => fixed[index.val]) eq
    have indices : i = j := Sum.inl.inj (atA.symm.trans (same.trans atB))
    subst j
    have aRange := small a
    have bRange := small b
    apply Fin.ext
    dsimp [center,leadingAt,t] at lo hi lo' hi' aRange bRange
    omega
  have nodup : ((List.finRange count).map position).Nodup := by
    exact List.pairwise_map.mpr ((CVLab.finRange_distinct _).imp fun apart same => apart (injective _ _ same))
  have bound := CVLab.nodup_length_of_subset _ (List.finRange fixed.length) nodup (fun i _ => CVLab.mem_finRange i)
  simpa only [List.length_map,List.length_finRange,count] using bound

theorem fixed_input_probes_lower (k : Nat) (late : 28 ≤ 4*k+27)
    (program : BlockProgram false (4*k+27)) (fixed : List (CompactCode false (4*k+27)))
    (complete : ∀ a b : List FrontStream.Block,
      (∀ code ∈ fixed, program.advance late code a = program.advance late code b) →
      ∀ code, program.advance late code a = program.advance late code b) :
    (8*k+24)/15+1 ≤ fixed.length := by
  apply fixed_probes_lower k late program fixed
  intro a b same code
  simp only [run_blocks] at same ⊢
  exact complete a.blocks b.blocks same code

end SegmentForm

end CVLab.FrontFifth.History

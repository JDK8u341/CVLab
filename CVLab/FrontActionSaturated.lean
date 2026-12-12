import CVLab.FrontSixthActionCodec

namespace CVLab.FrontSixth.History.ActionRank

open FrontFifth.History (fits_dead_then_live)

/-- Length of the terminal run. A zero-width dead block is invisible. -/
def finalLive (input : Input) : Nat :=
  input.foldl (fun n block => if block.value then n+block.length
    else if block.length = 0 then n else 0) 0

private theorem finalLive_snoc (input : Input) (bit : Bool) (len : Nat) :
    finalLive (input ++ [⟨bit,len⟩]) =
      if bit then finalLive input+len else if len = 0 then finalLive input else 0 := by
  rw [finalLive,List.foldl_append]
  rfl

private theorem span_snoc (input : Input) (bit : Bool) (len : Nat) :
    FrontStream.span (input ++ [⟨bit,len⟩]) = FrontStream.span input + len := by
  induction input with
  | nil => simp [FrontStream.span]
  | cons a tail ih =>
    simp only [FrontStream.span,List.map_cons,List.cons_append,List.sum_cons] at ih ⊢
    rw [ih,Nat.add_assoc]

private theorem suffix_split (input : Input) :
    (finalLive input = FrontStream.span input ∧
      ∀ {high t} (program : BlockProgram high t) (late : 60 ≤ t) code,
        program.advance late code input = program.appendBlock late code true (finalLive input)) ∨
    (finalLive input < FrontStream.span input ∧
      ∀ {high t} (program : BlockProgram high t) (late : 60 ≤ t) code,
        ∃ prior, program.advance late code input =
          program.appendBlock late (program.appendBlock late prior false 1) true (finalLive input)) := by
  rw [← List.reverse_reverse input]
  generalize input.reverse = rest
  induction rest with
  | nil => exact .inl ⟨rfl,fun _ _ _ => rfl⟩
  | cons block rest ih =>
    rw [List.reverse_cons]
    generalize rest.reverse = input at ih ⊢
    obtain ⟨bit,len⟩ := block
    simp only [finalLive_snoc,span_snoc]
    cases bit with
    | false =>
      cases len with
      | zero =>
        simpa only [Bool.false_eq_true,if_false,if_pos rfl,Nat.add_zero,
          BlockProgram.advance_append] using ih
      | succ n =>
        right
        simp only [Bool.false_eq_true,if_false,Nat.succ_ne_zero]
        refine ⟨by omega,?_⟩
        intro high t program late code
        refine ⟨program.appendBlock late (program.advance late code input) false n,?_⟩
        rw [program.advance_append,program.appendBlock_merge]
        rfl
    | true =>
      simp only [if_true]
      rcases ih with ⟨length,shift⟩ | ⟨short,reset⟩
      · left
        refine ⟨by omega,?_⟩
        intro high t program late code
        rw [program.advance_append,shift,← program.appendBlock_merge]
        rfl
      · right
        refine ⟨by omega,?_⟩
        intro high t program late code
        obtain ⟨prior,same⟩ := reset program late code
        refine ⟨prior,?_⟩
        rw [program.advance_append,same,← program.appendBlock_merge]
        rfl

theorem finalLive_le (input : Input) : finalLive input ≤ FrontStream.span input := by
  rcases suffix_split input with ⟨same,_⟩ | ⟨short,_⟩ <;> omega

theorem finalLive_append (a b : Input) :
    finalLive (a ++ b) = if finalLive b = FrontStream.span b then finalLive a + finalLive b else finalLive b := by
  rw [← List.reverse_reverse b]
  generalize b.reverse = rev
  induction rev with
  | nil => simp [FrontStream.span,finalLive]
  | cons block rest ih =>
    obtain ⟨bit,len⟩ := block
    rw [List.reverse_cons,← List.append_assoc,finalLive_snoc,finalLive_snoc,span_snoc,ih]
    cases bit with
    | true => simp only [if_true,Nat.add_right_cancel_iff]; split <;> omega
    | false =>
      cases len with
      | zero => simp
      | succ n => simp; split <;> omega

private theorem full_reset (program : BlockProgram high t) (late : 60 ≤ t)
    (prior : CompactCode high t) (n : Nat)
    (full : program.appendBlock late (program.appendBlock late prior false 1) true n =
      .inl ⟨2*t-7,by omega⟩) : 2*t ≤ n := by
  let i : Fin (2*t-6) := ⟨2*t-7,by omega⟩
  change _ = (Sum.inl i : CompactCode high t) at full
  rw [← program.encode_witness late prior,program.appendBlock_encode,program.appendBlock_encode,
    ← program.encode_witness late (.inl i),program.catalog.encode_eq_iff late] at full
  have eq := ((equivalent_iff high late (fits_dead_then_live _ _ _ _ (by decide : 0 < 1))
    (FrontFifth.History.Code.representative_fits (.inl i) (by omega))).mp full).1
  have size := congrArg Fin.val eq
  simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add,FrontFifth.History.Code.suffix,i] at size
  omega

/-- Once seven live cells follow the last dead cell, the terminal length
    alone determines the reset. A word containing no dead cell is a shift. -/
theorem advance_finalLive (program : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (wide : 7 ≤ finalLive input) (code : CompactCode high t) :
    program.advance late code input =
      if finalLive input = FrontStream.span input then program.appendBlock late code true (finalLive input)
      else .inl ⟨min (2*t) (finalLive input)-7,by omega⟩ := by
  rcases suffix_split input with ⟨same,shift⟩ | ⟨short,reset⟩
  · rw [if_pos same,shift]
  · obtain ⟨prior,read⟩ := reset program late code
    rw [if_neg (by omega),read,program.append_dead_live late _ 1 _ (by decide) wide]

/-- Saturation at one age characterizes the physical terminal length,
    independently of the rule, the block boundaries and the input history. -/
theorem saturated_iff (program : BlockProgram high t) (late : 60 ≤ t) (input : Input) :
    (∀ code, program.advance late code input = .inl ⟨2*t-7,by omega⟩) ↔ 2*t ≤ finalLive input := by
  constructor
  · intro full
    rcases suffix_split input with ⟨_,shift⟩ | ⟨_,reset⟩
    · have always : (fun code => program.appendBlock late code true (finalLive input)) =
          fun _ => (Sum.inl ⟨2*t-7,by omega⟩ : CompactCode high t) := by
        funext code
        rw [← shift program late code,full]
      have size := program.liveLength_capped late (finalLive input)
      rw [always] at size
      change 2*t-7+7 = min (2*t) (finalLive input) at size
      omega
    · let init : CompactCode high t := .inl ⟨0,by omega⟩
      obtain ⟨prior,eq⟩ := reset program late init
      exact full_reset program late prior _ (eq.symm.trans (full init))
  · intro long code
    rw [advance_finalLive program late input (by omega)]
    split
    · exact program.full_live_constant late _ long code
    · simp only [Nat.min_eq_left long]

/-- The same terminal length can be used at any other late age and for
    either rule. The all-live case must keep the incoming suffix. -/
theorem saturated_suffix_cases (program : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (full : ∀ code, program.advance late code input = .inl ⟨2*t-7,by omega⟩) :
    2*t ≤ finalLive input ∧ finalLive input ≤ FrontStream.span input ∧
    ∀ {other u} (later : BlockProgram other u) (age : 60 ≤ u) (code : CompactCode other u),
      later.advance age code input =
        if finalLive input = FrontStream.span input then later.appendBlock age code true (finalLive input)
        else .inl ⟨min (2*u) (finalLive input)-7,by omega⟩ := by
  have long := (saturated_iff program late input).mp full
  exact ⟨long,finalLive_le input,fun later age => advance_finalLive later age input (by omega)⟩

/-- A dead cell fixes the final suffix even when the rest of the
    action still depends on the incoming history. -/
theorem suffix_after_dead (program : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (dead : finalLive input < FrontStream.span input) (code : CompactCode high t) :
    ((program.witness (program.advance late code input)).suffix (by omega)).val =
      min (2*t) (finalLive input) := by
  rcases suffix_split input with ⟨same,_⟩ | ⟨_,reset⟩
  · omega
  obtain ⟨prior,read⟩ := reset program late code
  let out := program.advance late code input
  have seen := (program.encode_witness late out).trans read
  rw [← program.encode_witness late prior,program.appendBlock_encode,program.appendBlock_encode,
    program.catalog.encode_eq_iff late] at seen
  have states := ((equivalent_iff high late ((program.witness out).representative_fits (by omega))
    (fits_dead_then_live _ _ _ _ (by decide : 0 < 1))).mp seen).1
  change ((program.witness out).suffix (by omega)).val = _
  rw [states]
  simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add]

/-- One application to the empty history reads the truncated terminal
    length of an arbitrary sparse word. -/
theorem liveLength_advance (program : BlockProgram high t) (late : 60 ≤ t) (input : Input) :
    program.liveLength late (fun code => program.advance late code input) = min (2*t) (finalLive input) := by
  rcases suffix_split input with ⟨_,shift⟩ | ⟨dead,_⟩
  · rw [funext (shift program late),program.liveLength_capped]
  · exact suffix_after_dead program late input dead (program.catalog.compress (.inr ⟨0,none⟩))

theorem short_after_dead (program : BlockProgram high t) (late : 60 ≤ t) (input : Input)
    (dead : finalLive input < FrontStream.span input) (short : finalLive input < 7)
    (code : CompactCode high t) : ∃ j, program.advance late code input = .inr j := by
  have size := suffix_after_dead program late input dead code
  cases eq : program.advance late code input with
  | inr j => exact ⟨j,rfl⟩
  | inl i =>
    rw [eq] at size
    change i.val+7 = min (2*t) (finalLive input) at size
    omega

end CVLab.FrontSixth.History.ActionRank

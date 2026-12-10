import CVLab.FrontSixthActionNormal
import CVLab.NamedSeparatorGlue
import CVLab.InteractionExamples

namespace CVLab.FrontFifth.History

open Segment

private def tailBlocks (runs : List Nat) : List FrontStream.Block :=
  runs.flatMap (fun n => [⟨false,1⟩,⟨true,n⟩])

private theorem unsaturated_blocks (p : Segment k) (openEnd : p.saturated = false) :
    ∃ leading runs, p.blocks = ⟨true,leading⟩ :: tailBlocks runs ∧ runs.length = p.deadCount := by
  induction p with
  | stop => contradiction
  | live n => exact ⟨n,[],rfl,rfl⟩
  | dead n older ih =>
    obtain ⟨leading,runs,blocks,count⟩ := ih openEnd
    refine ⟨leading,runs++[n],?_,?_⟩
    · simp only [Segment.blocks,blocks,tailBlocks,List.flatMap_append,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.cons_append]
    · simp [count,Segment.deadCount]

private theorem tail_short_or_constant (machine : Segment.GuardedAdvance α)
    (reset : ∀ a b n, 7 ≤ n →
      machine.appendBlock (machine.appendBlock a false 1) true n =
        machine.appendBlock (machine.appendBlock b false 1) true n)
    (runs : List Nat) :
    (∀ n ∈ runs, n < 7) ∨ (∀ a b, machine.advance a (tailBlocks runs) = machine.advance b (tailBlocks runs)) := by
  induction runs with
  | nil => exact .inl (by simp)
  | cons n rest ih =>
    by_cases wide : 7 ≤ n
    · refine .inr (fun a b => ?_)
      change machine.advance (machine.appendBlock (machine.appendBlock a false 1) true n) (tailBlocks rest) =
        machine.advance (machine.appendBlock (machine.appendBlock b false 1) true n) (tailBlocks rest)
      rw [reset a b n wide]
    · rcases ih with small | constant
      · exact .inl (by simpa [Nat.not_le.mp wide] using small)
      · exact .inr (fun a b => constant _ _)

private theorem cap_live (machine : Segment.GuardedAdvance (OrdinalCode s t))
    (full : ∀ code n, 2*t ≤ n → ∃ i : Fin (2*t-6), machine.appendBlock code true n = .inl i ∧
      i.val+7 = 2*t)
    (code : OrdinalCode s t) (n : Nat) :
    machine.appendBlock code true (min (2*t) n) = machine.appendBlock code true n := by
  by_cases within : n ≤ 2*t
  · rw [Nat.min_eq_right within]
  · rw [Nat.min_eq_left (by omega)]
    obtain ⟨i,eqi,bi⟩ := full code (2*t) (by omega)
    obtain ⟨j,eqj,bj⟩ := full code n (by omega)
    rw [eqi,eqj,Sum.inl.injEq]
    exact Fin.ext (by omega)

private theorem summary_capacity (machine : Segment.GuardedAdvance (OrdinalCode s t))
    (reset : ∀ a b n, 7 ≤ n →
      machine.appendBlock (machine.appendBlock a false 1) true n =
        machine.appendBlock (machine.appendBlock b false 1) true n)
    (full : ∀ code n, 2*t ≤ n → ∃ i : Fin (2*t-6), machine.appendBlock code true n = .inl i ∧
      i.val+7 = 2*t)
    (base : OrdinalCode s t) (summary : Summary) :
    (∃ result, ∀ code, machine.applySummary summary code = result) ∨
      ∃ (leading : Fin (2*t+1)) (runs : List Nat), runs.length ≤ 7 ∧ (∀ n ∈ runs, n < 7) ∧
        ∀ code, machine.applySummary summary code =
          machine.advance (machine.appendBlock code true leading.val) (tailBlocks runs) := by
  by_cases saturated : summary.saturated = true
  · exact .inl ⟨machine.applySummary summary base,fun code =>
      machine.applySummary_saturated summary saturated code base⟩
  · have count : summary.deadCount < 8 := by
      have limit := summary.deadCount_le
      apply Classical.byContradiction
      intro exceeded
      exact saturated ((saturated_iff summary).mpr (by omega))
    obtain ⟨leading,runs,blocks,length⟩ := unsaturated_blocks summary (Bool.eq_false_iff.mpr saturated)
    rcases tail_short_or_constant machine reset runs with small | constant
    · refine .inr ⟨⟨min (2*t) leading,by omega⟩,runs,by omega,small,fun code => ?_⟩
      simp only [Segment.GuardedAdvance.applySummary,blocks,Segment.GuardedAdvance.advance,List.foldl_cons]
      rw [cap_live machine full]
    · refine .inl ⟨machine.applySummary summary base,fun code => ?_⟩
      simp only [Segment.GuardedAdvance.applySummary,blocks,Segment.GuardedAdvance.advance,List.foldl_cons]
      exact constant _ _

private def unpackRuns {k : Nat} (digits : Fin k → Fin 8) : List Nat :=
  (List.ofFn digits).filterMap (fun a => if a.val = 0 then none else some (a.val-1))

private theorem unpackRuns_surj (k : Nat) (runs : List Nat) (fit : runs.length ≤ k)
    (small : ∀ n ∈ runs, n < 7) : ∃ digits : Fin k → Fin 8, unpackRuns digits = runs := by
  induction k generalizing runs with
  | zero =>
    cases runs with
    | nil => exact ⟨fun i => i.elim0,rfl⟩
    | cons => simp at fit
  | succ k ih =>
    cases runs with
    | nil =>
      obtain ⟨rest,eq⟩ := ih [] (by simp) (by simp)
      refine ⟨Fin.cases 0 rest,?_⟩
      simpa only [unpackRuns,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.filterMap_cons,
        Fin.val_zero,if_true] using eq
    | cons n runs =>
      have bound := small n List.mem_cons_self
      obtain ⟨rest,eq⟩ := ih runs (by simpa using fit) (fun x hit => small x (List.mem_cons_of_mem _ hit))
      refine ⟨Fin.cases ⟨n+1,by omega⟩ rest,?_⟩
      simp only [unpackRuns,List.ofFn_succ,Fin.cases_zero,Fin.cases_succ,List.filterMap_cons,
        Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
      exact congrArg (List.cons n) eq

/-- Size of a symbolic cover of the actions generated by finite block input. -/
abbrev actionCountBound (s t : Nat) := (2*t-6+s)+(2*t+1)*8^7

theorem actionCountBound_linear (s t : Nat) (short : s ≤ 98) :
    actionCountBound s t ≤ (2*8^7+2)*t+(8^7+98) := by
  simp only [actionCountBound,Nat.add_mul,Nat.mul_add,Nat.one_mul]
  rw [show (2*t)*8^7 = (2*8^7)*t by ac_rfl]
  omega

theorem fifth_short_bound (high : Bool) (phase : Fin 4) :
    6+correction high phase ≤ 98 := by
  revert high phase
  decide +kernel

open NamedTreeCounts (rankPair unrankPair unrankPair_rankPair)

/-- Decode a constant history label or a leading live length and seven small tail slots. -/
def coveredAction (machine : GuardedAdvance (OrdinalCode s t))
    (index : Fin (actionCountBound s t)) : OrdinalCode s t → OrdinalCode s t :=
  Fin.addCases
    (fun label _ => Fin.addCases Sum.inl Sum.inr label)
    (fun label code =>
      let (leading,tail) := unrankPair label
      let runs := unpackRuns ((NamedSeparatorGlue.boundaryCode 8 7).unrank tail)
      machine.advance (machine.appendBlock code true leading.val) (tailBlocks runs))
    index

/-- A generated action is constant or needs only one age-dependent length. -/
theorem coveredAction_complete (machine : GuardedAdvance (OrdinalCode s t))
    (reset : ∀ a b n, 7 ≤ n →
      machine.appendBlock (machine.appendBlock a false 1) true n =
        machine.appendBlock (machine.appendBlock b false 1) true n)
    (full : ∀ code n, 2*t ≤ n → ∃ i : Fin (2*t-6), machine.appendBlock code true n = .inl i ∧
      i.val+7 = 2*t)
    (base : OrdinalCode s t) (input : List FrontStream.Block) :
    ∃ i, ∀ code, coveredAction machine i code = machine.advance code input := by
  rcases summary_capacity machine reset full base (compile input) with
    ⟨value,constant⟩ | ⟨leading,runs,fit,small,exactRuns⟩
  · cases value with
    | inl i =>
      refine ⟨Fin.castAdd _ (Fin.castAdd s i),fun code => ?_⟩
      simpa only [coveredAction,Fin.addCases_left,machine.applySummary_compile] using (constant code).symm
    | inr i =>
      refine ⟨Fin.castAdd _ (Fin.natAdd (2*t-6) i),fun code => ?_⟩
      simpa only [coveredAction,Fin.addCases_left,Fin.addCases_right,machine.applySummary_compile] using
        (constant code).symm
  · obtain ⟨digits,decoded⟩ := unpackRuns_surj 7 runs fit small
    let radix := NamedSeparatorGlue.boundaryCode 8 7
    refine ⟨Fin.natAdd (2*t-6+s) (rankPair leading (radix.rank digits)),?_⟩
    intro code
    simp only [coveredAction,Fin.addCases_right,unrankPair_rankPair]
    change machine.advance (machine.appendBlock code true leading.val)
      (tailBlocks (unpackRuns (radix.unrank (radix.rank digits)))) = _
    rw [radix.left_inv,decoded]
    rw [← exactRuns code,machine.applySummary_compile]

theorem live_actions_distinct (ordinal : OrdinalAdvance s t) {a b : Fin (2*t-6)}
    (same : ∀ code, ordinal.machine.advance code [⟨true,a.val⟩] =
      ordinal.machine.advance code [⟨true,b.val⟩]) : a = b := by
  have late := ordinal.late
  let first : Fin (2*t-6) := ⟨0,by omega⟩
  have agree := same (.inl first)
  change (SegmentForm.live a.val).runWith ordinal.machine (.inl first) =
    (SegmentForm.live b.val).runWith ordinal.machine (.inl first) at agree
  rw [SegmentForm.live_longWith ordinal,SegmentForm.live_longWith ordinal,Sum.inl.injEq] at agree
  have values := congrArg Fin.val agree
  change min (2*t-7) (0+a.val) = min (2*t-7) (0+b.val) at values
  have boundA := a.isLt
  have boundB := b.isLt
  apply Fin.ext
  omega

/-- Every complete action decoder needs a separate label for each of the
    distinguishable all-live shifts. -/
theorem action_cover_lower (ordinal : OrdinalAdvance s t)
    (interpret : Fin q → OrdinalCode s t → OrdinalCode s t)
    (complete : ∀ input, ∃ i, ∀ code, interpret i code = ordinal.machine.advance code input) :
    2*t-6 ≤ q := by
  let label (a : Fin (2*t-6)) := Classical.choose (complete [⟨true,a.val⟩])
  have distinct {a b : Fin (2*t-6)} (same : label a = label b) : a = b := by
    apply live_actions_distinct ordinal
    intro code
    have readA : interpret (label a) code = ordinal.machine.advance code [⟨true,a.val⟩] :=
      Classical.choose_spec (complete [⟨true,a.val⟩]) code
    rw [← readA,same]
    exact Classical.choose_spec (complete [⟨true,b.val⟩]) code
  have unique : ((List.finRange (2*t-6)).map label).Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun away same => away (distinct same))
  simpa only [List.length_map,List.length_finRange] using
    nodup_length_of_subset _ (List.finRange q) unique (fun i _ => mem_finRange i)

theorem BlockProgram.action_cover (program : BlockProgram high t) (late : 28 ≤ t)
    (input : List FrontStream.Block) :
    ∃ i, ∀ code, coveredAction (Segment.fiveAdvance program late) i code = program.advance late code input := by
  apply coveredAction_complete _ _ _ (program.catalog.compress (.inr ⟨0,none⟩)) input
  · intro a b n wide
    change program.appendBlock late (program.appendBlock late a false 1) true n =
      program.appendBlock late (program.appendBlock late b false 1) true n
    rw [program.append_dead_live late a 1 n (by decide) wide,program.append_dead_live late b 1 n (by decide) wide]
  · intro code n long
    obtain ⟨i,updated,count⟩ := program.appendBlock_live late code (length := n) (by omega)
    exact ⟨i,updated,by omega⟩

end CVLab.FrontFifth.History

namespace CVLab.FrontSixth.History

theorem sixth_short_bound (high : Bool) (phase : Fin 4) : shortCount high phase ≤ 98 := by
  revert high phase
  decide +kernel

theorem BlockProgram.action_cover (program : BlockProgram high t) (late : 60 ≤ t)
    (input : List FrontStream.Block) :
    ∃ i, ∀ code, FrontFifth.History.coveredAction (program.guarded late) i code = program.advance late code input := by
  apply FrontFifth.History.coveredAction_complete _ _ _ (program.catalog.compress (.inr ⟨0,none⟩)) input
  · intro a b n wide
    change program.appendBlock late (program.appendBlock late a false 1) true n =
      program.appendBlock late (program.appendBlock late b false 1) true n
    rw [program.append_dead_live late a 1 n (by decide) wide,program.append_dead_live late b 1 n (by decide) wide]
  · intro code n long
    obtain ⟨i,updated,count⟩ := program.appendBlock_live late code (length := n) (by omega)
    exact ⟨i,updated,by omega⟩

end CVLab.FrontSixth.History

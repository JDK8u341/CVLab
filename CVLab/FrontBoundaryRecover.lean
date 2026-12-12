import CVLab.FrontBoundaryPhase

namespace CVLab.FrontSixth.History.BoundaryPhase

open FrontFifth.History (OrdinalCode SegmentForm)
open FrontFifth.History.ChangePoints
open FrontFifth.History.OrdinalAction (Long Key zeroLong compile_exact compile_mixed_descriptor)
open FrontFifth.History.ShortTail (Profile)
open FrontFifth.History.Segment (bitBlocks)

/-- The gap uses the last value of the first window, including index 30. -/
private theorem gap_probe (late : 60 ≤ t) (i : Long t)
    (lo : 30 ≤ i.val) (hi : i.val < 2*t-47) :
    probeOf late (.inl i : OrdinalCode s t) = .inl (.inl 30) := by
  by_cases first : i.val < 31
  · have eq : (⟨i.val,first⟩ : Fin 31) = 30 := Fin.ext (by change i.val = 30; omega)
    rw [probeOf,dif_pos first,eq]
  · rw [probeOf,dif_neg first,dif_pos hi]

/-- Both final long names, 2t−8 and 2t−7, select the final sample. -/
private theorem end_probe (late : 60 ≤ t) (i : Long t) (lo : 2*t-8 ≤ i.val) :
    probeOf late (.inl i : OrdinalCode s t) = .inl (.inr 0) := by
  rw [probeOf,dif_neg (by omega : ¬ i.val < 31),dif_neg (by omega : ¬ i.val < 2*t-47)]
  have eq : (⟨2*t-8-i.val,by omega⟩ : Fin 40) = 0 :=
    Fin.ext (by change 2*t-8-i.val = 0; omega)
  rw [eq]

private def longValue (late : 60 ≤ t) (sig : Signature s) (i : Long t) : OrdinalCode s t :=
  .inr (sig.run (probeOf late (.inl i)))

private def longSearch (late : 60 ≤ t) (sig : Signature s) : Search (longValue late sig) := by
  have high : 2*t-8 < 2*t-6 := by omega
  have low : 30 < 2*t-6 := by omega
  refine ⟨window (2*t-8) 40 high ++ window 30 30 low,?_,?_⟩
  · apply List.pairwise_append.mpr
    refine ⟨window_sorted _ _ _ (by omega),window_sorted _ _ _ (by omega),?_⟩
    intro a ha b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hb
    change 30-j.val < 2*t-8-i.val
    have := i.isLt
    omega
  · intro i hit
    have nonzero : i.val ≠ 0 := by
      intro zero
      simp only [changed,if_pos zero,Bool.false_eq_true] at hit
    have distinct : longValue late sig i ≠ longValue late sig (prev i) := by
      simpa only [changed,if_neg nonzero,decide_eq_true_eq] using hit
    by_cases first : i.val ≤ 30
    · exact List.mem_append_right _ (mem_window 30 30 low i first (by omega))
    by_cases gap : i.val < 2*t-47
    · exfalso
      apply distinct
      unfold longValue
      rw [gap_probe late i (by omega) gap,
        gap_probe late (prev i) (by dsimp [prev]; omega) (by dsimp [prev]; omega)]
    by_cases last : i.val ≤ 2*t-8
    · exact List.mem_append_left _ (mem_window (2*t-8) 40 high i last (by omega))
    exfalso
    apply distinct
    unfold longValue
    rw [end_probe late i (by omega),end_probe late (prev i) (by dsimp [prev]; omega)]

/-- Restore the short row directly and test for changes only at the 70
    possible positive positions in the two long windows. -/
def recover (late : 60 ≤ t) (sig : Signature s) : Key s t :=
  ⟨sig.short.map Sum.inr,
    .changes (longValue late sig (zeroLong (by omega))) (longSearch late sig).entries⟩

theorem recover_run (late : 60 ≤ t) (sig : Signature s) (code : OrdinalCode s t) :
    (recover late sig).run code = .inr (sig.run (probeOf late code)) := by
  cases code with
  | inl i => exact (longSearch late sig).lookup_exact (zeroLong (by omega)) rfl i
  | inr i => simp only [recover,Key.run,probeOf,Signature.run,Vector.getElem_map]

/-- Each physically generated phase signature restores the original
    canonical key, including its exact ordered list of change points. -/
theorem recover_signature (program : BlockProgram high t) (late : 60 ≤ t)
    (placement : Prefix) (tail : Profile) :
    recover late (signature program.catalog placement tail) = compile program late placement tail := by
  let sig := signature program.catalog placement tail
  have short : (compile program late placement tail).short = (recover late sig).short := by
    apply Vector.ext
    intro i fit
    let code : CompactCode high t := .inr ⟨i,fit⟩
    exact (compile_probeOf program late placement tail code).trans (recover_run late sig code).symm
  have same (i : Long t) :
      (SegmentForm.mixed (placement.length t) (bitBlocks tail.bits)).runWith
        (program.ordinal late).machine (.inl i) = longValue late sig i := by
    rw [← compile_exact]
    exact compile_probeOf program late placement tail (.inl i)
  apply Key.sparseDescriptor_inj (by rfl)
  unfold compile at short ⊢
  rw [compile_mixed_descriptor _ _ _ (longSearch late sig) same,short]
  rfl

open FrontFifth.History (phaseOf)
open FrontFifth.History.BoundaryActions (novel)

/-- Recover the ordered physical directory, preserving every boundary rank. -/
theorem recover_phaseNovel (program : BlockProgram high t) (late : 60 ≤ t) :
    (phaseNovel program.catalog).map (recover late) = novel (program.ordinal late) := by
  rw [← novel_signatures program late,List.map_map]
  refine Eq.trans (b := (novel (program.ordinal late)).map id) ?_ (List.map_id _)
  apply List.map_congr_left
  intro key mem
  obtain ⟨index,rfl⟩ := novel_realized program late key mem
  simp only [Function.comp_apply,keySignature_compile,recover_signature,id]

/-- The phase-specific part is built once, with no absolute age coordinate. -/
structure Table (high : Bool) (phase : Fin 4) where
  entries : List (Signature (shortCount high phase))
  contents : entries = phaseNovel (Compiled.prepare high phase)

def Table.prepare (high : Bool) (phase : Fin 4) : Table high phase :=
  ⟨phaseNovel (Compiled.prepare high phase),rfl⟩

theorem Table.count_exact (table : Table high phase) (program : BlockProgram high t)
    (late : 60 ≤ t) (same : phaseOf t = phase) :
    countFrom high t table.entries.length = ActionRank.count program late := by
  rw [table.contents,count_phase program late,same]
  rfl

/-- Reuse the phase signatures at a new age. The type check for the
    phase and all proofs are erased from the executable calculation. -/
def Table.atAge (table : Table high phase) (program : BlockProgram high t)
    (late : 60 ≤ t) (same : phaseOf t = phase) : ActionRank.Directory program late := by
  subst phase
  let keys := table.entries.map (recover late)
  have correct : keys = novel (program.ordinal late) := by
    unfold keys
    rw [table.contents,Compiled.unique (Compiled.prepare high (phaseOf t)) program.catalog,
      recover_phaseNovel program late]
  exact ⟨⟨keys.toArray,by rw [List.size_toArray,correct]; rfl⟩,List.toList_toArray.trans correct⟩

end CVLab.FrontSixth.History.BoundaryPhase

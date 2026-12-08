import CVLab.FrontFifthActionNormal
import CVLab.FrontSixthSegment

namespace CVLab.FrontSixth.History

open FrontFifth.History
open FrontFifth.History.Segment (Summary compile append)

namespace BlockProgram

/-- Compile a six-line summary using the same canonical action algebra as
    the five-line minimum. -/
def prepareAction (program : BlockProgram high t) (late : 60 ≤ t) (summary : Summary) :
    OrdinalAction.Certified (shortCount high (phaseOf t)) t (by omega) :=
  OrdinalAction.Certified.ofSummary (program.ordinal late) summary

theorem prepareAction_exact (program : BlockProgram high t) (late : 60 ≤ t)
    (summary : Summary) (code : CompactCode high t) :
    (program.prepareAction late summary).key.run code = program.applySummary late summary code :=
  OrdinalAction.compileSummary_exact (program.ordinal late) summary code

theorem prepareAction_eq_iff (program : BlockProgram high t) (late : 60 ≤ t)
    (a b : Summary) :
    (program.prepareAction late a).key = (program.prepareAction late b).key ↔
      ∀ i, program.applySummary late a i = program.applySummary late b i :=
  OrdinalAction.compileSummary_eq_iff (program.ordinal late) a b

theorem prepareAction_append (program : BlockProgram high t) (late : 60 ≤ t) (a b : Summary) :
    program.prepareAction late (append 8 a b) =
      (program.prepareAction late a).thenDo (program.prepareAction late b) :=
  OrdinalAction.Certified.ofSummary_append (program.ordinal late) a b

theorem prepareAction_read (program : BlockProgram high t) (late : 60 ≤ t)
    (past row : Int → Bool) (edge : Int) (input : List FrontStream.Block)
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge input)
    (offset : Nat) :
    let cut := edge+(FrontStream.span input : Int)
    program.catalog.decode late ((program.prepareAction late (compile input)).key.run (program.catalog.encode past))
        (fun x => row (cut+x)) offset =
      Obs high t ((offset : Int)-t) (fun x => row (cut+x)) := by
  dsimp only
  rw [prepareAction_exact]
  exact program.applySummary_read late past row edge input initial covers offset

theorem prepareAction_forget (program : BlockProgram high t)
    (five : FrontFifth.History.BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (summary : Summary) :
    program.catalog.forget five.catalog ((program.prepareAction late summary).key.run code) =
      (ActionNormal.compileSummary five (by omega) summary).run (program.catalog.forget five.catalog code) := by
  rw [prepareAction_exact,ActionNormal.compileSummary_exact,program.applySummary_forget]

theorem prepareAction_eq_forget (program : BlockProgram high t)
    (five : FrontFifth.History.BlockProgram high t) (late : 60 ≤ t)
    {a b : Summary} (same : (program.prepareAction late a).key = (program.prepareAction late b).key) :
    ActionNormal.compileSummary five (by omega) a = ActionNormal.compileSummary five (by omega) b := by
  apply (ActionNormal.compileSummary_eq_iff five (by omega) a b).mpr
  intro label
  obtain ⟨code,rfl⟩ := program.catalog.forget_surjective five.catalog late label
  rw [← ActionNormal.compileSummary_exact five (by omega) a,← ActionNormal.compileSummary_exact five (by omega) b,
    ← program.prepareAction_forget five late,← program.prepareAction_forget five late,same]

/-- On the common long input branch, forgetting a line can erase a
    breakpoint but cannot introduce one. -/
theorem prepareAction_change_forget (program : BlockProgram high t)
    (five : FrontFifth.History.BlockProgram high t) (late : 60 ≤ t)
    (summary : Summary) (i : OrdinalAction.Long t)
    (hit : ChangePoints.changed (fun j => (ActionNormal.compileSummary five (by omega) summary).run (.inl j)) i = true) :
    ChangePoints.changed (fun j => (program.prepareAction late summary).key.run (.inl j)) i = true := by
  have nonzero : i.val ≠ 0 := by
    intro zero
    simp [ChangePoints.changed,zero] at hit
  simp only [ChangePoints.changed,if_neg nonzero,decide_eq_true_eq] at hit ⊢
  intro same
  apply hit
  have atLong (j : OrdinalAction.Long t) := program.prepareAction_forget five late (.inl j) summary
  exact (atLong i).symm.trans ((congrArg (program.catalog.forget five.catalog) same).trans (atLong _))

end BlockProgram

end CVLab.FrontSixth.History

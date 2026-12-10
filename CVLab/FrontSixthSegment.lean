import CVLab.FrontFifthSegmentEquality
import CVLab.FrontSixthBlockProgram

namespace CVLab.FrontSixth.History

open FrontFifth.History (OrdinalAdvance advancePast_covers fits_dead_then_live phaseOf)
open FrontFifth.History.Segment (GuardedAdvance Summary)

def BlockProgram.guarded (program : BlockProgram high t) (late : 60 ≤ t) :
    GuardedAdvance (CompactCode high t) where
  appendBlock := program.appendBlock late
  zero := by intros; rfl
  merge := program.appendBlock_merge late
  encode := program.catalog.encode
  witness := fun code => (program.witness code).representative t
  roundtrip := program.encode_witness late
  append_encode := program.appendBlock_encode late
  guard := fun _ _ _ behind dead same => (program.catalog.encode_eq_iff late _ _).mpr
    (equivalent_at_guard high late behind dead same)

def BlockProgram.ordinal (program : BlockProgram high t) (late : 60 ≤ t) :
    OrdinalAdvance (shortCount high (phaseOf t)) t where
  late := by omega
  machine := program.guarded late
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
      simp only [Compiled.expand,FrontFifth.History.Code.suffix]
      exact Fin.isLt _
    exact ⟨j,result,by omega⟩

/-- A nonempty dead block followed by at least seven live cells resets the
    history to the known long suffix. -/
theorem BlockProgram.append_dead_live (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (d n : Nat) (dead : 0 < d) (wide : 7 ≤ n) :
    program.appendBlock late (program.appendBlock late code false d) true n =
      .inl ⟨min (2*t) n-7,by omega⟩ := by
  let i : Fin (2*t-6) := ⟨min (2*t) n-7,by omega⟩
  change _ = (Sum.inl i : CompactCode high t)
  rw [← program.encode_witness late code,program.appendBlock_encode,program.appendBlock_encode]
  conv =>
    rhs
    rw [← program.encode_witness late (.inl i)]
  apply (program.catalog.encode_eq_iff late _ _).mpr
  apply (equivalent_iff high late (fits_dead_then_live _ _ _ _ dead)
    (FrontFifth.History.Code.representative_fits (.inl i) (by omega))).mpr
  refine ⟨Fin.ext ?_,?_⟩
  · simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add,FrontFifth.History.Code.suffix]
    dsimp [i]
    omega
  · intro j within
    simp only [FrontContinuation.jumpLive,Fin.val_zero,Nat.zero_add] at within
    omega

namespace BlockProgram

open FrontFifth.History.Segment

def applySummary (program : BlockProgram high t) (late : 60 ≤ t)
    (summary : Summary) (code : CompactCode high t) : CompactCode high t :=
  (program.guarded late).applySummary summary code

theorem applySummary_compile (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (input : List FrontStream.Block) :
    program.applySummary late (compile input) code = program.advance late code input :=
  (program.guarded late).applySummary_compile code input

theorem applySummary_append (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (left right : Summary) :
    program.applySummary late (append 8 left right) code =
      program.applySummary late right (program.applySummary late left code) :=
  (program.guarded late).applySummary_append code left right

theorem applySummary_saturated (program : BlockProgram high t) (late : 60 ≤ t)
    (summary : Summary) (full : summary.saturated = true) (a b : CompactCode high t) :
    program.applySummary late summary a = program.applySummary late summary b :=
  (program.guarded late).applySummary_saturated summary full a b

theorem applySummary_forget (program : BlockProgram high t)
    (five : FrontFifth.History.BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (summary : Summary) :
    program.catalog.forget five.catalog (program.applySummary late summary code) =
      summary.applyTo five (by omega) (program.catalog.forget five.catalog code) :=
  program.advance_forget five late code summary.blocks

theorem applySummary_repeatPowTwo (program : BlockProgram high t) (late : 60 ≤ t)
    (code : CompactCode high t) (e : Nat) (input : List FrontStream.Block) :
    program.applySummary late (repeatPowTwo e (compile input)) code =
      program.advance late code (repeated e input) := by
  rw [repeatPowTwo_compile,applySummary_compile]

theorem applySummary_read (program : BlockProgram high t) (late : 60 ≤ t)
    (past row : Int → Bool) (edge : Int) (input : List FrontStream.Block)
    (initial : ∀ x, x < 0 → past x = row (edge+x)) (covers : FrontStream.Covers row edge input)
    (offset : Nat) :
    let cut := edge+(FrontStream.span input : Int)
    program.catalog.decode late (program.applySummary late (compile input) (program.catalog.encode past))
        (fun x => row (cut+x)) offset =
      Obs high t ((offset : Int)-t) (fun x => row (cut+x)) := by
  dsimp only
  rw [applySummary_compile,program.advance_encode late,program.catalog.exact late]
  congr 1
  funext x
  by_cases before : x < 0
  · simp only [FrontPair.join,if_pos before]
    exact advancePast_covers row past edge input initial covers x before
  · simp only [FrontPair.join,if_neg before]

end BlockProgram

end CVLab.FrontSixth.History

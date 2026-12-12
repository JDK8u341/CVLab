import CVLab.FrontSixthHorizonForm
import CVLab.FrontSixthResetAction

namespace CVLab.FrontSixth.History.ActionRank.Horizon

open FrontFifth.History.Segment (bitBlocks blockBits blockBits_length)
open FrontFifth.History.ShortTail

private theorem bits_roundtrip (bits : List Bool) : blockBits (bitBlocks bits) = bits := by
  simp only [blockBits,bitBlocks,← List.map_reverse,List.reverse_reverse]
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.map_cons,List.flatMap_cons,ih]
    rfl

private theorem tail_last (s : Profile) : finalLive (bitBlocks s.bits) = s.2.val := by
  have short : FrontStream.span (bitBlocks s.bits) ≤ 6 := by
    rw [span_bits,s.bits_length]
    exact Nat.le_of_lt_succ s.1.isLt
  have h := (profile_suffix _ short).symm
  have identity (bits : List Bool) (limit : bits.length ≤ 6) (eq : bits = s.bits) :
      profile bits limit = s := by
    subst bits
    exact s.realized
  exact h.trans (congrArg (fun a : Profile => a.2.val) (identity _ _ (bits_roundtrip _)))

theorem Form.replay_last (f : Form) (width : Nat) : finalLive (f.replay width) = f.last := by
  cases f with
  | run n => simp [replay,finalLive,last]
  | tip m s | reset m s => exact tail_last s

/-- Every valid form has a representative with the prescribed width
    and the same action at every supported age, under either rule. -/
theorem Form.replay_effect (q : BlockProgram rule v) (late : 60 ≤ v) (f : Form)
    (ok : f.Valid width) (code : CompactCode rule v) :
    q.advance late code (f.replay width) = f.effect q late width code := by
  cases f with
  | run n =>
    have span := replay_span _ ok
    have suffix : finalLive ((Form.run n).replay width) = n := by
      simp [replay,finalLive]
    by_cases live : n = width
    · rw [effect,if_pos live]
      subst width
      simp only [replay,Nat.sub_self,BlockProgram.advance,List.foldl_cons,List.foldl_nil]
      rfl
    · have long : 7 ≤ finalLive ((Form.run n).replay width) := by
        simp only [Valid] at ok
        omega
      rw [advance_finalLive q late _ long,span,if_neg (by omega),effect,if_neg live]
      apply congrArg Sum.inl
      apply Fin.ext
      simp only [suffix]
  | tip m shape => rfl
  | reset m shape =>
    simp only [Valid] at ok
    let left : Input := [⟨false,width-(m+1+shape.1.val)⟩]
    have zero : finalLive left = 0 := by simp [left,finalLive]
    have dead : finalLive left < FrontStream.span left := by
      rw [zero]
      change 0 < width-(m+1+shape.1.val)+0
      omega
    have short : FrontStream.span (bitBlocks shape.bits) ≤ 6 := by
      rw [span_bits,shape.bits_length]
      exact Nat.le_of_lt_succ shape.1.isLt
    have wide : 7 ≤ finalLive left + m + 1 + FrontStream.span (bitBlocks shape.bits) := by
      rw [zero,Nat.zero_add,span_bits,shape.bits_length]
      exact ok.1
    have result := run_reset q late left dead m _ short wide code
    simp only [zero,Nat.zero_add,bits_roundtrip,Profile.realized] at result
    exact result

theorem Form.replay_rank {q : BlockProgram rule v} {late : 60 ≤ v}
    (after : Directory q late) (f : Form) (ok : f.Valid width) :
    after.encode (f.replay width) = f.rank after width := by
  apply after.extensional
  intro code
  rw [after.encode_exact,replay_effect q late f ok,rank_effect]

end CVLab.FrontSixth.History.ActionRank.Horizon

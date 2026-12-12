import CVLab.FrontSixthRelativeTip
import CVLab.FrontSixthRelativeRuns

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

open FrontFifth.History (canonical afterSegment blankFuture blank_stable)
open FrontFifth.History.ShortTail (Profile output)
open FrontFifth.History.Segment (bitBlocks blockBits)
open PeriodicColumns (liveInterval)

/-- Test both actions on a fixed list of physical live suffixes. -/
def Tested (lengths : List Nat) (w : Nat) (f : Form) (v : Nat) (g : Form) : Prop :=
  ∀ P ∈ lengths, ∀ {rule t} (q : BlockProgram rule t) (late : 60 ≤ t),
    f.effect q late w (q.catalog.encode (canonical P)) =
    g.effect q late v (q.catalog.encode (canonical P))

def Complete (lengths : List Nat) : Prop :=
  ∀ {w v f g}, Form.Valid w f → Form.Valid v g → Tested lengths w f v g → Same w f v g

def alignments := (List.range 8).map align

theorem alignments_eq : alignments = [111,110,109,108,107,106,105,104] := by decide +kernel

theorem mem_alignments (m : Nat) : align m ∈ alignments := by
  exact List.mem_map.mpr ⟨m%8,List.mem_range.mpr (by omega),by simp [align]⟩

theorem append_canonical (q : BlockProgram rule t) (late : 60 ≤ t) (P n : Nat) :
    q.appendBlock late (q.catalog.encode (canonical P)) true n =
      q.catalog.encode (canonical (P+n)) := by
  rw [q.appendBlock_encode,q.catalog.encode_eq_iff late]
  intro future offset
  congr 1
  funext z
  by_cases past : z < 0
  · simp only [FrontPair.join,if_pos past,afterSegment,canonical,liveInterval]
    split
    · apply decide_eq_decide.mpr
      omega
    · exact (decide_eq_true (by omega)).symm
  · simp only [FrontPair.join,if_neg past]

theorem canonical_action (q : BlockProgram rule t) (late : 60 ≤ t) (P : Nat) :
    q.catalog.encode (canonical P) =
      q.appendBlock late (q.catalog.compress (.inr ⟨0,none⟩)) true P := by
  have empty : canonical 0 = blankFuture := by
    funext z
    exact decide_eq_false (by omega)
  have zero : q.catalog.encode (canonical 0) = q.catalog.compress (.inr ⟨0,none⟩) := by
    have reset := q.appendBlock_dead late (q.catalog.encode blankFuture) (by decide : 8 ≤ 8)
    rwa [q.appendBlock_encode,blank_stable,← empty] at reset
  rw [← zero,append_canonical,Nat.zero_add]

/-- Long canonical suffixes encode by capped subtraction. -/
theorem canonical_long (q : BlockProgram rule t) (late : 60 ≤ t) (P : Nat) (long : 7 ≤ P) :
    q.catalog.encode (canonical P) = .inl ⟨min (2*t) P-7,by omega⟩ := by
  rw [canonical_action q late]
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  obtain ⟨i,eq,count⟩ := q.appendBlock_live late blank long
  have zero : ((q.witness blank).suffix (by omega)).val = 0 :=
    (liveLength_advance q late []).trans (Nat.min_zero _)
  rw [zero] at count
  rw [eq]
  apply congrArg Sum.inl
  apply Fin.ext
  change i.val = min (2*t) P-7
  omega

theorem canonical_aligned (q : BlockProgram rule t) (late : 60 ≤ t) (m : Nat) :
    q.catalog.encode (canonical (align m)) = alignedCode rule m late := by
  rw [canonical_long q late _ (by unfold align; omega)]
  apply congrArg Sum.inl
  apply Fin.ext
  change min (2*t) (align m)-7 = align m-7
  unfold align
  omega

private theorem bits_roundtrip (bits : List Bool) : blockBits (bitBlocks bits) = bits := by
  simp only [blockBits,bitBlocks,← List.map_reverse,List.reverse_reverse]
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    simp only [List.map_cons,List.flatMap_cons,ih]
    rfl

/-- Exact for any canonical history, including short suffixes and
    lengths beyond saturation. -/
theorem tip_effect (q : BlockProgram rule t) (late : 60 ≤ t) (w P m : Nat) (s : Profile) :
    (Form.tip m s).effect q late w (q.catalog.encode (canonical P)) =
      .inr (q.catalog.index (output s (2*t-1-(P+m)))) := by
  have short : FrontStream.span (bitBlocks s.bits) ≤ 6 := by
    rw [span_bits,s.bits_length]
    exact Nat.le_of_lt_succ s.1.isLt
  have act := reset_mixed q late (P+m) (bitBlocks s.bits) short
  simp only [bits_roundtrip,s.realized] at act
  rw [canonical_action q late]
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  change q.advance late
    (q.appendBlock late (q.appendBlock late (q.appendBlock late blank true P) true m) false 1)
    (bitBlocks s.bits) = _
  rw [q.appendBlock_merge]
  exact act

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative

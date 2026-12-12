import CVLab.FrontSixthAgeEntry

namespace CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal

/-- A binary field can have unused patterns. At gaps as small as 32 the
    lower bound already forces seven bits, enough for every short tag. -/
theorem bits_fit (rule : Bool) (t u w : Nat) (gap : 32 ≤ u-t) :
    capacity rule t u ≤ 2^w ↔ 2*(u-t)+1 ≤ 2^w := by
  unfold capacity
  constructor
  · omega
  · intro enough
    have space : 7 ≤ w := by
      apply Nat.le_of_not_lt
      intro small
      have low : 2^w ≤ (64 : Nat) := Nat.pow_le_pow_right (by decide : 0 < 2) (show w ≤ 6 by omega)
      omega
    have high : 128 ≤ (2 : Nat)^w := Nat.pow_le_pow_right (by decide : 0 < 2) space
    have := short_bound rule (FrontFifth.History.phaseOf u)
    omega

def pack (fits : capacity rule t u ≤ 2^w) (tag : Fin (capacity rule t u)) : BitVec w :=
  BitVec.ofFin (Fin.castLE fits tag)

/-- Assign a default symbol to unused bit patterns. This is a total
    observation function, not a constructor of a certified triple. -/
def unpackBits (rule : Bool) (t u : Nat) (bits : BitVec w) : Fin (capacity rule t u) :=
  ⟨min bits.toNat (capacity rule t u-1),by unfold capacity; omega⟩

theorem unpack_pack (fits : capacity rule t u ≤ 2^w) (tag : Fin (capacity rule t u)) :
    unpackBits rule t u (pack fits tag) = tag := by
  apply Fin.ext
  simp only [unpackBits,pack,BitVec.toNat_ofFin,Fin.coe_castLE]
  have := tag.isLt
  omega

variable {p : BlockProgram high t} {q : BlockProgram rule u}
  {early : 60 ≤ t} {late : 60 ≤ u}

/-- The same alphabet is sufficient if only the clipped length is
    available. The canonical tag is the one used by the shared evaluator. -/
theorem clipped_correct (before : Directory p early) (after : Directory q late) (later : t ≤ u) :
    Reads before rule u (fun word => (Entry.encode before after word).tag)
      (fun i w tag => after.decode (recover before after i (clip u w) tag)) := by
  intro input past future offset
  exact Entry.decode_exact before after later input past future offset

theorem packed_correct (before : Directory p early) (after : Directory q late)
    (later : t ≤ u) (fits : capacity rule t u ≤ 2^w) :
    Reads before rule u (fun word => pack fits (Entry.encode before after word).tag)
      (fun i width bits =>
        after.decode (recover before after i (clip u width) (unpackBits rule t u bits))) := by
  intro input past future offset
  dsimp only
  rw [unpack_pack]
  exact Entry.decode_exact before after later input past future offset

/-- Lower bound even with the full width. The upper bound uses only
    the clipped width and keeps the canonical composable tag. -/
theorem bit_budget_iff (before : Directory p early) (after : Directory q late)
    (gap : 32 ≤ u-t) (w : Nat) :
    (∃ (saveWord : Input → BitVec w)
       (decode : Fin (count p early) → Nat → BitVec w → (Int → Bool) → (Int → Bool) → Nat → Response),
       Reads before rule u saveWord decode) ↔ 2*(u-t)+1 ≤ 2^w := by
  constructor
  · rintro ⟨saveWord,decode,valid⟩
    apply necessary before after (by omega)
    exact ⟨fun input => (saveWord input).toFin,fun i width j => decode i width (BitVec.ofFin j),
      fun input past future offset => valid input past future offset⟩
  · intro lower
    have fits := (bits_fit rule t u w gap).mpr lower
    exact ⟨_,_,packed_correct before after (by omega) fits⟩

end CVLab.FrontSixth.History.ActionRank.AgeTransfer.Universal

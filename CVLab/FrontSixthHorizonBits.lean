import CVLab.FrontSixthHorizonCapacity

namespace CVLab.FrontSixth.History.ActionRank.Horizon

def pack (fits : budget t u ≤ 2^w) (tag : Fin (budget t u)) : BitVec w :=
  BitVec.ofFin (Fin.castLE fits tag)

def unpackBits (t u : Nat) (bits : BitVec w) : Fin (budget t u) :=
  ⟨min bits.toNat (budget t u - 1),by unfold budget; omega⟩

theorem unpack_pack (fits : budget t u ≤ 2^w) (tag : Fin (budget t u)) :
    unpackBits t u (pack fits tag) = tag := by
  apply Fin.ext
  simp only [unpackBits,pack,BitVec.toNat_ofFin,Fin.coe_castLE]
  have := tag.isLt
  omega

variable {p : BlockProgram high t} {early : 60 ≤ t}

def Bits (before : Directory p early) (u w : Nat) : Prop :=
  ∃ save : Input → BitVec w, Supports before u save

theorem bits_to_alphabet (before : Directory p early) (ok : Bits before u w) :
    Suffices before u (2^w) := by
  obtain ⟨save,reads⟩ := ok
  refine ⟨fun input => (save input).toFin,?_⟩
  intro rule v lo hi
  obtain ⟨decode,valid⟩ := reads rule v lo hi
  exact ⟨fun i width j => decode i width (BitVec.ofFin j),fun input past future offset =>
    valid input past future offset⟩

theorem bits_sufficient (before : Directory p early) (fits : budget t u ≤ 2^w) :
    Bits before u w := by
  refine ⟨fun input => pack fits (store t u input),?_⟩
  intro rule v lo hi
  obtain ⟨decode,valid⟩ := supports_store before u rule v lo hi
  refine ⟨fun i width bits => decode i width (unpackBits t u bits),?_⟩
  intro input past future offset
  dsimp only
  rw [unpack_pack]
  exact valid input past future offset

/-- The shared observation codec is within three bits of the best
    arbitrary deterministic reader at every sufficiently long horizon. -/
theorem three_bits (before : Directory p early) (gap : 56 ≤ u-t) (possible : Bits before u w) :
    budget t u ≤ 2^(w+3) :=
  within_three_bits before gap (bits_to_alphabet before possible)

end CVLab.FrontSixth.History.ActionRank.Horizon

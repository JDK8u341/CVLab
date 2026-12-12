import CVLab.FrontSixthActionCodec

namespace CVLab.FrontSixth.History.ActionRank.Directory

variable {program : BlockProgram high t} {late : 60 ≤ t}

/-- Reading the size of a prepared directory never rebuilds its boundary. -/
def size (dir : Directory program late) : Nat :=
  BoundaryPhase.countFrom high t dir.entries.toArray.size

theorem size_exact (dir : Directory program late) : dir.size = count program late := by
  rw [size,Vector.size_toArray]
  rfl

def bits (dir : Directory program late) : Nat :=
  (dir.size-1).log2+1

theorem fits_iff (dir : Directory program late) (w : Nat) :
    dir.bits ≤ w ↔ count program late ≤ 2^w := by
  have bound : 1 < count program late := by
    unfold count
    omega
  rw [bits,size_exact]
  change (count program late-1).log2 < w ↔ _
  rw [Nat.log2_lt (by omega : count program late-1 ≠ 0)]
  omega

/-- Pack at any sufficient width, including the exact minimum. -/
def pack (dir : Directory program late) (fits : dir.bits ≤ w)
    (i : Fin (count program late)) : BitVec w :=
  BitVec.ofFin (Fin.castLE ((dir.fits_iff w).mp fits) i)

/-- Validate external data before treating it as a closed action. -/
def unpack? (dir : Directory program late) (word : BitVec w) : Option (Fin (count program late)) :=
  if ok : word.toNat < dir.size then some ⟨word.toNat,by rwa [← dir.size_exact]⟩ else none

theorem unpack_pack (dir : Directory program late) (fits : dir.bits ≤ w)
    (i : Fin (count program late)) : dir.unpack? (dir.pack fits i) = some i := by
  have valid : i.val < dir.size := by rw [dir.size_exact]; exact i.isLt
  simp only [unpack?,pack,BitVec.toNat_ofFin,Fin.coe_castLE,dif_pos valid]

theorem unpack_none_iff (dir : Directory program late) (word : BitVec w) :
    dir.unpack? word = none ↔ count program late ≤ word.toNat := by
  unfold unpack?
  split
  · rename_i test
    rw [dir.size_exact] at test
    exact ⟨fun impossible => (nomatch impossible),fun ge => False.elim (by omega)⟩
  · rename_i test
    rw [dir.size_exact] at test
    exact ⟨fun _ => by omega,fun _ => rfl⟩

/-- The exact bit cost of a reusable action under arbitrary deterministic
    readout. Unused bit patterns may be assigned any fixed semantics. -/
theorem bit_budget_iff (dir : Directory program late) (w : Nat) :
    (∃ (encode : Input → BitVec w)
       (decode : BitVec w → (Int → Bool) → (Int → Bool) → Nat → Response),
       Correct high t encode decode) ↔ dir.bits ≤ w := by
  constructor
  · rintro ⟨encode,decode,valid⟩
    apply (dir.fits_iff w).mpr
    apply dir.finite_lower (fun input => (encode input).toFin) (fun i => decode (BitVec.ofFin i))
    intro input past future offset
    exact valid input past future offset
  · intro fits
    refine ⟨fun input => dir.pack fits (dir.encode input),
      fun word => dir.decode ((dir.unpack? word).getD (dir.encode [])),?_⟩
    intro input past future offset
    simp only [unpack_pack,Option.getD_some]
    exact dir.correct input past future offset

end CVLab.FrontSixth.History.ActionRank.Directory

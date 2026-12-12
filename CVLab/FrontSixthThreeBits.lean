import CVLab.FrontSixthThreePhases

namespace CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

private def points : List (Bool × Fin 4 × Fin 7) :=
  [(false,1,0), (false,1,2), (false,1,3), (false,1,4), (false,1,5),
   (true,1,0), (true,1,1), (false,2,0), (false,2,1),
   (true,2,0), (true,2,1), (false,3,0)]

/-- Rule, phase and offset in increasing order of the bit weights in
    the twelve-bit sixth-line observation. -/
def point3 (i : Fin 12) : Bool × Fin 4 × Fin 7 := points[i.val]'i.isLt

def bit3 (x : Nat) (i : Fin 12) : Bool := x.testBit i.val

private def packBits : List Bool → Nat
  | [] => 0
  | b :: tail => b.toNat + 2 * packBits tail

private theorem packBits_eq (bits : List Bool) (i : Nat) (inside : i < bits.length) :
    (packBits bits).testBit i = bits[i] := by
  induction bits generalizing i with
  | nil => contradiction
  | cons b tail ih =>
    rw [packBits]
    have bound := b.toNat_le
    cases i with
    | zero =>
      rw [List.getElem_cons_zero,Nat.testBit_zero,show (b.toNat + 2*packBits tail)%2 = b.toNat by omega]
      cases b <;> rfl
    | succ i =>
      rw [Nat.testBit_succ,show (b.toNat + 2*packBits tail)/2 = packBits tail by omega,
        List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ inside)

private def readPoint (w : Bool → Fin 4 → Vector Response 7) (p : Bool × Fin 4 × Fin 7) : Bool :=
  (w p.1 p.2.1)[p.2.2.val].2

private theorem packed (w : Bool → Fin 4 → Vector Response 7) :
    sample3 w = packBits (points.map (readPoint w)) := by
  simp only [sample3,points,List.map_cons,List.map_nil,packBits,readPoint]
  omega

theorem bit3_eq (w : Bool → Fin 4 → Vector Response 7) (i : Fin 12) :
    bit3 (sample3 w) i = (w (point3 i).1 (point3 i).2.1)[(point3 i).2.2.val].2 := by
  rw [bit3,packed,packBits_eq _ _ (by rw [List.length_map]; exact i.isLt),List.getElem_map]
  rfl

theorem sample3_ext {w u : Bool → Fin 4 → Vector Response 7}
    (same : ∀ i, bit3 (sample3 w) i = bit3 (sample3 u) i) : sample3 w = sample3 u := by
  rw [packed,packed]
  apply congrArg packBits
  apply List.map_congr_left
  intro p member
  obtain ⟨j,inside,rfl⟩ := List.mem_iff_getElem.mp member
  have result := same ⟨j,inside⟩
  rw [bit3_eq,bit3_eq] at result
  exact result

end CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Reset

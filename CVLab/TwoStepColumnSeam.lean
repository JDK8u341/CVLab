import CVLab.CausalColumnSeam

namespace CVLab.CausalColumnSeam

private def probe (pattern : Nat) : Config := fun p =>
  if 0 ≤ p.1 ∧ p.1 ≤ 3 ∧ -2 ≤ p.2 ∧ p.2 ≤ 2 then
    pattern.testBit (5*p.1.toNat+(p.2+2).toNat) else false

private def tests (high : Bool) : Vector (Vector Nat 3) 3 :=
  if high then #v[#v[478,509,477],#v[4238,1019,34876],#v[463,983,471]]
  else #v[#v[405,3032,790],#v[205,244,33852],#v[213,1507,109]]

private def expected (high : Bool) : Vector (Vector Nat 3) 3 :=
  if high then #v[#v[1,2,4],#v[1,13,8],#v[1,2,4]]
  else #v[#v[14,13,7],#v[14,12,8],#v[14,2,7]]

private def basicRule (high : Bool) : Rule := if high then highLife else life

private def localCount (p : BitVec 5) (j : Fin 3) : Fin 4 :=
  ⟨ContiguousSeam.signature p j,by
    unfold ContiguousSeam.signature tripleCount
    generalize p.getLsbD j.val = a
    generalize p.getLsbD (j.val+1) = b
    generalize p.getLsbD (j.val+2) = c
    cases a <;> cases b <;> cases c <;> decide⟩

private def localResponse (high : Bool) (seam : BitVec 5) (pattern : Nat) : Bool :=
  readout (basicRule high) 1 (signal (height := 1) (delay := 1) seam) (probe pattern) 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 5000 in
private theorem probes_replay (high : Bool) (relative test : Fin 3) (seam : BitVec 5) :
    localResponse high seam ((tests high).get relative |>.get test) =
      ((expected high).get relative |>.get test).testBit (localCount seam relative).val := by
  have checked : ∀ (h : Bool) (r s : Fin 3) (p : Fin 32),
      localResponse h (BitVec.ofFin p) ((tests h).get r |>.get s) =
        ((expected h).get r |>.get s).testBit (localCount (BitVec.ofFin p) r).val := by
    decide +kernel
  exact checked high relative test seam.toFin

private theorem separates_counts (high : Bool) (j : Fin 3) (a b : Fin 4)
    (agree : ∀ s : Fin 3, ((expected high).get j |>.get s).testBit a.val =
      ((expected high).get j |>.get s).testBit b.val) : a = b :=
  (by decide +kernel : ∀ (h : Bool) (i : Fin 3) (c d : Fin 4),
      (∀ s : Fin 3, ((expected h).get i |>.get s).testBit c.val =
        ((expected h).get i |>.get s).testBit d.val) → c = d) high j a b agree

/-- At distance two every local triple count can be recovered by exterior
    tests. The same counts suffice to preserve all simultaneous outputs. -/
theorem two_step_code_iff (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {height : Nat} (positive : 0 < height) {Code : Type} (encode : Port height 1 → Code) :
    ExactCutCode (bankAccepts rule 1) (bankAccepts rule 1) encode ↔
      ∀ a b, encode a = encode b → ∀ i, ContiguousSeam.signature a i = ContiguousSeam.signature b i := by
  have supportedFlag : ∃ high : Bool, rule = basicRule high := by
    rcases supported with rfl | rfl
    · exact ⟨false,rfl⟩
    · exact ⟨true,rfl⟩
  obtain ⟨high,rfl⟩ := supportedFlag
  apply exact_of_row_separation (basicRule high) 1 _ positive encode
  intro a b preserved j
  have same : localCount a j = localCount b j := by
    apply separates_counts high j
    intro test
    let pattern := (tests high).get j |>.get test
    have around : localResponse high a pattern = localResponse high b pattern := preserved (probe pattern)
    exact (probes_replay high j test _).symm.trans (around.trans (probes_replay high j test _))
  exact congrArg Fin.val same

theorem two_step_bits_lower (rule : Rule) (supported : rule = life ∨ rule = highLife) (height m : Nat)
    (positive : 0 < height) (encode : Port height 1 → Fin (2^m))
    (exact : ExactCutCode (bankAccepts rule 1) (bankAccepts rule 1) encode) : height+4 ≤ m :=
  ContiguousSeam.contiguous_bits_lower rule supported (height+2) m (by omega) encode
    ((ContiguousSeam.exact_code_iff rule supported _).mpr ((two_step_code_iff rule supported positive _).mp exact))

end CVLab.CausalColumnSeam

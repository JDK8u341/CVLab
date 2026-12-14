import CVLab.PlanarIndexGrid
import CVLab.MiddleRowInterface

namespace CVLab.PlanarIndex

open PlanarRaster

/-- Left half-plane configurations supported inside the finite rectangle
    [-24*K, -1] × [0, 16*H). -/
def SupportedLeft (H K : Nat) (L : Config) : Prop :=
  ∀ p, L p = true → -(24*(K : Int)) ≤ p.1 ∧ p.1 < 0 ∧ 0 ≤ p.2 ∧ p.2 < 16*(H : Int)

/-- Right half-plane contexts with at most `limit` live cells, all in x ≥ 0. -/
def SparseRight (limit : Nat) (R : Config) : Prop :=
  ∃ cells : List Point, cells.length ≤ limit ∧ (∀ p ∈ cells, 0 ≤ p.1) ∧ R = finitePattern cells

/-- A static context-independent summary of the left half-plane suffices
    for seam readouts at T = 48*K against sparse right-hand contexts. -/
def SeamSummary (high : Bool) (H K N : Nat) (encode : Config → Fin N) : Prop :=
  ∀ L₁ L₂, SupportedLeft H K L₁ → SupportedLeft H K L₂ → encode L₁ = encode L₂ →
    ∀ R, SparseRight 19 R → ∀ y : Int,
      evolve (rasterRule high) (48*K) (joinCols 0 L₁ R) (0,y) =
      evolve (rasterRule high) (48*K) (joinCols 0 L₂ R) (0,y)

/-- Even narrower requirement when H = 1: only a single fixed seam cell
    (0, 10) at the single fixed generation T = 48*K must be determined. -/
def SingleCellSummary (high : Bool) (K N : Nat) (encode : Config → Fin N) : Prop :=
  ∀ L₁ L₂, SupportedLeft 1 K L₁ → SupportedLeft 1 K L₂ → encode L₁ = encode L₂ →
    ∀ R, SparseRight 19 R →
      evolve (rasterRule high) (48*K) (joinCols 0 L₁ R) (0,10) =
      evolve (rasterRule high) (48*K) (joinCols 0 L₂ R) (0,10)

/-- Unpack an index in Fin (2^(H*K)) into an H×K Boolean matrix. -/
def decodeMatrix (H K : Nat) (code : Fin (2^(H*K))) : Fin H → Fin K → Bool :=
  fun j k => code.val.testBit (j.val*K + k.val)

theorem decodeMatrix_injective (H K : Nat) (a b : Fin (2^(H*K)))
    (same : decodeMatrix H K a = decodeMatrix H K b) : a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases small : i < H*K
  · have hK : 0 < K := by
      cases K with
      | zero => simp at small
      | succ _ => exact Nat.succ_pos _
    have hj : i / K < H := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact small)
    have hk : i % K < K := Nat.mod_lt i hK
    have hbit := congrFun (congrFun same ⟨i / K, hj⟩) ⟨i % K, hk⟩
    have recon : (i / K)*K + i % K = i := by
      rw [Nat.mul_comm]
      exact Nat.div_add_mod i K
    simpa only [decodeMatrix,recon] using hbit
  · have ha : a.val < 2^i := Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    have hb : b.val < 2^i := Nat.lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow ha,Nat.testBit_lt_two_pow hb]

theorem probe_sparseRight (high : Bool) {H K : Nat} (j : Fin H) (k : Fin K) :
    SparseRight 19 (probe high j k) :=
  ⟨probePoints high j k,probePoints_length high j k,
    fun p mem => (probePoints_right high j k p mem).1,(probePoints_exact high j k).symm⟩

/-- Every static context-independent summary of the left half-plane
    requires at least 2^(H*K) states (area-law scaling in height × time),
    for both Life and HighLife, even against right contexts of ≤ 19 cells. -/
theorem summary_states_lower (high : Bool) (H K N : Nat) (encode : Config → Fin N)
    (ok : SeamSummary high H K N encode) : 2^(H*K) ≤ N := by
  apply finCode_card_le (fun code => encode (grid high H K (decodeMatrix H K code)))
  intro a b same
  apply decodeMatrix_injective H K
  funext j k
  have eq := ok _ _ (grid_left high H K _) (grid_left high H K _) same
    (probe high j k) (probe_sparseRight high j k) (16*(j.val : Int)+10)
  rw [grid_readout_uniform,grid_readout_uniform] at eq
  exact eq

/-- Fixed-length bitstring version: at least H*K bits are required. -/
theorem summary_bits_lower (high : Bool) (H K b : Nat) (encode : Config → BitVec b)
    (ok : ∀ L₁ L₂, SupportedLeft H K L₁ → SupportedLeft H K L₂ → encode L₁ = encode L₂ →
      ∀ R, SparseRight 19 R → ∀ y : Int,
        evolve (rasterRule high) (48*K) (joinCols 0 L₁ R) (0,y) =
        evolve (rasterRule high) (48*K) (joinCols 0 L₂ R) (0,y)) :
    H*K ≤ b := by
  have powBound : 2^(H*K) ≤ 2^b :=
    summary_states_lower high H K (2^b) (fun L => (encode L).toFin) fun L₁ L₂ h₁ h₂ eq =>
      ok L₁ L₂ h₁ h₂ (BitVec.eq_of_toFin_eq eq)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powBound

/-- Even determining a single fixed cell (0, 10) at the single fixed
    generation T = 48*K requires at least 2^K states (K bits). -/
theorem single_cell_states_lower (high : Bool) (K N : Nat) (encode : Config → Fin N)
    (ok : SingleCellSummary high K N encode) : 2^K ≤ N := by
  rw [show K = 1*K by omega]
  apply finCode_card_le (fun code => encode (grid high 1 K (decodeMatrix 1 K code)))
  intro a b same
  apply decodeMatrix_injective 1 K
  funext j k
  have hj : j = ⟨0,by decide⟩ := Fin.ext (by omega)
  subst hj
  let j0 : Fin 1 := ⟨0,by decide⟩
  have eq := ok _ _ (grid_left high 1 K _) (grid_left high 1 K _) same
    (probe high j0 k) (probe_sparseRight high j0 k)
  have r1 := grid_readout_uniform high 1 K (decodeMatrix 1 K a) j0 k
  have r2 := grid_readout_uniform high 1 K (decodeMatrix 1 K b) j0 k
  simpa [j0] using r1.symm.trans (eq.trans r2)

theorem single_cell_bits_lower (high : Bool) (K b : Nat) (encode : Config → BitVec b)
    (ok : ∀ L₁ L₂, SupportedLeft 1 K L₁ → SupportedLeft 1 K L₂ → encode L₁ = encode L₂ →
      ∀ R, SparseRight 19 R →
        evolve (rasterRule high) (48*K) (joinCols 0 L₁ R) (0,10) =
        evolve (rasterRule high) (48*K) (joinCols 0 L₂ R) (0,10)) :
    K ≤ b := by
  have powBound : 2^K ≤ 2^b :=
    single_cell_states_lower high K (2^b) (fun L => (encode L).toFin) fun L₁ L₂ h₁ h₂ eq =>
      ok L₁ L₂ h₁ h₂ (BitVec.eq_of_toFin_eq eq)
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp powBound

/-- Pack b Boolean features into a b-bit word. -/
def packBits : {b : Nat} → (Fin b → Bool) → BitVec b
  | 0, _ => 0#0
  | b+1, f => BitVec.cons (f ⟨b, Nat.lt_succ_self b⟩)
      (packBits fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)

theorem packBits_getLsbD : ∀ {b : Nat} (f : Fin b → Bool) (i : Fin b),
    (packBits f).getLsbD i.val = f i
  | 0, _, i => Fin.elim0 i
  | b+1, f, i => by
    rw [packBits,BitVec.getLsbD_cons]
    by_cases eq : i.val = b
    · rw [if_pos eq]
      exact congrArg f (Fin.ext eq.symm)
    · rw [if_neg eq]
      exact packBits_getLsbD (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, by omega⟩

/-- Any b-feature representation (GF(2)-linear, polynomial, or arbitrary)
    of the left half-plane from which seam readouts can be recovered
    requires at least H*K features. -/
theorem feature_dimension_lower (high : Bool) (H K b : Nat) (phi : Config → Fin b → Bool)
    (ok : ∀ L₁ L₂, SupportedLeft H K L₁ → SupportedLeft H K L₂ → phi L₁ = phi L₂ →
      ∀ R, SparseRight 19 R → ∀ y : Int,
        evolve (rasterRule high) (48*K) (joinCols 0 L₁ R) (0,y) =
        evolve (rasterRule high) (48*K) (joinCols 0 L₂ R) (0,y)) :
    H*K ≤ b := by
  apply summary_bits_lower high H K b (fun L => packBits (phi L))
  intro L₁ L₂ h₁ h₂ eq
  apply ok L₁ L₂ h₁ h₂
  funext i
  have hget := congrArg (fun v : BitVec b => v.getLsbD i.val) eq
  simpa only [packBits_getLsbD] using hget

/-- Contrast: with interactive / queryable access where the right-hand
    address (j, k) is supplied first, a single-bit reply suffices.
    This lower bound does not rule out interactive access or sparse
    fast-forwarding. -/
theorem interactive_one_bit_reply (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) :
    let reply : Bool := bits j k
    evolve (rasterRule high) (48*K) (joinCols 0 (grid high H K bits) (probe high j k))
      (0,16*(j.val : Int)+10) = reply :=
  grid_readout_uniform high H K bits j k

/-- Exactness on the packed H×K family itself: H*K bits are both
    necessary and sufficient for context-independent prediction on the
    family of packed grids. -/
private def matrixAt {H K : Nat} (bits : Fin H → Fin K → Bool) (idx : Fin (H*K)) : Bool :=
  have hK : 0 < K := by
    cases K with
    | zero => have := idx.isLt; simp at this
    | succ _ => exact Nat.succ_pos _
  bits ⟨idx.val / K, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm H K))⟩
    ⟨idx.val % K, Nat.mod_lt idx.val hK⟩

def encodeMatrix (H K : Nat) (bits : Fin H → Fin K → Bool) : BitVec (H*K) :=
  packBits (matrixAt bits)

theorem encodeMatrix_read (high : Bool) (H K : Nat) (bits : Fin H → Fin K → Bool)
    (j : Fin H) (k : Fin K) :
    (encodeMatrix H K bits).getLsbD (j.val*K + k.val) =
      evolve (rasterRule high) (48*K) (joinCols 0 (grid high H K bits) (probe high j k))
        (0,16*(j.val : Int)+10) := by
  rw [grid_readout_uniform]
  have hK : 0 < K := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
  have bound : j.val*K + k.val < H*K := by
    have h1 := Nat.mul_le_mul_right K (show j.val + 1 ≤ H by omega)
    rw [Nat.add_mul,Nat.one_mul] at h1
    omega
  rw [encodeMatrix,packBits_getLsbD (matrixAt bits) ⟨j.val*K + k.val, bound⟩,matrixAt]
  congr 1
  · apply Fin.ext
    change (j.val*K + k.val) / K = j.val
    rw [Nat.mul_comm j.val K,Nat.mul_add_div hK,Nat.div_eq_of_lt k.isLt,Nat.add_zero]
  · apply Fin.ext
    change (j.val*K + k.val) % K = k.val
    rw [Nat.mul_comm j.val K,Nat.mul_add_mod,Nat.mod_eq_of_lt k.isLt]

end CVLab.PlanarIndex

import CVLab.BlankWestProfileCode
import CVLab.AllTimeColumnSeam

namespace CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

def blankPort (height radius : Nat) : Port height radius := fun _ => false

def pulsePort (height radius : Nat) : Port height radius := fun i => i.val == radius

theorem blank_pulse_differ_one (height radius : Nat) (i : Fin (height+2*radius)) :
    blankPort height radius i ≠ pulsePort height radius i ↔ i.val = radius := by
  simp [blankPort,pulsePort,beq_iff_eq]

private theorem stretch_blank (height radius : Nat) :
    stretch (blankPort height radius) (-(radius : Int)) = fun _ => false := by
  funext y
  simp [stretch,blankPort]

private theorem stretch_pulse (height radius : Nat) (positive : 0 < radius) :
    stretch (pulsePort height radius) (-(radius : Int)) = fun y => decide (y = 0) := by
  funext y
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro lit
    obtain ⟨i,whereAt,actual⟩ := stretch_lit _ _ _ lit
    have tag : i.val = radius := beq_iff_eq.mp actual
    omega
  · rintro rfl
    let i : Fin (height+2*radius) := ⟨radius,by omega⟩
    have address : (-(radius : Int)+(i.val : Int)) = 0 := by dsimp [i]; omega
    rw [← address,stretch_at]
    exact beq_self_eq_true _

/-- A single live input and blank input give the same entire blank
    observation profile at any positive radius. -/
theorem blank_pulse_profile (height radius : Nat) (positive : 0 < radius) :
    profile (blankPort height radius) = profile (pulsePort height radius) := by
  funext i
  unfold profile
  rw [stretch_blank,stretch_pulse height radius positive]
  apply Bool.eq_iff_iff.mpr
  simp only [erode_exact,decide_eq_true_eq]
  constructor
  · intro no
    have impossible := no (i.val : Int) (by omega) (by omega)
    contradiction
  · intro filled
    have before := filled ((i.val : Int)-(radius : Int)) (Int.le_refl _) (by omega)
    have after := filled ((i.val : Int)+(radius : Int)) (by omega) (Int.le_refl _)
    omega

theorem blank_pulse_code (height radius : Nat) (positive : 0 < radius) :
    encodeProfile (blankPort height radius) = encodeProfile (pulsePort height radius) := by
  apply Fin.ext
  change rankWithTable (2*radius) height none (profile (blankPort height radius)) =
    rankWithTable (2*radius) height none (profile (pulsePort height radius))
  rw [blank_pulse_profile height radius positive]

def completedRead (high : Bool) (delay : Nat) (port : Port height (delay+1))
    (east : Int → QuietProbe.Row) (row : Fin height) : Bool :=
  CausalColumnSeam.readout (probeRule high) delay (stretch port (-((delay+1 : Nat) : Int)))
    (QuietProbe.exterior east) (row.val : Int)

private def restrictRows (radius : Nat) (east : Int → QuietProbe.Row) (y : Int) : QuietProbe.Row :=
  if -(radius : Int) ≤ y ∧ y ≤ (radius : Int) then east y else 0

private theorem restrict_read (high : Bool) (delay : Nat) (line : Int → Bool) (east : Int → QuietProbe.Row) :
    CausalColumnSeam.readout (probeRule high) delay line (QuietProbe.exterior (restrictRows (delay+1) east)) 0 =
      CausalColumnSeam.readout (probeRule high) delay line (QuietProbe.exterior east) 0 := by
  unfold CausalColumnSeam.readout
  apply evolve_local
  intro p near
  have fit : -((delay+1 : Nat) : Int) ≤ p.2 ∧ p.2 ≤ ((delay+1 : Nat) : Int) := by omega
  change selectSites _ _ (QuietProbe.exterior (restrictRows (delay+1) east)) p =
    selectSites _ _ (QuietProbe.exterior east) p
  simp only [selectSites,QuietProbe.exterior,restrictRows,if_pos fit]

/-- The quiet quotient depends on the blank continuation certificate.
    A common finite eastern completion separates the very same codes
    at every positive time in both physical rules. -/
theorem shared_east_distinguishes (high : Bool) (height delay : Nat) (nonempty : 0 < height) :
    ∃ east : Int → QuietProbe.Row,
      (∀ y, y < -((delay+1 : Nat) : Int) ∨ ((delay+1 : Nat) : Int) < y → east y = 0) ∧
      encodeProfile (blankPort height (delay+1)) = encodeProfile (pulsePort height (delay+1)) ∧
      completedRead high delay (pulsePort height (delay+1)) east ⟨0,nonempty⟩ = true ∧
      completedRead high delay (blankPort height (delay+1)) east ⟨0,nonempty⟩ = false := by
  let lit := stretch (pulsePort height (delay+1)) (-((delay+1 : Nat) : Int))
  let empty := stretch (blankPort height (delay+1)) (-((delay+1 : Nat) : Int))
  have countsDiffer : verticalCount lit 0 ≠ verticalCount empty 0 := by
    dsimp only [lit,empty]
    rw [stretch_pulse _ _ (by omega),stretch_blank]
    decide +kernel
  obtain ⟨east,read1,read0⟩ := QuietProbe.distinct_readout high delay 0 lit empty 0 (by omega) (by omega) countsDiffer
  refine ⟨restrictRows (delay+1) east,?_,blank_pulse_code height (delay+1) (by omega),?_,?_⟩
  · intro y past
    unfold restrictRows
    rw [if_neg (by omega)]
  · change CausalColumnSeam.readout (probeRule high) delay lit (QuietProbe.exterior (restrictRows (delay+1) east)) 0 = true
    rw [restrict_read,read1]
  · change CausalColumnSeam.readout (probeRule high) delay empty (QuietProbe.exterior (restrictRows (delay+1) east)) 0 = false
    rw [restrict_read,read0]

private def seamBits (port : CausalColumnSeam.Port height delay) : Port height (delay+1) :=
  fun i => port.getLsbD i.val

private def packBits (port : Port height (delay+1)) : CausalColumnSeam.Port height delay :=
  (BitVec.ofBoolListLE (List.ofFn port)).cast (by simp)

private theorem seamBits_pack (port : Port height (delay+1)) : seamBits (packBits port) = port := by
  funext i
  simp only [seamBits,packBits,BitVec.getLsbD_cast,BitVec.getLsb_ofBoolListLE,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos i.isLt,Option.getD_some]

private theorem seamBits_signal (port : CausalColumnSeam.Port height delay) :
    stretch (seamBits port) (-((delay+1 : Nat) : Int)) = CausalColumnSeam.signal port := by
  funext y
  unfold stretch CausalColumnSeam.signal ContiguousSeam.signal
  simp only [show y - -((delay+1 : Nat) : Int) = y+(delay : Int)+1 by omega]
  by_cases left : -1 ≤ y+(delay : Int)
  · have nonnegative : 0 ≤ y+(delay : Int)+1 := by omega
    rw [if_pos left]
    by_cases within : (y+(delay : Int)+1).toNat < height+2*(delay+1)
    · rw [dif_pos ⟨nonnegative,within⟩]
      rfl
    · rw [dif_neg (by omega)]
      exact (BitVec.getLsbD_ge port _ (by omega)).symm
  · rw [if_neg left,dif_neg (by omega)]

/-- A code that works with arbitrary eastern completions must preserve
    every requested row under each common completion. -/
def KeepsCompletions (rule : Rule) (delay : Nat) {Code : Type}
    (encode : Port height (delay+1) → Code) : Prop :=
  ∀ a b, encode a = encode b → ∀ (outside : Config) (row : Fin height),
    CausalColumnSeam.readout rule delay (stretch a (-((delay+1 : Nat) : Int))) outside (row.val : Int) =
      CausalColumnSeam.readout rule delay (stretch b (-((delay+1 : Nat) : Int))) outside (row.val : Int)

/-- The exact arbitrary-completion bit budget, stated on the same
    input type as the blank-profile code. -/
theorem completion_bits_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (height delay bits : Nat) (positive : 0 < height) :
    (∃ encode : Port height (delay+1) → Fin (2^bits), KeepsCompletions rule delay encode) ↔
      CausalColumnSeam.minimumBits height delay ≤ bits := by
  have budget := CausalColumnSeam.minimum_bits_exact rule supported height delay positive
  constructor
  · rintro ⟨encode,keeps⟩
    let oldEncode (p : CausalColumnSeam.Port height delay) := encode (seamBits p)
    apply budget.2 bits oldEncode
    apply (CausalColumnSeam.bank_code_iff ..).mpr
    intro a b same outside i
    have preserved := keeps (seamBits a) (seamBits b) same outside i
    rw [seamBits_signal,seamBits_signal] at preserved
    exact preserved
  · intro enough
    obtain ⟨old,valid⟩ := budget.1
    let fits := Nat.pow_le_pow_right (show 0 < 2 by decide) enough
    refine ⟨fun port => (old (packBits port)).castLE fits,?_⟩
    intro a b same outside i
    have codes : old (packBits a) = old (packBits b) :=
      Fin.ext (congrArg (fun code : Fin (2^bits) => code.val) same)
    have preserved := (CausalColumnSeam.bank_code_iff ..).mp valid (packBits a) (packBits b) codes outside i
    rw [← seamBits_signal,← seamBits_signal,seamBits_pack,seamBits_pack] at preserved
    exact preserved

end CVLab.CausalColumnSeam.ExteriorCut.ColumnProfile

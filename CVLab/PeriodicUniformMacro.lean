import CVLab.PeriodicUniformLayer

namespace CVLab.PeriodicColumns

private def blockPhaseBit (odd : Bool) (residue : Int) : Bool :=
  if odd then decide (residue < 3) else decide (residue = 0)

/-- Each block occupies four consecutive levels in the moving frame.
At an even age it occupies just the first level. At an odd age a
live block occupies the first three levels. -/
def uniformBlockBand (odd : Bool) (blocks : Int → Bool) (depth : Int) : Bool :=
  blockPhaseBit odd (depth%4) && blocks (depth/4)

/-- One block update acts on the block and its predecessor. -/
def uniformBlockStep (high : Bool) (blocks : Int → Bool) (j : Int) : Bool :=
  if high then blocks (j-1) || blocks j else Bool.xor (blocks (j-1)) (blocks j)

theorem uniformBlockBand_step (high odd : Bool) (blocks : Int → Bool) (d : Int) :
    uniformLocal high (uniformBlockBand odd blocks (d-2))
      (uniformBlockBand odd blocks (d-1)) (uniformBlockBand odd blocks d) =
      uniformBlockBand (!odd) (if odd then uniformBlockStep high blocks else blocks) d := by
  let q := d/4
  let r := d%4
  have bounds : 0 ≤ r ∧ r < 4 := by dsimp [r]; omega
  have q₁ : (d-1)/4 = if r = 0 then q-1 else q := by dsimp [r,q]; split <;> omega
  have q₂ : (d-2)/4 = if r < 2 then q-1 else q := by dsimp [r,q]; split <;> omega
  have r₁ : (d-1)%4 = (r+3)%4 := by dsimp [r]; omega
  have r₂ : (d-2)%4 = (r+2)%4 := by dsimp [r]; omega
  simp only [uniformBlockBand,q₁,q₂,r₁,r₂,show d%4 = r by rfl,show d/4 = q by rfl]
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 by omega) with h | h | h | h
  all_goals
    rw [h]
    cases high <;> cases odd <;> cases prev : blocks (q-1) <;> cases here : blocks q <;>
      simp [blockPhaseBit,uniformLocal,uniformBlockStep,prev,here]

/-- Encode a row of block values into a horizontally uniform
configuration, with the translating frame made explicit. -/
def uniformBlockPlane (age : Nat) (odd : Bool) (blocks : Int → Bool) : Config :=
  uniformPlane (fun y => uniformBlockBand odd blocks (y+age))

theorem uniformBlockPlane_step (high odd : Bool) (age : Nat) (blocks : Int → Bool) :
    step (planarRule high) (uniformBlockPlane age odd blocks) =
      uniformBlockPlane (age+1) (!odd) (if odd then uniformBlockStep high blocks else blocks) := by
  unfold uniformBlockPlane
  rw [uniformStep_planar]
  funext p
  unfold uniformPlane uniformStep
  dsimp only
  have left : p.2-1+(age : Int) = p.2+((age+1 : Nat) : Int)-2 := by omega
  have mid : p.2+(age : Int) = p.2+((age+1 : Nat) : Int)-1 := by omega
  have right : p.2+1+(age : Int) = p.2+((age+1 : Nat) : Int) := by omega
  rw [left,mid,right]
  exact uniformBlockBand_step high odd blocks _

/-- At age 2q, the physical evolution is an exact block update of age q.
The identity holds for every assignment of block inputs on the infinite line. -/
theorem uniformBlockPlane_even (high : Bool) (blocks : Int → Bool) (q : Nat) :
    evolve (planarRule high) (2*q) (uniformBlockPlane 0 false blocks) =
      uniformBlockPlane (2*q) false (iterate (uniformBlockStep high) q blocks) := by
  induction q with
  | zero => rfl
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,evolve,evolve,ih,uniformBlockPlane_step]
    simp only [Bool.false_eq_true,if_false,Bool.not_false]
    rw [uniformBlockPlane_step]
    rfl

theorem uniformBlockPlane_odd (high : Bool) (blocks : Int → Bool) (q : Nat) :
    evolve (planarRule high) (2*q+1) (uniformBlockPlane 0 false blocks) =
      uniformBlockPlane (2*q+1) true (iterate (uniformBlockStep high) q blocks) := by
  rw [evolve,uniformBlockPlane_even,uniformBlockPlane_step]
  rfl

/-- The first cell of a block retains its value in either phase. -/
theorem uniformBlockPlane_read_anchor (age : Nat) (odd : Bool) (blocks : Int → Bool) (x j : Int) :
    uniformBlockPlane age odd blocks (x,4*j-age) = blocks j := by
  have eq : 4*j-(age : Int)+age = 4*j := by omega
  unfold uniformBlockPlane uniformPlane uniformBlockBand blockPhaseBit
  change ((if odd then decide ((4*j-(age : Int)+age)%4 < 3)
      else decide ((4*j-(age : Int)+age)%4 = 0)) && blocks ((4*j-(age : Int)+age)/4)) = _
  rw [eq,show (4*j)%4 = 0 by omega,show (4*j)/4 = j by omega]
  cases odd <;> rfl

theorem uniformBlockPlane_read_even (age : Nat) (blocks : Int → Bool) (x j : Int) :
    uniformBlockPlane age false blocks (x,4*j-age) = blocks j :=
  uniformBlockPlane_read_anchor age false blocks x j

theorem uniformBlockPlane_evolve (high : Bool) (blocks : Int → Bool) (age : Nat) :
    evolve (planarRule high) age (uniformBlockPlane 0 false blocks) =
      uniformBlockPlane age (age%2 == 1) (iterate (uniformBlockStep high) (age/2) blocks) := by
  let q := age/2
  by_cases even : age%2 = 0
  · have time : 2*q = age := by dsimp [q]; omega
    rw [even,show ((0 : Nat) == 1) = false by decide,← time]
    have recover : 2*q/2 = q := by omega
    rw [recover,uniformBlockPlane_even]
  · have odd : age%2 = 1 := by omega
    have time : 2*q+1 = age := by dsimp [q]; omega
    rw [odd,beq_self_eq_true,← time]
    have recover : (2*q+1)/2 = q := by omega
    rw [recover,uniformBlockPlane_odd]

def uniformBlockImpulse (j : Int) : Bool := j == 0

private theorem uniformBlockPlane_impulse (origin : Int) :
    uniformBlockPlane 0 false (fun j => uniformBlockImpulse (j-origin)) =
      rowSeed (4*origin) (fun _ => true) := by
  funext p
  simp only [uniformBlockPlane,uniformPlane,uniformBlockBand,blockPhaseBit,rowSeed,uniformBlockImpulse,Int.ofNat_zero,
    Int.add_zero,Bool.false_eq_true,if_false,Bool.and_true,Bool.and_eq_true,decide_eq_true_eq,
    beq_iff_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  omega

private theorem highBlock_impulse (q : Nat) :
    iterate (uniformBlockStep true) q uniformBlockImpulse = fun j => decide (0 ≤ j ∧ j ≤ (q : Int)) := by
  induction q with
  | zero =>
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [iterate,uniformBlockImpulse,beq_iff_eq,decide_eq_true_eq,Int.ofNat_zero]
    omega
  | succ n ih =>
    rw [iterate,ih]
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [uniformBlockStep,Bool.true_eq,if_true,Bool.or_eq_true,decide_eq_true_eq,Int.natCast_succ]
    omega

private def evenSpread (row : Int → Bool) (j : Int) : Bool :=
  decide (j%2 = 0) && row (j/2)

private def doubleSpread (row : Int → Bool) (j : Int) : Bool := row (j/2)

private theorem lifeBlock_evenSpread (row : Int → Bool) :
    uniformBlockStep false (evenSpread row) = doubleSpread row := by
  funext j
  by_cases even : j%2 = 0
  · have prev : (j-1)%2 = 1 := by omega
    simp [uniformBlockStep,evenSpread,doubleSpread,even,prev]
  · have prev : (j-1)%2 = 0 := by omega
    have same : (j-1)/2 = j/2 := by omega
    simp [uniformBlockStep,evenSpread,doubleSpread,even,prev,same]

private theorem lifeBlock_doubleSpread (row : Int → Bool) :
    uniformBlockStep false (doubleSpread row) = evenSpread (uniformBlockStep false row) := by
  funext j
  by_cases even : j%2 = 0
  · have prev : (j-1)/2 = j/2-1 := by omega
    simp [uniformBlockStep,evenSpread,doubleSpread,even,prev]
  · have same : (j-1)/2 = j/2 := by omega
    simp [uniformBlockStep,evenSpread,doubleSpread,even,same]

private theorem lifeBlock_impulse_even (q : Nat) :
    iterate (uniformBlockStep false) (2*q) uniformBlockImpulse =
      evenSpread (iterate (uniformBlockStep false) q uniformBlockImpulse) := by
  induction q with
  | zero =>
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [iterate,evenSpread,uniformBlockImpulse,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq]
    omega
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,iterate,iterate,ih,
      lifeBlock_evenSpread,lifeBlock_doubleSpread,iterate]

private theorem lifeBlock_impulse_odd (q : Nat) :
    iterate (uniformBlockStep false) (2*q+1) uniformBlockImpulse =
      doubleSpread (iterate (uniformBlockStep false) q uniformBlockImpulse) := by
  rw [iterate,lifeBlock_impulse_even,lifeBlock_evenSpread]

theorem submask_double (t j b : Nat) (bit : b < 2) :
    (j &&& (2*t+b) = j) ↔ ((j%2 = 0 ∨ b = 1) ∧ (j/2 &&& t) = j/2) := by
  have division := Nat.and_div_two_pow (a := j) (b := 2*t+b) (n := 1)
  have residue := Nat.and_mod_two_pow (a := j) (b := 2*t+b) (n := 1)
  simp only [Nat.pow_one,show (2*t+b)/2 = t by omega] at division
  simp only [Nat.pow_one,show (2*t+b)%2 = b by omega] at residue
  have low : (j%2 &&& b) = j%2 ↔ j%2 = 0 ∨ b = 1 := by
    rcases (show j%2 = 0 ∨ j%2 = 1 by omega) with r | r <;>
      rcases (show b = 0 ∨ b = 1 by omega) with s | s <;> rw [r,s] <;> decide
  constructor
  · intro same
    exact ⟨low.mp (residue.symm.trans (congrArg (· % 2) same)),
      division.symm.trans (congrArg (· / 2) same)⟩
  · rintro ⟨lo,hi⟩
    have eqLo := residue.trans (low.mpr lo)
    have eqHi := division.trans hi
    omega

/-- A block of the Life impulse is live exactly when the block index
is a bitwise submask of the number of two-step updates. -/
def readLifeBlock (t : Nat) (j : Int) : Bool :=
  if 0 ≤ j then decide ((j.toNat &&& t) = j.toNat) else false

private theorem readLifeBlock_double (t b : Nat) (bit : b < 2) (j : Int) :
    readLifeBlock (2*t+b) j = (decide (j%2 = 0 ∨ b = 1) && readLifeBlock t (j/2)) := by
  by_cases nonneg : 0 ≤ j
  · have half : 0 ≤ j/2 := by omega
    have div : (j/2).toNat = j.toNat/2 := by omega
    have mod : j%2 = 0 ↔ j.toNat%2 = 0 := by omega
    apply Bool.eq_iff_iff.mpr
    simp only [readLifeBlock,if_pos nonneg,if_pos half,Bool.and_eq_true,decide_eq_true_eq,div,
      submask_double t j.toNat b bit,mod]
  · have half : ¬ 0 ≤ j/2 := by omega
    simp only [readLifeBlock,if_neg nonneg,if_neg half,Bool.and_false]

theorem readLifeBlock_exact (t : Nat) :
    readLifeBlock t = iterate (uniformBlockStep false) t uniformBlockImpulse := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t = 0
    · subst t
      funext j
      by_cases origin : 0 ≤ j
      · apply Bool.eq_iff_iff.mpr
        simp only [readLifeBlock,if_pos origin,Nat.and_zero,decide_eq_true_eq,iterate,
          uniformBlockImpulse,beq_iff_eq]
        omega
      · simp only [readLifeBlock,if_neg origin,iterate,uniformBlockImpulse,
          beq_eq_false_iff_ne.mpr (show j ≠ 0 by omega)]
    · let q := t/2
      have less : q < t := by dsimp [q]; omega
      by_cases parity : t%2 = 0
      · have split : t = 2*q := by dsimp [q]; omega
        have formula : readLifeBlock (2*q) = evenSpread (readLifeBlock q) := by
          funext j
          have v := readLifeBlock_double q 0 (by decide) j
          simpa only [Nat.add_zero,evenSpread,show (0 : Nat) ≠ 1 by decide,or_false] using v
        rw [split,formula,ih q less,lifeBlock_impulse_even]
      · have split : t = 2*q+1 := by dsimp [q]; omega
        have formula : readLifeBlock (2*q+1) = doubleSpread (readLifeBlock q) := by
          funext j
          have v := readLifeBlock_double q 1 (by decide) j
          simpa only [true_or,or_true,decide_true,Bool.true_and,doubleSpread] using v
        rw [split,formula,ih q less,lifeBlock_impulse_odd]

private def readImpulseBlock (high : Bool) (q : Nat) (j : Int) : Bool :=
  if high then decide (0 ≤ j ∧ j ≤ (q : Int)) else readLifeBlock q j

private theorem readImpulseBlock_exact (high : Bool) (q : Nat) :
    readImpulseBlock high q = iterate (uniformBlockStep high) q uniformBlockImpulse := by
  cases high
  · exact readLifeBlock_exact q
  · exact (highBlock_impulse q).symm

/-- Read an entire uniformly live seed row at any age using one block
index and a time phase. Negative depths are handled by the block read. -/
def readUniformRow (high : Bool) (age : Nat) (depth : Int) : Bool :=
  uniformBlockBand (age%2 == 1) (readImpulseBlock high (age/2)) depth

theorem readUniformRow_planar (high : Bool) (age : Nat) (site : Point) :
    readUniformRow high age (site.2+age) =
      evolve (planarRule high) age (rowSeed 0 (fun _ => true)) site := by
  have seed : uniformBlockPlane 0 false uniformBlockImpulse = rowSeed 0 (fun _ => true) := by
    simpa only [Int.sub_zero,Int.mul_zero] using uniformBlockPlane_impulse 0
  let q := age/2
  by_cases even : age%2 = 0
  · have eq : age = 2*q := by dsimp [q]; omega
    have step := uniformBlockPlane_even high uniformBlockImpulse q
    rw [seed,← eq,← readImpulseBlock_exact] at step
    rw [step]
    change uniformBlockBand (age%2 == 1) (readImpulseBlock high q) (site.2+age) = _
    simp only [even,show ((0 : Nat) == 1) = false by decide]
    rfl
  · have eq : age = 2*q+1 := by dsimp [q]; omega
    have step := uniformBlockPlane_odd high uniformBlockImpulse q
    rw [seed,← eq,← readImpulseBlock_exact] at step
    rw [step]
    change uniformBlockBand (age%2 == 1) (readImpulseBlock high q) (site.2+age) = _
    simp only [show age%2 = 1 by omega,beq_self_eq_true]
    rfl

theorem readUniformRow_translate (high : Bool) (age : Nat) (origin : Int) (site : Point) :
    readUniformRow high age (site.2-origin+age) =
      evolve (planarRule high) age (rowSeed origin (fun _ => true)) site := by
  have seed : rowSeed origin (fun _ => true) = shift (0,origin) (rowSeed 0 (fun _ => true)) := by
    funext p
    simp only [rowSeed,shift,sub,Prod.snd,Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    omega
  rw [seed,evolve_shift]
  exact readUniformRow_planar high age (sub site (0,origin))


private theorem submask_single_bit (k q : Nat) :
    decide ((2^k &&& q) = 2^k) = q.testBit k := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro all
    have h := congrArg (fun n : Nat => n.testBit k) all
    simpa only [Nat.testBit_and,Nat.testBit_two_pow_self,Bool.true_and] using h
  · intro present
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases eq : i = k
    · subst i
      simp only [Nat.testBit_and,Nat.testBit_two_pow_self,present,Bool.true_and]
    · simp only [Nat.testBit_and,Nat.testBit_two_pow_of_ne (Ne.symm eq),Bool.false_and]

/-- At these depths the Life row reads a single digit of the clock.
Both the depth and the clock can be specified in binary. -/
theorem readUniformRow_time_bit (age k : Nat) :
    readUniformRow false age (4*(2^k : Nat)) = age.testBit (k+1) := by
  have div : ((4*(2^k : Nat) : Int)/4) = (2^k : Nat) := by omega
  have mod : (4*(2^k : Nat) : Int)%4 = 0 := by omega
  simp only [readUniformRow,uniformBlockBand,div,mod,readImpulseBlock,Bool.false_eq_true,if_false,
    readLifeBlock,if_pos (Int.ofNat_zero_le (2^k)),Int.toNat_ofNat,submask_single_bit,Nat.testBit_succ]
  cases (age%2 == 1) <;> simp [blockPhaseBit]


theorem readUniformRow_bit_period (k t : Nat) :
    readUniformRow false (t+2^(k+2)) (4*(2^k : Nat)) =
      readUniformRow false t (4*(2^k : Nat)) := by
  rw [readUniformRow_time_bit,readUniformRow_time_bit,Nat.add_comm t]
  exact Nat.testBit_two_pow_add_gt (by omega : k+1 < k+2) t

theorem readUniformRow_bit_period_lower (k p : Nat) (positive : 0 < p)
    (periodic : ∀ t, readUniformRow false (t+p) (4*(2^k : Nat)) =
      readUniformRow false t (4*(2^k : Nat))) : 2^(k+2) ≤ p := by
  let half := 2^(k+1)
  have two : (2^(k+2) : Nat) = half+half := by dsimp [half]; rw [Nat.pow_succ,Nat.mul_two]
  apply Nat.le_of_not_gt
  intro small
  by_cases below : p < half
  · have changeAt := periodic (half-p)
    rw [readUniformRow_time_bit,readUniformRow_time_bit,show half-p+p = half by omega] at changeAt
    have before : (half-p).testBit (k+1) = false := Nat.testBit_lt_two_pow (by omega)
    rw [Nat.testBit_two_pow_self,before] at changeAt
    contradiction
  · have changeAt := periodic 0
    rw [readUniformRow_time_bit,readUniformRow_time_bit,Nat.zero_add,Nat.zero_testBit] at changeAt
    have diff : (p-half).testBit (k+1) = false := Nat.testBit_lt_two_pow (by omega)
    rw [show p = half+(p-half) by omega,Nat.testBit_two_pow_add_eq,diff] at changeAt
    contradiction


end CVLab.PeriodicColumns

import CVLab.StencilHorizontalTrack
import CVLab.SeparatorTree

namespace CVLab.StencilCompletion

namespace Recontact

def rightNear (high : Bool) : Row5 := if high then 6 else 2
def rightCenter (high : Bool) : Row5 := if high then 28 else 6
def rightFar (high : Bool) : Row5 := if high then 16 else 0

def leftPins (seed : Config) : Prop :=
  inputColumn seed 0 (-2) = 3 ∧ inputColumn seed 0 (-1) = 11 ∧
    inputColumn seed 0 0 = 2 ∧ inputColumn seed 0 1 = 0

def rightPins (high : Bool) (seed : Config) : Prop :=
  inputColumn seed 0 3 = rightNear high ∧ inputColumn seed 0 4 = rightCenter high ∧
    inputColumn seed 0 5 = rightFar high ∧ inputColumn seed 0 6 = 0

def leftAllowed (high : Bool) (shared : Row5) : Bool := middleRow high 2 0 shared == 0
def rightAllowed (high : Bool) (shared : Row5) : Bool :=
  middleRow high shared (rightNear high) (rightCenter high) == 0

theorem left_window (high : Bool) (seed : Config) (pins : leftPins seed) :
    (timedCode high 1 (0,0) seed == 258) = leftAllowed high (inputColumn seed 0 2) := by
  obtain ⟨far,near,middle,last⟩ := pins
  rw [observeColumn258,observeColumn_local,observeColumn_local,observeColumn_local]
  change ((middleRow high (inputColumn seed 0 (-2)) (inputColumn seed 0 (-1)) (inputColumn seed 0 0) == 0) &&
    (middleRow high (inputColumn seed 0 (-1)) (inputColumn seed 0 0) (inputColumn seed 0 1) == 3) &&
    (middleRow high (inputColumn seed 0 0) (inputColumn seed 0 1) (inputColumn seed 0 2) == 0)) = _
  rw [far,near,middle,last]
  have a : middleRow high 3 11 2 = 0 := by cases high <;> decide +kernel
  have b : middleRow high 11 2 0 = 3 := by cases high <;> decide +kernel
  simp only [a,b,beq_self_eq_true,Bool.and_self,Bool.true_and,leftAllowed]

theorem right_window (high : Bool) (seed : Config) (pins : rightPins high seed) :
    (timedCode high 1 (4,0) seed == 258) = rightAllowed high (inputColumn seed 0 2) := by
  obtain ⟨first,middle,next,last⟩ := pins
  rw [observeColumn258,observeColumn_local,observeColumn_local,observeColumn_local]
  change ((middleRow high (inputColumn seed 0 2) (inputColumn seed 0 3) (inputColumn seed 0 4) == 0) &&
    (middleRow high (inputColumn seed 0 3) (inputColumn seed 0 4) (inputColumn seed 0 5) == 3) &&
    (middleRow high (inputColumn seed 0 4) (inputColumn seed 0 5) (inputColumn seed 0 6) == 0)) = _
  rw [first,middle,next,last]
  have a : middleRow high (rightNear high) (rightCenter high) (rightFar high) = 3 := by cases high <;> decide +kernel
  have b : middleRow high (rightCenter high) (rightFar high) 0 = 0 := by cases high <;> decide +kernel
  simp only [a,b,beq_self_eq_true,Bool.and_true,rightAllowed]

def leftAccepts (high : Bool) (seed : Config) : Prop :=
  leftPins seed ∧ (timedCode high 1 (0,0) seed == 258) = true

def rightAccepts (high : Bool) (seed : Config) : Prop :=
  rightPins high seed ∧ (timedCode high 1 (4,0) seed == 258) = true

theorem left_realizable (high : Bool) (shared : Row5) :
    (∃ seed, leftAccepts high seed ∧ inputColumn seed 0 2 = shared) ↔ leftAllowed high shared = true := by
  constructor
  · rintro ⟨seed,⟨pins,accepts⟩,same⟩
    rw [left_window high seed pins,same] at accepts
    exact accepts
  · intro yes
    let columns : List Row5 := [3,11,2,0,shared]
    let seed := layColumns 0 (-2) columns
    have read (i : Fin 5) := inputColumn_lay_at 0 (-2) columns i
    have pins : leftPins seed := ⟨read 0,read 1,read 2,read 3⟩
    have sharedAt : inputColumn seed 0 2 = shared := read 4
    exact ⟨seed,⟨pins,(left_window high seed pins).trans (sharedAt ▸ yes)⟩,sharedAt⟩

theorem right_realizable (high : Bool) (shared : Row5) :
    (∃ seed, rightAccepts high seed ∧ inputColumn seed 0 2 = shared) ↔ rightAllowed high shared = true := by
  constructor
  · rintro ⟨seed,⟨pins,accepts⟩,same⟩
    rw [right_window high seed pins,same] at accepts
    exact accepts
  · intro yes
    let columns : List Row5 := [shared,rightNear high,rightCenter high,rightFar high,0]
    let seed := layColumns 0 2 columns
    have read (i : Fin 5) := inputColumn_lay_at 0 2 columns i
    have pins : rightPins high seed := ⟨read 1,read 2,read 3,read 4⟩
    have sharedAt : inputColumn seed 0 2 = shared := read 0
    exact ⟨seed,⟨pins,(right_window high seed pins).trans (sharedAt ▸ yes)⟩,sharedAt⟩

theorem allowed_disjoint (high : Bool) (shared : Row5) :
    (leftAllowed high shared && rightAllowed high shared) = false := by
  cases high
  · exact (by decide +kernel : ∀ c : Row5, (leftAllowed false c && rightAllowed false c) = false) shared
  · exact (by decide +kernel : ∀ c : Row5, (leftAllowed true c && rightAllowed true c) = false) shared

theorem joint_impossible (high : Bool) (seed : Config) :
    ¬ (leftAccepts high seed ∧ rightAccepts high seed) := by
  rintro ⟨⟨pinL,goodL⟩,⟨pinR,goodR⟩⟩
  rw [left_window _ _ pinL] at goodL
  rw [right_window _ _ pinR] at goodR
  have impossible := allowed_disjoint high (inputColumn seed 0 2)
  rw [goodL,goodR] at impossible
  exact Bool.noConfusion impossible

def projectedCompatible (high : Bool) (retained : List (Fin 5)) : Prop :=
  ∃ left right, leftAccepts high left ∧ rightAccepts high right ∧
    ∀ i ∈ retained, (inputColumn left 0 2).val.testBit i.val = (inputColumn right 0 2).val.testBit i.val

private def omitLeft (i : Fin 5) : Row5 := (#v[2,1,1,15,15] : Vector Row5 5).get i
private def omitRight (i : Fin 5) : Row5 := (#v[3,3,5,7,31] : Vector Row5 5).get i

private theorem omit_witness (high : Bool) (i : Fin 5) :
    leftAllowed high (omitLeft i) = true ∧ rightAllowed high (omitRight i) = true ∧
    ∀ j : Fin 5, j ≠ i → (omitLeft i).val.testBit j.val = (omitRight i).val.testBit j.val :=
  (by decide +kernel : ∀ (h : Bool) (i : Fin 5),
    leftAllowed h (omitLeft i) = true ∧ rightAllowed h (omitRight i) = true ∧
    ∀ j : Fin 5, j ≠ i → (omitLeft i).val.testBit j.val = (omitRight i).val.testBit j.val) high i

/-- Omitting any one of the five physical contact cells makes the two
    independently computed boundary relations appear compatible. -/
theorem projection_compatible_iff (high : Bool) (retained : List (Fin 5)) :
    projectedCompatible high retained ↔ ∃ i : Fin 5, i ∉ retained := by
  constructor
  · rintro ⟨left,right,okL,okR,agrees⟩
    apply Classical.byContradiction
    intro none
    have all (i : Fin 5) : i ∈ retained := Classical.byContradiction fun missing => none ⟨i,missing⟩
    have same : inputColumn left 0 2 = inputColumn right 0 2 := by
      apply Fin.ext
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases small : i < 5
      · exact agrees ⟨i,small⟩ (all ⟨i,small⟩)
      · have pow : 32 ≤ 2^i := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ i)
        rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inputColumn left 0 2).isLt pow),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inputColumn right 0 2).isLt pow)]
    have l := (left_realizable high _).mp ⟨left,okL,rfl⟩
    have r := (right_realizable high _).mp ⟨right,okR,same.symm⟩
    have impossible := allowed_disjoint high (inputColumn left 0 2)
    rw [l,r] at impossible
    exact Bool.noConfusion impossible
  · rintro ⟨i,missing⟩
    obtain ⟨okL,okR,same⟩ := omit_witness high i
    obtain ⟨left,first,readsL⟩ := (left_realizable high _).mpr okL
    obtain ⟨right,second,readsR⟩ := (right_realizable high _).mpr okR
    refine ⟨left,right,first,second,?_⟩
    intro j present
    rw [readsL,readsR]
    exact same j (fun eq => missing (eq ▸ present))

theorem four_coordinates_insufficient (high : Bool) (retained : List (Fin 5)) (small : retained.length ≤ 4) :
    projectedCompatible high retained := by
  apply (projection_compatible_iff high retained).mpr
  apply Classical.byContradiction
  intro no
  have full : ∀ i ∈ (List.finRange 5), i ∈ retained :=
    fun i _ => Classical.byContradiction fun missing => no ⟨i,missing⟩
  have large := nodup_length_of_subset (List.finRange 5) retained (finRange_distinct _) full
  rw [List.length_finRange] at large
  omega

def leftContactReadout (high : Bool) (bits : BitVec 5) : Bool := leftAllowed high bits.toFin
def rightContactReadout (high : Bool) (bits : BitVec 5) : Bool := rightAllowed high bits.toFin

theorem contact_counts (high : Bool) :
    (acceptingInputs (leftContactReadout high)).length = 13 ∧
    (acceptingInputs (rightContactReadout high)).length = 9 := by
  cases high <;> decide +kernel

/-- Either contact relation alone needs all five bits under any affine encoder. -/
theorem contact_affine_width (high rightSide : Bool) (summary : Nat) :
    let accepts := if rightSide then rightContactReadout high else leftContactReadout high
    (∃ encode : BitVec 5 → BitVec summary, ∃ decode : BitVec summary → Bool,
      (∀ a b, encode (a ^^^ b) = encode a ^^^ encode b ^^^ encode 0) ∧
      (∀ bits, decode (encode bits) = accepts bits)) ↔ 5 ≤ summary := by
  cases rightSide
  · apply affineReadoutWidth_iff
    apply no_period_of_odd_support
    change (acceptingInputs (leftContactReadout high)).length % 2 = 1
    rw [(contact_counts high).1]
  · apply affineReadoutWidth_iff
    apply no_period_of_odd_support
    change (acceptingInputs (rightContactReadout high)).length % 2 = 1
    rw [(contact_counts high).2]

end Recontact
end CVLab.StencilCompletion

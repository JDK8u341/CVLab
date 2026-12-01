import CVLab.MovingBandSeamProfiles
import CVLab.CutContextCode

namespace CVLab.CausalColumnSeam.ExteriorCut.MovingBand

private def stripRow (width : Nat) (row : Int) (values : Nat → Bool) : MovingBand width :=
  fun y x => decide (y = row) && values x.val

private def trim (width : Nat) (values : Nat → Bool) (x : Nat) : Bool :=
  if x ≤ width then values x else false

private theorem strip_read (width : Nat) (row : Int) (values : Nat → Bool) (x : Nat) (y : Int) :
    (stripRow width row values).read x y = (decide (y = row) && trim width values x) := by
  by_cases inside : x < width+1
  · simp [stripRow,read,trim,inside,show x ≤ width by omega]
  · simp [read,trim,inside,show ¬ x ≤ width by omega]

private theorem stripRow_dies (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (row : Int) (values : Nat → Bool)
    (hasGap : ∀ x, trim width values x = false ∨ trim width values (x+1) = false ∨
      trim width values (x+2) = false) :
    (stripRow width row values).advance rule = fun _ _ => false := by
  funext y x
  change rule ((stripRow width row values).read (x.val+1) y)
    (verticalCount ((stripRow width row values).read x.val) y+
      sideCount ((stripRow width row values).read (x.val+1)) y+
      verticalCount ((stripRow width row values).read (x.val+2)) y) = false
  simp only [verticalCount,sideCount,strip_read]
  generalize ha : trim width values x.val = a
  generalize hb : trim width values (x.val+1) = b
  generalize hc : trim width values (x.val+2) = c
  have dark := hasGap x.val
  rw [ha,hb,hc] at dark
  have truth (rule : Rule) (supported : rule = life ∨ rule = highLife) (a b c : Bool)
      (dark : a = false ∨ b = false ∨ c = false) :
      (rule b (tripleCount false a false + (bit false + bit false) + tripleCount false c false) = false) ∧
      (rule false (tripleCount false false a + (bit false + bit b) + tripleCount false false c) = false) ∧
      (rule false (tripleCount a false false + (bit b + bit false) + tripleCount c false false) = false) ∧
      rule false 0 = false := by
    rcases supported with rfl|rfl <;> cases a <;> cases b <;> cases c <;> simp_all <;> decide
  obtain ⟨center,above,below,empty⟩ := truth rule supported a b c dark
  by_cases here : y = row
  · simpa [here,show row-1 ≠ row by omega,show row+1 ≠ row by omega] using center
  · by_cases adjacent : y+1 = row
    · simpa [here,adjacent,show y-1 ≠ row by omega] using above
    · by_cases before : y-1 = row
      · simpa [here,adjacent,before] using below
      · simpa [here,adjacent,before,tripleCount,bit] using empty

private def payload (bits : Nat → Bool) (col : Nat) : Bool :=
  (col%3 == 1) && bits (col/3)

private def testCells (i col : Nat) : Bool := col == 3*i || col == 3*i+2

/-- Store one optional live cell in the middle of each three-column block. -/
def bitDonor (width : Nat) (bits : Nat → Bool) : MovingBand width :=
  stripRow width (-1) (payload bits)

/-- The two outer cells of a block test its middle bit. -/
def bitTest (width : Nat) (i : Nat) : MovingBand width := stripRow width 1 (testCells i)

private theorem trim_true (width : Nat) (values : Nat → Bool) (x : Nat)
    (lit : trim width values x = true) : values x = true := by
  unfold trim at lit
  split at lit <;> simp_all

private theorem payload_residue (width : Nat) (bits : Nat → Bool) (x : Nat)
    (lit : trim width (payload bits) x = true) : x%3 = 1 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (trim_true width _ x lit)).1

private theorem triple_at_most_one (a b c : Bool)
    (ab : a = true → b = true → False) (ac : a = true → c = true → False)
    (bc : b = true → c = true → False) : tripleCount a b c ≤ 1 := by
  cases a <;> cases b <;> cases c <;> simp_all [tripleCount,bit]

private theorem payload_count (width : Nat) (bits : Nat → Bool) (x : Nat) :
    tripleCount (trim width (payload bits) x) (trim width (payload bits) (x+1))
      (trim width (payload bits) (x+2)) ≤ 1 := by
  apply triple_at_most_one <;> intro a b
  · have first := payload_residue width bits x a
    have next := payload_residue width bits (x+1) b
    omega
  · have first := payload_residue width bits x a
    have next := payload_residue width bits (x+2) b
    omega
  · have first := payload_residue width bits (x+1) a
    have next := payload_residue width bits (x+2) b
    omega

private theorem test_pos (width i x : Nat) (lit : trim width (testCells i) x = true) :
    x = 3*i ∨ x = 3*i+2 := by
  simpa [testCells] using trim_true width _ x lit

private theorem test_count_off (width i x : Nat) (other : x ≠ 3*i) :
    tripleCount (trim width (testCells i) x) (trim width (testCells i) (x+1))
      (trim width (testCells i) (x+2)) ≤ 1 := by
  apply triple_at_most_one <;> intro a b
  · have first := test_pos width i x a
    have next := test_pos width i (x+1) b
    omega
  · have first := test_pos width i x a
    have next := test_pos width i (x+2) b
    omega
  · have first := test_pos width i (x+1) a
    have next := test_pos width i (x+2) b
    omega

private theorem payload_count_on (width i : Nat) (bits : Nat → Bool) (fits : 3*i+2 ≤ width) :
    tripleCount (trim width (payload bits) (3*i)) (trim width (payload bits) (3*i+1))
      (trim width (payload bits) (3*i+2)) = bit (bits i) := by
  have a : (3*i)%3 ≠ 1 := by omega
  have b : (3*i+1)%3 = 1 := by omega
  have c : (3*i+2)%3 ≠ 1 := by omega
  have address : (3*i+1)/3 = i := by omega
  simp [trim,payload,a,b,c,address,tripleCount,show 3*i+1 ≤ width by omega,show bit false = 0 from rfl]

private theorem test_count_on (width i : Nat) (fits : 3*i+2 ≤ width) :
    tripleCount (trim width (testCells i) (3*i)) (trim width (testCells i) (3*i+1))
      (trim width (testCells i) (3*i+2)) = 2 := by
  simp [trim,testCells,tripleCount,bit,fits,show 3*i ≤ width by omega,
    show 3*i+1 ≤ width by omega,show 3*i+1 ≠ 3*i by omega]

private theorem gap_of_small (a b c : Bool) (small : tripleCount a b c ≤ 2) :
    a = false ∨ b = false ∨ c = false := by
  cases a <;> cases b <;> cases c <;> simp_all [tripleCount,bit]

private theorem bitDonor_dies (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (bits : Nat → Bool) : (bitDonor width bits).advance rule = fun _ _ => false := by
  apply stripRow_dies rule supported
  intro x
  apply gap_of_small
  have := payload_count width bits x
  omega

private theorem bitTest_dies (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width i : Nat) (fits : 3*i+2 ≤ width) : (bitTest width i).advance rule = fun _ _ => false := by
  apply stripRow_dies rule supported
  intro x
  apply gap_of_small
  by_cases same : x = 3*i
  · rw [same,test_count_on width i fits]
    exact Nat.le_refl _
  · have := test_count_off width i x same
    omega

private theorem after_death (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (band : MovingBand width) (dead : band.advance rule = fun _ _ => false) (t : Nat) (positive : 0 < t) :
    band.run rule t = fun _ _ => false := by
  have quiet : rule false 0 = false := by rcases supported with rfl|rfl <;> decide
  have zeroRead (x : Nat) (y : Int) : read (fun (_ : Int) (_ : Fin (width+1)) => false) x y = false := by
    simp [read]
  have zeroStep : advance rule (fun (_ : Int) (_ : Fin (width+1)) => false) =
      fun _ _ => false := by
    funext y x
    change rule (read (fun (_ : Int) (_ : Fin (width+1)) => false) (x.val+1) y) _ = false
    simp only [verticalCount,sideCount,zeroRead]
    exact quiet
  induction t with
  | zero => omega
  | succ t prior =>
    cases t with
    | zero => exact dead
    | succ t => rw [run,prior (by omega),zeroStep]

private theorem strip_checks (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (row : Int) (away : row ≠ 0) (values : Nat → Bool)
    (dead : (stripRow width row values).advance rule = fun _ _ => false) :
    (stripRow width row values).checkSeparator rule 0 = true := by
  apply (checkSeparator_exact rule supported _ _).mpr
  intro t x
  cases t with
  | zero => simp [run,strip_read,Ne.symm away]
  | succ t =>
    rw [after_death rule supported _ dead _ (by omega)]
    simp [read]

private theorem quiet_birth_small (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (n : Nat) (small : n ≤ 2) : rule false n = false := by
  have few : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases supported with rfl|rfl <;> rcases few with rfl|rfl|rfl <;> decide

/-- A particular upper context accepts exactly when the tested input bit
    is absent. All other payload bits remain arbitrary. -/
theorem bitTest_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width i : Nat) (fits : 3*i+2 ≤ width) (bits : Nat → Bool) :
    checkPair rule 0 (bitDonor width bits) (bitTest width i) = !bits i := by
  have deadA := bitDonor_dies rule supported width bits
  have deadB := bitTest_dies rule supported width i fits
  have a := strip_checks rule supported width (-1) (by decide) _ deadA
  have b := strip_checks rule supported width 1 (by decide) _ deadB
  have liveAt : ∀ (state : MovingBand width), ∀ t x y,
      state.run rule t = (fun _ _ => false) → (state.run rule t).contribution y x = 0 := by
    intro state t x y dead
    rw [dead]
    simp [contribution,read,tripleCount,bit]
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_contributions rule supported]
  change ((bitDonor width bits).checkSeparator rule 0 = true ∧
      (bitTest width i).checkSeparator rule 0 = true ∧ _) ↔ _
  constructor
  · rintro ⟨_,_,checks⟩
    have start := checks 0 (by unfold separatorHorizon; omega) ⟨3*i,by omega⟩
    simp only [run,contribution,bitDonor,bitTest,strip_read,show (0 : Int)-1 = -1 from rfl,
      show (0 : Int)+1 = 1 from rfl,decide_true,Bool.true_and,Fin.val_mk,
      payload_count_on width i bits fits,test_count_on width i fits] at start
    cases tested : bits i
    · rfl
    · rw [tested] at start
      rcases supported with rfl|rfl <;> contradiction
  · intro off
    have tested : bits i = false := by simpa only [Bool.not_eq_true'] using off
    refine ⟨a,b,?_⟩
    intro t time x
    cases t with
    | zero =>
      simp only [run,contribution,bitDonor,bitTest,strip_read,show (0 : Int)-1 = -1 from rfl,
        show (0 : Int)+1 = 1 from rfl,decide_true,Bool.true_and]
      by_cases same : x.val = 3*i
      · rw [same,payload_count_on width i bits fits,test_count_on width i fits,tested]
        exact quiet_birth_small rule supported _ (by decide)
      · apply quiet_birth_small rule supported
        have first := payload_count width bits x.val
        have second := test_count_off width i x.val same
        omega
    | succ t =>
      rw [liveAt _ _ _ _ (after_death rule supported _ deadA _ (by omega)),
          liveAt _ _ _ _ (after_death rule supported _ deadB _ (by omega))]
      exact quiet_birth_small rule supported _ (by decide)

/-- Even a decoder required to answer only this fixed family of opposite
    contexts needs at least one bit for every three columns. -/
theorem seam_code_capacity (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width bits classes : Nat) (room : 3*bits ≤ width+1)
    (encode : MovingBand width → Fin classes) (accepts : Fin classes → Fin bits → Bool)
    (exactly : ∀ (word : Fin (2^bits)) (i : Fin bits),
      accepts (encode (bitDonor width word.val.testBit)) i =
        checkPair rule 0 (bitDonor width word.val.testBit) (bitTest width i.val)) :
    2^bits ≤ classes := by
  let code (word : Fin (2^bits)) := encode (bitDonor width word.val.testBit)
  have injective : ∀ a b, code a = code b → a = b := by
    intro a b same
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases fits : j < bits
    · let i : Fin bits := ⟨j,fits⟩
      have reply := congrArg (fun c => accepts c i) same
      change accepts (encode (bitDonor width a.val.testBit)) i =
        accepts (encode (bitDonor width b.val.testBit)) i at reply
      rw [exactly a i,exactly b i,bitTest_exact rule supported width j (by omega) a.val.testBit,
        bitTest_exact rule supported width j (by omega) b.val.testBit] at reply
      exact Bool.not_inj reply
    · have le : 2^bits ≤ 2^j := Nat.pow_le_pow_right (by omega) (by omega)
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt le)).trans
        (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt le)).symm
  let labels := (List.finRange (2^bits)).map code
  have distinct : labels.Nodup := by
    apply List.pairwise_map.mpr
    exact (finRange_distinct _).imp (fun distinct same => distinct (injective _ _ same))
  have capacity := nodup_length_of_subset labels (List.finRange classes) distinct
    (fun label _ => mem_finRange label)
  simpa only [labels,List.length_map,List.length_finRange] using capacity

theorem seam_code_bits (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width bits budget : Nat) (room : 3*bits ≤ width+1)
    (encode : MovingBand width → Fin (2^budget)) (accepts : Fin (2^budget) → Fin bits → Bool)
    (exactly : ∀ (word : Fin (2^bits)) (i : Fin bits),
      accepts (encode (bitDonor width word.val.testBit)) i =
        checkPair rule 0 (bitDonor width word.val.testBit) (bitTest width i.val)) :
    bits ≤ budget := by
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (seam_code_capacity rule supported width bits (2^budget) room encode accepts exactly)

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

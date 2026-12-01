import CVLab.MovingBandHorizontalIsolation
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

def tripleReading (values : Nat → Bool) (col : Nat) : Nat :=
  tripleCount (values col) (values (col+1)) (values (col+2))

private def testCells (start col : Nat) : Bool := col == start || col == start+2

/-- Support a donor on the row immediately below the seam. -/
def windowDonor (width : Nat) (values : Nat → Bool) : MovingBand width :=
  stripRow width (-1) values

/-- The two endpoints probe a sliding triple on the opposite row. -/
def windowTest (width start : Nat) : MovingBand width := stripRow width 1 (testCells start)

def windowCount (width : Nat) (values : Nat → Bool) (start : Nat) : Nat :=
  tripleReading (trim width values) start

theorem windowCount_untrimmed (width : Nat) (values : Nat → Bool)
    (outside : ∀ x, width < x → values x = false) : windowCount width values = tripleReading values := by
  have intact : trim width values = values := by
    funext x
    by_cases fits : x ≤ width
    · exact if_pos fits
    · rw [trim,if_neg fits,outside x (by omega)]
  funext x
  simp only [windowCount,intact]

/-- Store one optional live cell in the middle of each three-column block. -/
def bitDonor (width : Nat) (bits : Nat → Bool) : MovingBand width :=
  windowDonor width (payload bits)

/-- The two outer cells of a block test its middle bit. -/
def bitTest (width : Nat) (i : Nat) : MovingBand width := windowTest width (3*i)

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
    x = i ∨ x = i+2 := by
  simpa [testCells] using trim_true width _ x lit

private theorem test_count_off (width i x : Nat) (other : x ≠ i) :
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

private theorem test_count_on (width i : Nat) (fits : i+2 ≤ width) :
    tripleCount (trim width (testCells i) (i)) (trim width (testCells i) (i+1))
      (trim width (testCells i) (i+2)) = 2 := by
  simp [trim,testCells,tripleCount,bit,fits,show i ≤ width by omega,
    show i+1 ≤ width by omega,show i+1 ≠ i by omega]

private theorem gap_of_small (a b c : Bool) (small : tripleCount a b c ≤ 2) :
    a = false ∨ b = false ∨ c = false := by
  cases a <;> cases b <;> cases c <;> simp_all [tripleCount,bit]

private theorem windowDonor_dies (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (values : Nat → Bool) (sparse : ∀ x, windowCount width values x ≤ 1) :
    (windowDonor width values).advance rule = fun _ _ => false := by
  apply stripRow_dies rule supported
  intro x
  apply gap_of_small
  have low := sparse x
  exact Nat.le_trans low (by decide)

private theorem windowTest_dies (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width start : Nat) (fits : start+2 ≤ width) : (windowTest width start).advance rule = fun _ _ => false := by
  apply stripRow_dies rule supported
  intro x
  apply gap_of_small
  by_cases same : x = start
  · rw [same,test_count_on width start fits]
    exact Nat.le_refl _
  · exact Nat.le_trans (test_count_off width start x same) (by decide)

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

/-- One upper context detects whether any lower cell occupies its sliding
    three-column window. Each isolated half dies after one step. -/
theorem windowTest_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width start : Nat) (fits : start+2 ≤ width) (values : Nat → Bool)
    (sparse : ∀ x, windowCount width values x ≤ 1) :
    checkPair rule 0 (windowDonor width values) (windowTest width start) = (windowCount width values start == 0) := by
  have deadA := windowDonor_dies rule supported width values sparse
  have deadB := windowTest_dies rule supported width start fits
  have a := strip_checks rule supported width (-1) (by decide) _ deadA
  have b := strip_checks rule supported width 1 (by decide) _ deadB
  have noCount : ∀ (state : MovingBand width), ∀ t x y,
      state.run rule t = (fun _ _ => false) → (state.run rule t).contribution y x = 0 := by
    intro state t x y dead
    rw [dead]
    simp [contribution,read,tripleCount,bit]
  have lower (x : Nat) : (windowDonor width values).contribution (-1) x = windowCount width values x := by
    simp [windowDonor,contribution,strip_read,windowCount,tripleReading]
  have upper (x : Nat) : (windowTest width start).contribution 1 x = windowCount width (testCells start) x := by
    simp [windowTest,contribution,strip_read,windowCount,tripleReading]
  apply Bool.eq_iff_iff.mpr
  rw [checkPair_iff_contributions rule supported,beq_iff_eq]
  constructor
  · rintro ⟨_,_,checks⟩
    have initial := checks 0 (by unfold separatorHorizon; omega) ⟨start,by omega⟩
    simp only [run,lower,upper,show (0 : Int)-1 = -1 from rfl,show (0 : Int)+1 = 1 from rfl,
      Fin.val_mk] at initial
    change rule false (windowCount width values start + _) = false at initial
    have two : windowCount width (testCells start) start = 2 := test_count_on width start fits
    rw [two] at initial
    by_cases zero : windowCount width values start = 0
    · exact zero
    · have one : windowCount width values start = 1 := by have := sparse start; omega
      rw [one] at initial
      rcases supported with rfl|rfl <;> contradiction
  · intro unseen
    refine ⟨a,b,?_⟩
    intro t _ x
    cases t with
    | zero =>
      simp only [run,lower,upper,show (0 : Int)-1 = -1 from rfl,show (0 : Int)+1 = 1 from rfl]
      by_cases same : x.val = start
      · rw [same,unseen,show windowCount width (testCells start) start = 2 from test_count_on width start fits]
        exact quiet_birth_small rule supported _ (by decide)
      · apply quiet_birth_small rule supported
        have first := sparse x.val
        have second : windowCount width (testCells start) x.val ≤ 1 := test_count_off width start x.val same
        omega
    | succ t =>
      rw [noCount _ _ _ _ (after_death rule supported _ deadA _ (by omega)),
          noCount _ _ _ _ (after_death rule supported _ deadB _ (by omega))]
      exact quiet_birth_small rule supported _ (by decide)

/-- A particular upper context accepts exactly when the tested input bit
    is absent. All other payload bits remain arbitrary. -/
theorem bitTest_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width i : Nat) (fits : 3*i+2 ≤ width) (bits : Nat → Bool) :
    checkPair rule 0 (bitDonor width bits) (bitTest width i) = !bits i := by
  unfold bitDonor bitTest
  rw [windowTest_exact rule supported width (3*i) fits (payload bits) (payload_count width bits)]
  change (tripleCount _ _ _ == 0) = _
  rw [payload_count_on width i bits fits]
  cases bits i <;> rfl

theorem bitDonor_advance_empty (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (bits : Nat → Bool) :
    (bitDonor width bits).advance rule = fun _ _ => false :=
  windowDonor_dies rule supported width _ (payload_count width bits)

theorem bitTest_advance_empty (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width i : Nat) (fits : 3*i+2 ≤ width) :
    (bitTest width i).advance rule = fun _ _ => false :=
  windowTest_dies rule supported width _ fits

theorem bitDonor_quietRow (width : Nat) (bits : Nat → Bool) : (bitDonor width bits).QuietRow 0 := by
  intro x
  simp [bitDonor,windowDonor,strip_read]

theorem bitDonor_blank_off_row (width : Nat) (bits : Nat → Bool) (y : Int) (away : y ≠ -1) (x : Nat) :
    (bitDonor width bits).read x y = false := by
  simp [bitDonor,windowDonor,strip_read,away]

theorem bitDonor_middle (width i : Nat) (fits : 3*i+1 ≤ width) (bits : Nat → Bool) :
    (bitDonor width bits).read (3*i+1) (-1) = bits i := by
  simp [bitDonor,windowDonor,strip_read,trim,payload,fits,
    show (3*i+1)%3 = 1 by omega,show (3*i+1)/3 = i by omega]

theorem bitTest_quietRow (width i : Nat) : (bitTest width i).QuietRow 0 := by
  intro x
  simp [bitTest,windowTest,strip_read]

theorem bitDonor_westOf (width m : Nat) (bits : Nat → Bool) :
    (bitDonor width (fun i => decide (i < m) && bits i)).WestOf (3*m) := by
  intro x after y
  rw [bitDonor,windowDonor,strip_read]
  have noPayload : trim width (payload (fun i => decide (i < m) && bits i)) x = false := by
    have past : ¬ x/3 < m := by omega
    simp [trim,payload,past]
  simp [noPayload]

theorem bitTest_westOf (width m i : Nat) (within : i < m) : (bitTest width i).WestOf (3*m) := by
  intro x after y
  simp [bitTest,windowTest,strip_read,trim,testCells,show x ≠ 3*i by omega,show x ≠ 3*i+2 by omega]

theorem bitTest_first (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width i : Nat) (fits : 3*i+2 ≤ width) (bits : Nat → Bool) :
    ((stitch 0 (bitDonor width bits) (bitTest width i)).run rule 1).read (3*i) 0 = bits i := by
  rw [run,run,read,dif_pos (show 3*i < width+1 by omega),
    advance_at_cut rule 0 _ _ (bitDonor_quietRow width bits)]
  have lower : (bitDonor width bits).contribution (-1) (3*i) = bit (bits i) := by
    simpa [bitDonor,windowDonor,contribution,strip_read] using payload_count_on width i bits fits
  have upper : (bitTest width i).contribution 1 (3*i) = 2 := by
    simpa [bitTest,windowTest,contribution,strip_read] using test_count_on width (3*i) fits
  simpa only [Fin.val_mk,Int.zero_sub,Int.zero_add,lower,upper] using
    (show rule false (bit (bits i) + 2) = bits i by rcases supported with rfl|rfl <;> cases bits i <;> decide)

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

/-- Initial occupancy demanded by an opposing count. -/
def allowedOccupancy (upper low : Nat) : Bool :=
  decide (low ≤ 1) && (upper != 2 || low == 0) && (upper != 3 || low == 1)

private theorem allowedTruth (high : Bool) (upper : Fin 4) (low : Fin 2) :
    allowedOccupancy upper.val low.val = !(if high then highLife else life) false (low.val+upper.val) := by
  revert high upper low
  decide +kernel

theorem allowedOccupancy_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (upper low : Nat) (up : upper ≤ 3) (down : low ≤ 1) :
    allowedOccupancy upper low = !rule false (low+upper) := by
  rcases supported with rfl|rfl
  · exact allowedTruth false ⟨upper,by omega⟩ ⟨low,by omega⟩
  · exact allowedTruth true ⟨upper,by omega⟩ ⟨low,by omega⟩

/-- An arbitrary opposing donor imposes the same late condition on every
    sparse row. Its remaining conditions are on the initial sliding counts. -/
theorem checkPair_iff_spaced_requirements (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (upper : MovingBand width) (row : Nat → Bool) (sparse : ∀ x, windowCount width row x ≤ 1) :
    checkPair rule 0 (windowDonor width row) upper = true ↔
      upper.checkSeparator rule 0 = true ∧
      (∀ t, 0 < t → t < separatorHorizon width → ∀ x : Fin (width+1),
          rule false ((upper.run rule t).contribution 1 x.val) = false) ∧
      (∀ x : Fin (width+1), separatorHorizon width > 0 →
          allowedOccupancy (upper.contribution 1 x.val) (windowCount width row x.val) = true) := by
  have dead := windowDonor_dies rule supported width row sparse
  have quiet : (windowDonor width row).checkSeparator rule 0 = true :=
    strip_checks rule supported width (-1) (by decide) row dead
  have first (x : Nat) : (windowDonor width row).contribution (-1) x = windowCount width row x := by
    simp [windowDonor,contribution,strip_read,windowCount,tripleReading]
  have after (t x : Nat) (positive : 0 < t) :
      ((windowDonor width row).run rule t).contribution (-1) x = 0 := by
    rw [after_death rule supported _ dead _ positive]
    simp [contribution,read,tripleCount,bit]
  rw [checkPair_iff_contributions rule supported]
  simp only [quiet,true_and,show (0 : Int)-1 = -1 by rfl,show (0 : Int)+1 = 1 by rfl]
  constructor
  · rintro ⟨ok,tests⟩
    refine ⟨ok,fun t pos early x => ?_,fun x early => ?_⟩
    · simpa only [after t x.val pos,Nat.zero_add] using tests t early x
    · rw [allowedOccupancy_exact rule supported _ _ (contribution_le ..) (sparse x.val),Bool.not_eq_true']
      simpa only [run,first] using tests 0 early x
  · rintro ⟨ok,late,initial⟩
    refine ⟨ok,fun t early x => ?_⟩
    cases t with
    | zero =>
      have test := initial x early
      rw [allowedOccupancy_exact rule supported _ _ (contribution_le ..) (sparse x.val),Bool.not_eq_true'] at test
      simpa only [run,first] using test
    | succ t => simpa only [after (t+1) x.val (by omega),Nat.zero_add] using late (t+1) (by omega) early x

/-- Support a context on the row immediately above the seam. -/
def windowContext (width : Nat) (values : Nat → Bool) : MovingBand width :=
  stripRow width 1 values

theorem windowContext_congr (width : Nat) (a b : Nat → Bool) (same : ∀ x, x < width+1 → a x = b x) :
    windowContext width a = windowContext width b := by
  funext y x
  unfold windowContext stripRow
  rw [same x.val x.isLt]

/-- For two one-step rows the entire permanent compatibility problem
    reduces to the initial triple counts. -/
theorem oneStepRows_compatible (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (width : Nat) (positive : 0 < width) (below above : Nat → Bool)
    (sparseA : ∀ x, windowCount width below x ≤ 2)
    (sparseB : ∀ x, windowCount width above x ≤ 2) :
    checkPair rule 0 (windowDonor width below) (windowContext width above) = true ↔
      ∀ x : Fin (width+1), rule false (windowCount width below x.val + windowCount width above x.val) = false := by
  have dead (row : Int) (bits : Nat → Bool) (sparse : ∀ x, windowCount width bits x ≤ 2) :
      (stripRow width row bits).advance rule = (fun _ _ => false) :=
    stripRow_dies rule supported width row bits (fun x => gap_of_small _ _ _ (sparse x))
  have initial (line : Int) (bits : Nat → Bool) (x : Nat) :
      (stripRow width line bits).contribution line x = windowCount width bits x := by
    simp [contribution,strip_read,windowCount,tripleReading]
  have after (line : Int) (bits : Nat → Bool) (sparse : ∀ x, windowCount width bits x ≤ 2)
      (time x : Nat) (later : 0 < time) :
      ((stripRow width line bits).run rule time).contribution line x = 0 := by
    rw [after_death rule supported _ (dead line bits sparse) _ later]
    simp [contribution,read,tripleCount,bit]
  rw [checkPair_iff_contributions rule supported]
  have horizon : 0 < separatorHorizon width := by unfold separatorHorizon; omega
  simp only [windowDonor,windowContext,strip_checks rule supported width (-1) (by decide) _ (dead _ _ sparseA),
    strip_checks rule supported width 1 (by decide) _ (dead _ _ sparseB),
    true_and,show (0 : Int)-1 = -1 by rfl,show (0 : Int)+1 = 1 by rfl]
  constructor
  · intro all x
    simpa only [run,initial] using all 0 horizon x
  · intro checked time _ x
    cases time with
    | zero => simpa only [run,initial] using checked x
    | succ t =>
      rw [after (-1) below sparseA (t+1) x.val (by omega),after 1 above sparseB (t+1) x.val (by omega)]
      exact quiet_birth_small rule supported _ (by decide)

theorem windowCount_as_triple (width : Nat) (row : Nat → Bool) :
    windowCount width row = tripleReading (fun j => if j < width+1 then row j else false) := by
  have same : trim width row = fun j => if j < width+1 then row j else false := by
    funext j
    unfold trim
    by_cases inside : j < width+1
    · rw [if_pos (show j ≤ width by omega),if_pos inside]
    · rw [if_neg (show ¬ j ≤ width by omega),if_neg inside]
  funext x
  simp only [windowCount,same]

end CVLab.CausalColumnSeam.ExteriorCut.MovingBand

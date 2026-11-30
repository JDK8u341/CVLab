import CVLab.FiniteBoard
import CVLab.MiddleRowInterface

namespace CVLab

def middleValue {width : Nat} (x : Int) : Observation (MiddleRowState width) :=
  fun state => readBits state.val x

theorem middleValue_outside {width : Nat} (x : Int) (state : MiddleRowState width)
    (outside : x < 0 ∨ (width : Int) ≤ x) : middleValue x state = false := by
  unfold middleValue readBits
  by_cases nonneg : 0 ≤ x
  · rw [if_pos nonneg]
    have past : width ≤ x.toNat := by omega
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le state.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) past))
  · rw [if_neg nonneg]

private def symFirst (a b c : Bool) : Bool := Bool.xor (Bool.xor a b) c

private def symSecond (a b c : Bool) : Bool := Bool.xor (a && b) (Bool.xor (a && c) (b && c))

private def symThird (a b c : Bool) : Bool := a && b && c

def middleFirst {width : Nat} (x : Int) : Observation (MiddleRowState width) :=
  fun state => symFirst (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)

def middleSecond {width : Nat} (x : Int) : Observation (MiddleRowState width) :=
  fun state => symSecond (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)

def middleThird {width : Nat} (x : Int) : Observation (MiddleRowState width) :=
  fun state => symThird (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)

theorem middleSecond_on {width : Nat} (x : Int) (state : MiddleRowState width) :
    middleSecond x state = true ↔
      (middleValue (x-1) state = true ∧ middleValue x state = true) ∨
      (middleValue (x-1) state = true ∧ middleValue (x+1) state = true) ∨
      (middleValue x state = true ∧ middleValue (x+1) state = true) :=
  (by decide : ∀ a b c : Bool, symSecond a b c = true ↔
    (a = true ∧ b = true) ∨ (a = true ∧ c = true) ∨ (b = true ∧ c = true)) _ _ _

theorem middleThird_on {width : Nat} (x : Int) (state : MiddleRowState width) :
    middleThird x state = true ↔
      middleValue (x-1) state = true ∧ middleValue x state = true ∧ middleValue (x+1) state = true := by
  simp only [middleThird, symThird, Bool.and_eq_true_iff, and_assoc]

def middleConstant {width : Nat} : Observation (MiddleRowState width) := fun _ => true

def middleResponse (rule : Rule) {width : Nat} (center west east : Bool) (x : Int) :
    Observation (MiddleRowState width) := fun state =>
  rule center (bit west + bit east +
    (bit (middleValue (x-1) state) + bit (middleValue x state) + bit (middleValue (x+1) state)))

def MiddleLinearCover (rule : Rule) (width : Nat) (features : List Nat) : Prop :=
  ∀ (center west east : Bool) (x : Int), rowSpan (2^width) features (middleResponse rule center west east x)

theorem middleResponse_lower (rule : Rule) {width : Nat} (lower upper : Int → Bool) (x : Int)
    (state : MiddleRowState width) :
    step rule (middleRows lower (readBits state.val) upper) (x,0) =
      middleResponse rule (lower x) (lower (x-1)) (lower (x+1)) x state := by
  rw [middleRows_step_lower]
  simp only [middleResponse, middleValue, Nat.add_assoc]

theorem middleResponse_upper (rule : Rule) {width : Nat} (lower upper : Int → Bool) (x : Int)
    (state : MiddleRowState width) :
    step rule (middleRows lower (readBits state.val) upper) (x,2) =
      middleResponse rule (upper x) (upper (x-1)) (upper (x+1)) x state := by
  rw [middleRows_step_upper]
  simp only [middleResponse, middleValue, Nat.add_assoc]

private def middleContextRow (x : Int) (center west east : Bool) (i : Int) : Bool :=
  if i = x then center else if i = x-1 then west else if i = x+1 then east else false

/-- Arbitrary local coefficients really can be supplied by a visible row. -/
theorem middleResponse_realized (rule : Rule) {width : Nat} (center west east : Bool) (x : Int) :
    ∃ lower : Int → Bool, ∀ state : MiddleRowState width,
      middleResponse rule center west east x state =
        step rule (middleRows lower (readBits state.val) (fun _ => false)) (x,0) := by
  refine ⟨middleContextRow x center west east,fun state => ?_⟩
  rw [middleResponse_lower]
  simp [middleContextRow, show x-1 ≠ x by omega, show x+1 ≠ x by omega, show x+1 ≠ x-1 by omega]

def middleCoreColumns (width : Nat) : List Nat := List.range' 1 (width-2)

theorem middleCoreColumns_mem {width x : Nat} :
    x ∈ middleCoreColumns width ↔ 1 ≤ x ∧ x+1 < width := by
  rw [middleCoreColumns, List.mem_range'_1]
  omega

def middleLinearObservations (width : Nat) : List (Observation (MiddleRowState width)) :=
  [middleConstant] ++
    (List.range width).map (fun x : Nat => middleValue (x : Int)) ++
    (middleCoreColumns width).map (fun x : Nat => middleSecond (x : Int)) ++
    [middleSecond 0, middleSecond ((width : Int)-1)] ++
    (middleCoreColumns width).map (fun x : Nat => middleThird (x : Int))

def middleLinearFeatures (width : Nat) : List Nat :=
  (middleLinearObservations width).map tabulate

theorem middleLinearFeatures_size (width : Nat) (enough : 3 ≤ width) :
    (middleLinearFeatures width).length = 3*width-1 := by
  simp only [middleLinearFeatures, middleLinearObservations, middleCoreColumns, List.length_append,
    List.length_map, List.length_cons, List.length_nil, List.length_range, List.length_range']
  omega

private theorem middleLinearGenerator {width : Nat} (f : Observation (MiddleRowState width))
    (listed : f ∈ middleLinearObservations width) : rowSpan (2^width) (middleLinearFeatures width) f :=
  .generator ⟨tabulate f,List.mem_map.mpr ⟨f,listed,rfl⟩,(tabulate_observation _).symm⟩

private theorem individualFeature (width : Nat) (x : Int) :
    rowSpan (2^width) (middleLinearFeatures width) (middleValue x) := by
  by_cases within : 0 ≤ x ∧ x < (width : Int)
  · apply middleLinearGenerator
    have fromRange : x.toNat ∈ List.range width := List.mem_range.mpr (by omega)
    have same : (x.toNat : Int) = x := Int.toNat_of_nonneg within.1
    have selected : middleValue x ∈ (List.range width).map
        (fun i : Nat => (middleValue (i : Int) : Observation (MiddleRowState width))) :=
      List.mem_map.mpr ⟨x.toNat,fromRange,by rw [same]⟩
    simp only [middleLinearObservations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    exact Or.inl (Or.inl (Or.inl (Or.inr selected)))
  · have dead : (middleValue x : Observation (MiddleRowState width)) = zeroObservation :=
      funext fun state => middleValue_outside x state (by omega)
    rw [dead]
    exact .zero

private theorem pairFeature (width : Nat) (x : Int) :
    rowSpan (2^width) (middleLinearFeatures width) (middleSecond x) := by
  by_cases within : 0 ≤ x ∧ x < (width : Int)
  · apply middleLinearGenerator
    by_cases left : x = 0
    · rw [left]
      simp [middleLinearObservations]
    · by_cases right : x = (width : Int)-1
      · rw [right]
        simp [middleLinearObservations]
      · have fromRange : x.toNat ∈ middleCoreColumns width := middleCoreColumns_mem.mpr (by omega)
        have same : (x.toNat : Int) = x := Int.toNat_of_nonneg within.1
        have selected : middleSecond x ∈ (middleCoreColumns width).map
            (fun i : Nat => (middleSecond (i : Int) : Observation (MiddleRowState width))) :=
          List.mem_map.mpr ⟨x.toNat,fromRange,by rw [same]⟩
        simp only [middleLinearObservations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl (Or.inl (Or.inr selected))
  · have dead : (middleSecond x : Observation (MiddleRowState width)) = zeroObservation := by
      funext state
      by_cases left : x < 0
      · simp [middleSecond, symSecond, zeroObservation,
          middleValue_outside (x-1) state (Or.inl (by omega)), middleValue_outside x state (Or.inl left)]
      · simp [middleSecond, symSecond, zeroObservation, middleValue_outside x state (Or.inr (by omega)),
          middleValue_outside (x+1) state (Or.inr (by omega))]
    rw [dead]
    exact .zero

private theorem tripleFeature (width : Nat) (x : Int) :
    rowSpan (2^width) (middleLinearFeatures width) (middleThird x) := by
  by_cases within : 1 ≤ x ∧ x+1 < (width : Int)
  · apply middleLinearGenerator
    have fromRange : x.toNat ∈ middleCoreColumns width := middleCoreColumns_mem.mpr (by omega)
    have same : (x.toNat : Int) = x := Int.toNat_of_nonneg (by omega)
    exact List.mem_append_right _ (List.mem_map.mpr ⟨x.toNat,fromRange,by rw [same]⟩)
  · have dead : (middleThird x : Observation (MiddleRowState width)) = zeroObservation := by
      funext state
      by_cases left : x < 1
      · simp [middleThird, symThird, zeroObservation, middleValue_outside (x-1) state (Or.inl (by omega))]
      · simp [middleThird, symThird, zeroObservation, middleValue_outside (x+1) state (Or.inr (by omega))]
    rw [dead]
    exact .zero

private theorem table_from_symmetric (table : Nat → Bool) (a b c : Bool) :
    table (bit a + bit b + bit c) =
      Bool.xor (table 0)
        (Bool.xor ((Bool.xor (table 0) (table 1)) && symFirst a b c)
          (Bool.xor ((Bool.xor (table 0) (table 2)) && symSecond a b c)
            ((Bool.xor (Bool.xor (table 0) (table 1)) (Bool.xor (table 2) (table 3))) && symThird a b c))) := by
  let select := fun (s t u v : Bool) (n : Nat) => if n = 0 then s else if n = 1 then t else if n = 2 then u else v
  have pick : table (bit a + bit b + bit c) =
      select (table 0) (table 1) (table 2) (table 3) (bit a + bit b + bit c) := by
    cases a <;> cases b <;> cases c <;> rfl
  rw [pick]
  exact (by decide : ∀ a b c s t u v : Bool,
    select s t u v (bit a + bit b + bit c) =
      Bool.xor s (Bool.xor ((Bool.xor s t) && symFirst a b c)
        (Bool.xor ((Bool.xor s u) && symSecond a b c)
          ((Bool.xor (Bool.xor s t) (Bool.xor u v)) && symThird a b c)))) a b c ..

private theorem chooseFeature {width : Nat} {features : List Nat}
    (use : Bool) {f : Observation (MiddleRowState width)} (present : rowSpan (2^width) features f) :
    rowSpan (2^width) features (fun state => use && f state) := by
  cases use
  · exact .zero
  · exact present

/-- The constant, individual bits, quadratic window terms, and cubic window terms
    linearly read every boundary response. -/
theorem middleLinearFeatures_cover (rule : Rule) (width : Nat) :
    MiddleLinearCover rule width (middleLinearFeatures width) := by
  intro center west east x
  let table (n : Nat) := rule center (bit west + bit east + n)
  have constant : rowSpan (2^width) (middleLinearFeatures width) middleConstant :=
    middleLinearGenerator _ (by simp [middleLinearObservations])
  have first : rowSpan (2^width) (middleLinearFeatures width) (middleFirst x) :=
    .add (.add (individualFeature width (x-1)) (individualFeature width x)) (individualFeature width (x+1))
  have expanded : middleResponse rule (width := width) center west east x =
      addObservation (fun state => table 0 && middleConstant state)
        (addObservation (fun state => Bool.xor (table 0) (table 1) && middleFirst x state)
          (addObservation (fun state => Bool.xor (table 0) (table 2) && middleSecond x state)
            (fun state => Bool.xor (Bool.xor (table 0) (table 1)) (Bool.xor (table 2) (table 3)) &&
              middleThird x state))) := by
    funext state
    simpa only [middleResponse, addObservation, middleConstant, Bool.and_true, middleFirst, middleSecond, middleThird]
      using table_from_symmetric table (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)
  rw [expanded]
  exact .add (chooseFeature _ constant)
    (.add (chooseFeature _ first) (.add (chooseFeature _ (pairFeature width x)) (chooseFeature _ (tripleFeature width x))))

private theorem probe_indicators (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (a b c : Bool) :
    let total := bit a + bit b + bit c
    symFirst a b c = Bool.xor (rule false (2+total)) (rule false total) ∧
    symSecond a b c = Bool.xor (rule false (1+total)) (rule false total) ∧
    symThird a b c = rule false total := by
  rcases supported with rfl | rfl <;> cases a <;> cases b <;> cases c <;> decide

private theorem recover_symmetric (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} {features : List Nat} (keeps : MiddleLinearCover rule width features) (x : Int) :
    rowSpan (2^width) features (middleFirst x) ∧
      rowSpan (2^width) features (middleSecond x) ∧
      rowSpan (2^width) features (middleThird x) := by
  have first : middleFirst (width := width) x =
      addObservation (middleResponse rule false true true x) (middleResponse rule false false false x) := by
    funext state
    simpa [middleFirst, middleResponse, addObservation, bit] using (probe_indicators rule supported
      (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)).1
  have second : middleSecond (width := width) x =
      addObservation (middleResponse rule false true false x) (middleResponse rule false false false x) := by
    funext state
    simpa [middleSecond, middleResponse, addObservation, bit] using (probe_indicators rule supported
      (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)).2.1
  have third : middleThird (width := width) x = middleResponse rule false false false x := by
    funext state
    simpa [middleThird, middleResponse, bit] using (probe_indicators rule supported
      (middleValue (x-1) state) (middleValue x state) (middleValue (x+1) state)).2.2
  rw [first, second, third]
  exact ⟨.add (keeps false true true x) (keeps false false false x),
    .add (keeps false true false x) (keeps false false false x), keeps false false false x⟩

private theorem recover_middle_bit (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} {features : List Nat} (keeps : MiddleLinearCover rule width features) (i : Nat) :
    rowSpan (2^width) features (middleValue (i : Int)) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    let x : Int := (i : Int)-1
    have current : x+1 = (i : Int) := by dsimp [x]; omega
    have earlier (y : Int) (before : y < i) : rowSpan (2^width) features (middleValue y) := by
      by_cases nonneg : 0 ≤ y
      · rw [← Int.toNat_of_nonneg nonneg]
        exact ih y.toNat (by omega)
      · have dead : (middleValue y : Observation (MiddleRowState width)) = zeroObservation :=
          funext fun state => middleValue_outside y state (Or.inl (by omega))
        rw [dead]
        exact .zero
    have reconstruction : middleValue (width := width) (i : Int) =
        addObservation (middleFirst x) (addObservation (middleValue (x-1)) (middleValue x)) := by
      funext state
      rw [← current]
      exact (by decide : ∀ a b c : Bool, c = Bool.xor (symFirst a b c) (Bool.xor a b)) _ _ _
    rw [reconstruction]
    exact .add (recover_symmetric rule supported keeps x).1
      (.add (earlier (x-1) (by dsimp [x]; omega)) (earlier x (by dsimp [x]; omega)))

private theorem recover_middle_constant (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} {features : List Nat} (keeps : MiddleLinearCover rule width features) :
    rowSpan (2^width) features middleConstant := by
  have constant : middleResponse rule true true true (-2) =
      (middleConstant : Observation (MiddleRowState width)) := by
    funext state
    simp only [middleResponse, middleConstant, middleValue_outside (-2-1) state (Or.inl (by decide)),
      middleValue_outside (-2) state (Or.inl (by decide)), middleValue_outside (-2+1) state (Or.inl (by decide))]
    rcases supported with rfl | rfl <;> decide
  rw [← constant]
  exact keeps true true true (-2)

/-- Every listed feature lies in the span of physical one-step observations for either rule. -/
theorem middleLinearObservations_recover (rule : Rule) (supported : rule = life ∨ rule = highLife)
    {width : Nat} {features : List Nat} (keeps : MiddleLinearCover rule width features)
    (f : Observation (MiddleRowState width)) (listed : f ∈ middleLinearObservations width) :
    rowSpan (2^width) features f := by
  simp only [middleLinearObservations, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with ((((rfl | individual) | pair) | (rfl | rfl)) | triple)
  · exact recover_middle_constant rule supported keeps
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp individual
    exact recover_middle_bit rule supported keeps x
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp pair
    exact (recover_symmetric rule supported keeps x).2.1
  · exact (recover_symmetric rule supported keeps 0).2.1
  · exact (recover_symmetric rule supported keeps ((width:Int)-1)).2.1
  · obtain ⟨x,_,rfl⟩ := List.mem_map.mp triple
    exact (recover_symmetric rule supported keeps x).2.2

end CVLab

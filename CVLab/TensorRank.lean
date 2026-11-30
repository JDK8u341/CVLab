import CVLab.RankDimension

namespace CVLab

def tensorLeft {n m : Nat} (state : Fin (n * m)) : Fin n :=
  ⟨state.val / m, by
    have positive : 0 < m := by
      have := state.isLt
      by_cases zero : m = 0
      · simp [zero] at this
      · omega
    exact (Nat.div_lt_iff_lt_mul positive).mpr state.isLt⟩

def tensorRight {n m : Nat} (state : Fin (n * m)) : Fin m :=
  ⟨state.val % m, Nat.mod_lt _ (by
    have := state.isLt
    by_cases zero : m = 0
    · simp [zero] at this
    · omega)⟩

def tensorObservation {n m : Nat} (left : Observation (Fin n)) (right : Observation (Fin m)) :
    Observation (Fin (n * m)) :=
  fun state => left (tensorLeft state) && right (tensorRight state)

def tensorRow (n m left right : Nat) : Nat := tabulate (tensorObservation (rowObservation n left) (rowObservation m right))

theorem tensorRow_observation (n m left right : Nat) :
    rowObservation (n * m) (tensorRow n m left right) =
      tensorObservation (rowObservation n left) (rowObservation m right) :=
  tabulate_observation _

private theorem tensorRow_at (n m left right x y : Nat) (first : x < n) (second : y < m) :
    (tensorRow n m left right).testBit (x * m + y) = (left.testBit x && right.testBit y) := by
  have fits : x * m + y < n * m := by
    have before : (x + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
    rw [Nat.add_mul, Nat.one_mul] at before
    omega
  let state : Fin (n * m) := ⟨x * m + y, fits⟩
  have firstIndex : (tensorLeft state).val = x := by
    change (x * m + y) / m = x
    rw [Nat.add_comm, Nat.mul_comm x m, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt second, Nat.zero_add]
  have secondIndex : (tensorRight state).val = y := by
    change (x * m + y) % m = y
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt second]
  exact (congrFun (tensorRow_observation n m left right) state).trans
    (by simp only [tensorObservation, rowObservation, firstIndex, secondIndex])

def tensorRows (n m : Nat) (left right : List Nat) : List Nat :=
  left.flatMap fun a => right.map fun b => tensorRow n m a b

private theorem tensor_zero_left {n m : Nat} (right : Observation (Fin m)) :
    tensorObservation (zeroObservation : Observation (Fin n)) right = zeroObservation := by
  funext s
  rfl

private theorem tensor_zero_right {n m : Nat} (left : Observation (Fin n)) :
    tensorObservation left (zeroObservation : Observation (Fin m)) = zeroObservation := by
  funext s
  exact Bool.and_false _

private theorem tensor_add_left {n m : Nat} (a b : Observation (Fin n)) (right : Observation (Fin m)) :
    tensorObservation (addObservation a b) right =
      addObservation (tensorObservation a right) (tensorObservation b right) := by
  funext s
  change (Bool.xor (a (tensorLeft s)) (b (tensorLeft s)) && right (tensorRight s)) =
    Bool.xor (a (tensorLeft s) && right (tensorRight s)) (b (tensorLeft s) && right (tensorRight s))
  cases a (tensorLeft s) <;> cases b (tensorLeft s) <;> cases right (tensorRight s) <;> decide

private theorem tensor_add_right {n m : Nat} (left : Observation (Fin n)) (a b : Observation (Fin m)) :
    tensorObservation left (addObservation a b) =
      addObservation (tensorObservation left a) (tensorObservation left b) := by
  funext s
  change (left (tensorLeft s) && Bool.xor (a (tensorRight s)) (b (tensorRight s))) =
    Bool.xor (left (tensorLeft s) && a (tensorRight s)) (left (tensorLeft s) && b (tensorRight s))
  cases left (tensorLeft s) <;> cases a (tensorRight s) <;> cases b (tensorRight s) <;> decide

/-- The product of two linear combinations is in the span of all products of generators. -/
theorem tensorRow_span {n m : Nat} {xs ys : List Nat} {f : Observation (Fin n)} {g : Observation (Fin m)}
    (left : rowSpan n xs f) (right : rowSpan m ys g) :
    rowSpan (n * m) (tensorRows n m xs ys) (tensorObservation f g) := by
  induction left with
  | zero => rw [tensor_zero_left]; exact .zero
  | @add a b _ _ iha ihb => rw [tensor_add_left]; exact .add iha ihb
  | generator given =>
    obtain ⟨a, present, rfl⟩ := given
    induction right with
    | zero => rw [tensor_zero_right]; exact .zero
    | @add b c _ _ ihb ihc => rw [tensor_add_right]; exact .add ihb ihc
    | generator other =>
      obtain ⟨b, listed, rfl⟩ := other
      exact .generator ⟨tensorRow n m a b, List.mem_flatMap.mpr
        ⟨a, present, List.mem_map.mpr ⟨b, listed, rfl⟩⟩, (tensorRow_observation n m a b).symm⟩

private theorem triangular_cons_iff (n : Nat) (p : PivotRow) (rest : List PivotRow) :
    triangular n (p :: rest) = true ↔
      p.pivot < n ∧ p.row.testBit p.pivot = true ∧
      (∀ q ∈ rest, q.row.testBit p.pivot = false) ∧ triangular n rest = true := by
  simp only [triangular, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨fits, set⟩, later⟩, tail⟩
    exact ⟨fits, set, later, tail⟩
  · rintro ⟨fits, set, later, tail⟩
    exact ⟨⟨⟨fits, set⟩, later⟩, tail⟩

private theorem triangular_reflexive (n : Nat) (basis : List PivotRow)
    (valid : triangular n basis = true) (row : PivotRow) (found : row ∈ basis) :
    row.pivot < n ∧ row.row.testBit row.pivot = true := by
  induction basis with
  | nil => cases found
  | cons head tail ih =>
    obtain ⟨fits, set, _, smaller⟩ := (triangular_cons_iff n head tail).mp valid
    rcases List.mem_cons.mp found with rfl | later
    · exact ⟨fits, set⟩
    · exact ih smaller later

private theorem triangular_append (n : Nat) (first rest : List PivotRow)
    (left : triangular n first = true) (right : triangular n rest = true)
    (across : ∀ a ∈ first, ∀ b ∈ rest, b.row.testBit a.pivot = false) :
    triangular n (first ++ rest) = true := by
  induction first with
  | nil => exact right
  | cons p ps ih =>
    obtain ⟨fits, set, later, valid⟩ := (triangular_cons_iff n p ps).mp left
    refine (triangular_cons_iff n p (ps ++ rest)).mpr ⟨fits, set, ?_, ?_⟩
    · intro q found
      rcases List.mem_append.mp found with small | big
      · exact later q small
      · exact across p (List.mem_cons_self ..) q big
    · exact ih valid fun a found => across a (List.mem_cons_of_mem _ found)

private def tensorPivot (n m : Nat) (a b : PivotRow) : PivotRow :=
  ⟨a.pivot * m + b.pivot, tensorRow n m a.row b.row, 0⟩

def tensorBasis (n m : Nat) (xs ys : List PivotRow) : List PivotRow :=
  xs.flatMap fun a => ys.map (tensorPivot n m a)

private theorem tensor_one (n m : Nat) (a : PivotRow) (ys : List PivotRow)
    (fitsA : a.pivot < n) (setA : a.row.testBit a.pivot = true) (right : triangular m ys = true) :
    triangular (n * m) (ys.map (tensorPivot n m a)) = true := by
  induction ys with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨fitsB, setB, zeroes, remaining⟩ := (triangular_cons_iff m b bs).mp right
    refine (triangular_cons_iff (n * m) (tensorPivot n m a b) _).mpr ⟨?_, ?_, ?_, ih remaining⟩
    · change a.pivot * m + b.pivot < n * m
      have bound : (a.pivot + 1) * m ≤ n * m := Nat.mul_le_mul_right m (by omega)
      rw [Nat.add_mul, Nat.one_mul] at bound
      omega
    · change (tensorRow n m a.row b.row).testBit (a.pivot * m + b.pivot) = true
      rw [tensorRow_at _ _ _ _ _ _ fitsA fitsB, setA, setB]
      rfl
    · intro p found
      obtain ⟨q, listed, rfl⟩ := List.mem_map.mp found
      change (tensorRow n m a.row q.row).testBit (a.pivot * m + b.pivot) = false
      rw [tensorRow_at _ _ _ _ _ _ fitsA fitsB, zeroes q listed]
      exact Bool.and_false _

theorem tensorBasis_triangular (n m : Nat) (xs ys : List PivotRow)
    (left : triangular n xs = true) (right : triangular m ys = true) :
    triangular (n * m) (tensorBasis n m xs ys) = true := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨fitsA, setA, zeroes, remaining⟩ := (triangular_cons_iff n a rest).mp left
    apply triangular_append (n * m) (ys.map (tensorPivot n m a)) (tensorBasis n m rest ys)
      (tensor_one n m a ys fitsA setA right) (ih remaining)
    intro first found later listed
    obtain ⟨b, inRight, rfl⟩ := List.mem_map.mp found
    obtain ⟨c, inLeftTail, line⟩ := List.mem_flatMap.mp listed
    obtain ⟨d, _, rfl⟩ := List.mem_map.mp line
    change (tensorRow n m c.row d.row).testBit (a.pivot * m + b.pivot) = false
    rw [tensorRow_at _ _ _ _ _ _ fitsA (triangular_reflexive m ys right b inRight).1, zeroes c inLeftTail]
    rfl

theorem tensorBasis_length (n m : Nat) (xs ys : List PivotRow) :
    (tensorBasis n m xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [tensorBasis]
  | cons _ rest ih =>
    simp only [tensorBasis, List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.add_mul, Nat.one_mul]
    change ys.length + (tensorBasis n m rest ys).length = rest.length * ys.length + ys.length
    rw [ih, Nat.add_comm]

theorem tensorBasis_spans (n m : Nat) (xs ys : List PivotRow) (left right : List Nat)
    (spansLeft : ∀ p ∈ xs, rowSpan n left (rowObservation n p.row))
    (spansRight : ∀ q ∈ ys, rowSpan m right (rowObservation m q.row))
    (p : PivotRow) (present : p ∈ tensorBasis n m xs ys) :
    rowSpan (n * m) (tensorRows n m left right) (rowObservation (n * m) p.row) := by
  obtain ⟨a, first, found⟩ := List.mem_flatMap.mp present
  obtain ⟨b, second, rfl⟩ := List.mem_map.mp found
  rw [show (tensorPivot n m a b).row = tensorRow n m a.row b.row from rfl, tensorRow_observation]
  exact tensorRow_span (spansLeft a first) (spansRight b second)

/-- The joint endpoint query for independent copies tests membership in every factor. -/
def tensorPowerRows (n : Nat) (rows : List Nat) : Nat → List Nat
  | 0 => [1]
  | copies + 1 => tensorRows (n ^ copies) n (tensorPowerRows n rows copies) rows

private def tensorPowerBasis (n : Nat) (basis : List PivotRow) : Nat → List PivotRow
  | 0 => [⟨0,1,0⟩]
  | copies + 1 => tensorBasis (n ^ copies) n (tensorPowerBasis n basis copies) basis

private theorem tensorPowerBasis_spec (n : Nat) (rows : List Nat) (basis : List PivotRow)
    (checked : triangular n basis = true)
    (spans : ∀ row ∈ basis, rowSpan n rows (rowObservation n row.row)) (copies : Nat) :
    let powered := tensorPowerBasis n basis copies
    triangular (n ^ copies) powered = true ∧ powered.length = basis.length ^ copies ∧
      ∀ row ∈ powered, rowSpan (n ^ copies) (tensorPowerRows n rows copies) (rowObservation (n ^ copies) row.row) := by
  induction copies with
  | zero =>
    refine ⟨rfl, rfl, ?_⟩
    intro p listed
    have eq : p = ⟨0,1,0⟩ := List.mem_singleton.mp listed
    exact .generator ⟨1, List.mem_cons_self .., by rw [eq]⟩
  | succ copies ih =>
    obtain ⟨previous, size, generators⟩ := ih
    refine ⟨tensorBasis_triangular _ _ _ _ previous checked, ?_, ?_⟩
    · rw [tensorPowerBasis, tensorBasis_length, size, Nat.pow_succ]
    · exact tensorBasis_spans _ _ _ _ _ _ generators spans

/-- Linear readout of joint membership on independent copies multiplies the lower bound,
even when the feature encoder is shared by all copies and can be nonlinear. -/
theorem tensorPower_linear_features (n : Nat) (rows : List Nat) (basis : List PivotRow)
    (verified : verifyBasis n rows basis = true) (copies : Nat) (features : List Nat)
    (reads : ∀ row ∈ tensorPowerRows n rows copies,
      rowSpan (n ^ copies) features (rowObservation (n ^ copies) row)) :
    basis.length ^ copies ≤ features.length := by
  have checked := verified
  simp only [verifyBasis, Bool.and_eq_true] at checked
  have spans (row : PivotRow) (found : row ∈ basis) : rowSpan n rows (rowObservation n row.row) :=
    (verifyBasis_span verified _).mpr (.generator ⟨row.row, List.mem_map.mpr ⟨row, found, rfl⟩, rfl⟩)
  obtain ⟨triangles, count, generated⟩ := tensorPowerBasis_spec n rows basis checked.1.1 spans copies
  have lower := rank_le_linear_features (n ^ copies) (tensorPowerBasis n basis copies) features
    triangles (fun row found => rowSpan_trans reads (generated row found))
  exact count ▸ lower

end CVLab

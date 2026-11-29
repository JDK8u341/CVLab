import CVLab.TwoRowDynamics

namespace CVLab

def packedTwoRowStep (rule : Rule) (w : Nat) : InteriorBits w 2 → InteriorBits w 2 :=
  stripAdvance rule w 2 0

theorem packedTwoRowStep_same_rule (w : Nat) :
    packedTwoRowStep highLife w = packedTwoRowStep life w :=
  funext fun state => (twoRow_stripAdvance_same_rule w 0 state).symm

def packedTwoRowCoord (i : Fin (w * 2)) : Observation (InteriorBits w 2) := fun s => s.val.testBit i.val

def packedTwoRowLevel (rule : Rule) (w t : Nat) : List Nat :=
  (List.finRange (w * 2)).map fun i => tabulate (coordAt (packedTwoRowStep rule w) (packedTwoRowCoord i) t)

def packedTwoRowRows (rule : Rule) (w t : Nat) : List Nat :=
  (List.range (t + 1)).flatMap (packedTwoRowLevel rule w)

theorem packedTwoRowRows_succ (rule : Rule) (w t : Nat) :
    packedTwoRowRows rule w (t + 1) = packedTwoRowRows rule w t ++ packedTwoRowLevel rule w (t + 1) := by
  simp only [packedTwoRowRows, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

theorem packedTwoRowRows_zero (rule : Rule) (w : Nat) :
    packedTwoRowRows rule w 0 = packedTwoRowLevel rule w 0 := by
  change packedTwoRowLevel rule w 0 ++ [] = _
  simp

theorem packedTwoRowRows_iff (rule : Rule) (w t : Nat) (f : Observation (InteriorBits w 2)) :
    rowSpan (2 ^ (w * 2)) (packedTwoRowRows rule w t) f ↔
      HorizonSpan (packedTwoRowStep rule w) packedTwoRowCoord t f := by
  have one (g : Observation (InteriorBits w 2)) :
      (∃ row ∈ packedTwoRowRows rule w t, g = rowObservation (2 ^ (w * 2)) row) ↔
      (∃ i time, time ≤ t ∧ g = coordAt (packedTwoRowStep rule w) (packedTwoRowCoord i) time) := by
    simp only [packedTwoRowRows, packedTwoRowLevel, List.mem_flatMap, List.mem_range, List.mem_map,
      mem_finRange, true_and, Nat.lt_succ_iff]
    constructor
    · rintro ⟨row, ⟨time, bound, cell, rfl⟩, eq⟩
      rw [tabulate_observation] at eq
      exact ⟨cell, time, bound, eq⟩
    · rintro ⟨cell, time, bound, rfl⟩
      exact ⟨_, ⟨time, bound, cell, rfl⟩, (tabulate_observation _).symm⟩
  constructor <;> intro member <;> induction member with
  | zero => exact .zero
  | generator seed => first | exact .generator ((one _).mp seed) | exact .generator ((one _).mpr seed)
  | add _ _ left right => exact .add left right

theorem packedTwoRowRows_plateau {rule : Rule} {w t : Nat} {basis : List PivotRow}
    (early : verifyBasis (2 ^ (w * 2)) (packedTwoRowRows rule w t) basis = true)
    (late : verifyBasis (2 ^ (w * 2)) (packedTwoRowRows rule w (t + 1)) basis = true)
    (f : Observation (InteriorBits w 2)) :
    OrbitSpan (packedTwoRowStep rule w) packedTwoRowCoord f ↔
      rowSpan (2 ^ (w * 2)) (packedTwoRowRows rule w t) f := by
  have plateau {g : Observation (InteriorBits w 2)} :
      HorizonSpan (packedTwoRowStep rule w) packedTwoRowCoord (t + 1) g →
        HorizonSpan (packedTwoRowStep rule w) packedTwoRowCoord t g :=
    (packedTwoRowRows_iff rule w t g).mp ∘ (verifyBasis_span early g).mpr ∘
      (verifyBasis_span late g).mp ∘ (packedTwoRowRows_iff rule w (t + 1) g).mpr
  exact (horizonSpan_eq_of_plateau plateau f).symm.trans (packedTwoRowRows_iff rule w t f).symm

def unpackDoubleRow (w : Nat) (state : InteriorBits w 2) : DoubleRowState w :=
  fun column => (state.val.testBit column.val, state.val.testBit (column.val + w))

def packDoubleRow (w : Nat) (state : DoubleRowState w) : InteriorBits w 2 :=
  ⟨packBits (fun i => if first : i < w then (state ⟨i, first⟩).1 else
      if second : i - w < w then (state ⟨i - w, second⟩).2 else false) 0 (w * 2), packBits_bound _ _⟩

theorem pack_unpackDoubleRow (w : Nat) (state : InteriorBits w 2) :
    packDoubleRow w (unpackDoubleRow w state) = state := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < w * 2
  · simp only [packDoubleRow, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos inside]
    by_cases top : i < w
    · rw [dif_pos top]
      rfl
    · have bottom : i - w < w := by omega
      rw [dif_neg top, dif_pos bottom]
      change state.val.testBit (i - w + w) = state.val.testBit i
      rw [Nat.sub_add_cancel (by omega)]
  · have clear : state.val.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le state.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt inside)))
    simp only [packDoubleRow, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_neg inside, clear]

theorem unpack_packDoubleRow (w : Nat) (state : DoubleRowState w) :
    unpackDoubleRow w (packDoubleRow w state) = state := by
  funext column
  have top : column.val < w * 2 := by have := column.isLt; omega
  have bottom : column.val + w < w * 2 := by have := column.isLt; omega
  have notTop : ¬ column.val + w < w := by omega
  simp only [unpackDoubleRow, packDoubleRow, testBit_packBits, Nat.zero_le, Nat.zero_add, true_and,
    if_pos top, if_pos bottom, dif_pos column.isLt, dif_neg notTop, Nat.add_sub_cancel, Prod.eta, Fin.eta]

private def columnChangesFrom (w : Nat) (state : DoubleRowState w) :
    List (SlotChange fun _ : Fin w => DoubleColumn) :=
  (List.finRange w).map fun slot => ⟨slot, (false,false), state slot⟩

/-- The part of an observation that disappears when any column is held at zero. -/
def allColumnProjection (w : Nat) (f : Observation (InteriorBits w 2)) : Observation (InteriorBits w 2) :=
  fun packed =>
    let state := unpackDoubleRow w packed
    slotDifferences (columnChangesFrom w state) (fun columns => f (packDoubleRow w columns)) state

theorem allColumnProjection_zero (w : Nat) : allColumnProjection w zeroObservation = zeroObservation := by
  funext state
  simp only [allColumnProjection]
  exact congrFun (slotDifferences_zero _) _

theorem allColumnProjection_add (w : Nat) (f g : Observation (InteriorBits w 2)) :
    allColumnProjection w (addObservation f g) =
      addObservation (allColumnProjection w f) (allColumnProjection w g) := by
  funext state
  exact congrFun (slotDifferences_add _ (fun columns => f (packDoubleRow w columns))
    (fun columns => g (packDoubleRow w columns))) _

theorem allColumnProjection_vanishes (w degree : Nat) (f : Observation (InteriorBits w 2))
    (less : degree < w) (low : SlotDegree degree (fun columns => f (packDoubleRow w columns))) :
    allColumnProjection w f = zeroObservation := by
  funext packed
  let state := unpackDoubleRow w packed
  have distinct : ((columnChangesFrom w state).map SlotChange.slot).Nodup := by
    simpa only [columnChangesFrom, List.map_map, Function.comp_def, List.map_id'] using finRange_distinct w
  have enough : degree < (columnChangesFrom w state).length := by simpa [columnChangesFrom] using less
  exact congrFun (slotDegree_annihilated low _ distinct enough) state

def projectPackedRow (w row : Nat) : Nat :=
  tabulate (allColumnProjection w (rowObservation (2 ^ (w * 2)) row))

def AllColumnOrbitSpan (rule : Rule) (w : Nat) : Observation (InteriorBits w 2) → Prop :=
  BoolSpan (fun f => ∃ coordinate time, f = allColumnProjection w
    (coordAt (packedTwoRowStep rule w) (packedTwoRowCoord coordinate) time))

theorem allColumnOrbit_same_rule (w : Nat) : AllColumnOrbitSpan highLife w = AllColumnOrbitSpan life w := by
  unfold AllColumnOrbitSpan
  rw [packedTwoRowStep_same_rule]

theorem allColumnOrbit_iff_verified {rule : Rule} {w t : Nat} {ordinary : List PivotRow}
    (early : verifyBasis (2 ^ (w * 2)) (packedTwoRowRows rule w t) ordinary = true)
    (late : verifyBasis (2 ^ (w * 2)) (packedTwoRowRows rule w (t + 1)) ordinary = true)
    (f : Observation (InteriorBits w 2)) :
    AllColumnOrbitSpan rule w f ↔
      rowSpan (2 ^ (w * 2)) ((packedTwoRowRows rule w t).map (projectPackedRow w)) f := by
  have projected {g : Observation (InteriorBits w 2)}
      (input : rowSpan (2 ^ (w * 2)) (packedTwoRowRows rule w t) g) :
      rowSpan (2 ^ (w * 2)) ((packedTwoRowRows rule w t).map (projectPackedRow w))
        (allColumnProjection w g) := by
    induction input with
    | zero => rw [allColumnProjection_zero]; exact .zero
    | generator gen =>
      obtain ⟨row, present, rfl⟩ := gen
      exact .generator ⟨projectPackedRow w row, List.mem_map.mpr ⟨row, present, rfl⟩,
        (tabulate_observation _).symm⟩
    | add _ _ left right => rw [allColumnProjection_add]; exact .add left right
  constructor
  · intro member
    induction member with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨coordinate, time, rfl⟩ := seed
      exact projected ((packedTwoRowRows_plateau early late _).mp (.generator ⟨coordinate, time, rfl⟩))
    | add _ _ left right => exact .add left right

  · intro member
    induction member with
    | zero => exact .zero
    | generator seed =>
      obtain ⟨row, present, rfl⟩ := seed
      obtain ⟨original, originalPresent, rfl⟩ := List.mem_map.mp present
      simp only [projectPackedRow, tabulate_observation]
      simp only [packedTwoRowRows, packedTwoRowLevel, List.mem_flatMap, List.mem_map] at originalPresent
      obtain ⟨time, _, coordinate, _, rfl⟩ := originalPresent
      simp only [tabulate_observation]
      exact .generator ⟨coordinate, time, rfl⟩
    | add _ _ left right => exact .add left right

structure TruthBasis (space : Observation (Fin n) → Prop) (basis : List PivotRow) (dimension : Nat) : Prop where
  length : basis.length = dimension
  spans : ∀ f, space f ↔ rowSpan n (basis.map PivotRow.row) f
  independent : ∀ flags, flags.length = basis.length → true ∈ flags →
    rowObservation n (xorFlags basis flags) ≠ zeroObservation

theorem truth_basis_of_verified {space : Observation (Fin n) → Prop} {basis : List PivotRow}
    {rows : List Nat} {dimension : Nat} (size : basis.length = dimension)
    (checks : verifyBasis n rows basis = true) (spans : ∀ f, space f ↔ rowSpan n rows f) :
    TruthBasis space basis dimension :=
  ⟨size, fun f => (spans f).trans (verifyBasis_span checks f), verifyBasis_independent checks⟩

end CVLab

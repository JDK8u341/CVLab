import CVLab.InteractionSpectrum
import CVLab.TwoRowRank

namespace CVLab

private def columnPairs : Fin 3 → List (Fin 3)
  | 0 => [0, 1]
  | 1 => [0, 2]
  | _ => [1, 2]

private theorem columnPairs_distinct (i : Fin 3) : (columnPairs i).Nodup :=
  (by decide +kernel : ∀ test : Fin 3, (columnPairs test).Nodup) i

private theorem columnPairs_length (i : Fin 3) : (columnPairs i).length = 2 :=
  (by decide +kernel : ∀ test : Fin 3, (columnPairs test).length = 2) i

private theorem columnPairs_cover (a b : Fin 3) (distinct : a ≠ b) :
    ∃ test : Fin 3, ([a, b] : List (Fin 3)).Perm (columnPairs test) := by
  have found : ∀ a b : Fin 3, a ≠ b →
      (List.finRange 3).any (fun i => ([a,b] : List (Fin 3)).isPerm (columnPairs i)) = true := by
    decide +kernel
  obtain ⟨i, _, permutes⟩ := List.any_eq_true.mp (found a b distinct)
  exact ⟨i, List.isPerm_iff.mp permutes⟩

private def testAt (address : Fin 192) : Fin 3 :=
  ⟨address.val / 64, by have := address.isLt; omega⟩

private def boardAt (address : Fin 192) : InteriorBits 3 2 :=
  ⟨address.val % 64, Nat.mod_lt _ (by decide)⟩

private def pairAddress (test : Fin 3) (state : InteriorBits 3 2) : Fin 192 :=
  ⟨state.val + 64 * test.val, by
    have bound := state.isLt
    have := test.isLt
    change state.val < 64 at bound
    omega⟩

private theorem testAt_address (test : Fin 3) (state : InteriorBits 3 2) :
    testAt (pairAddress test state) = test := by
  apply Fin.ext
  change (state.val + 64 * test.val) / 64 = test.val
  have bound : state.val < 64 := state.isLt
  omega

private theorem boardAt_address (test : Fin 3) (state : InteriorBits 3 2) :
    boardAt (pairAddress test state) = state := by
  apply Fin.ext
  change (state.val + 64 * test.val) % 64 = state.val
  have bound : state.val < 64 := state.isLt
  omega

def pairColumnProjection (f : Observation (InteriorBits 3 2)) : Observation (Fin 192) := fun address =>
  anchoredDifferences (fun _ : Fin 3 => (false, false)) (columnPairs (testAt address))
    (fun columns => f (packDoubleRow 3 columns)) (unpackDoubleRow 3 (boardAt address))

theorem pairColumnProjection_zero : pairColumnProjection zeroObservation = zeroObservation := by
  funext address
  change anchoredDifferences _ (columnPairs (testAt address)) zeroObservation
    (unpackDoubleRow 3 (boardAt address)) = _
  rw [anchoredDifferences_const_zero]
  rfl

theorem pairColumnProjection_add (f g : Observation (InteriorBits 3 2)) :
    pairColumnProjection (addObservation f g) =
      addObservation (pairColumnProjection f) (pairColumnProjection g) := by
  funext address
  exact congrFun (anchoredDifferences_add _ (columnPairs (testAt address))
    (fun columns => f (packDoubleRow 3 columns)) (fun columns => g (packDoubleRow 3 columns))) _

theorem pairColumnProjection_exact_kernel (f : Observation (InteriorBits 3 2)) :
    pairColumnProjection f = zeroObservation ↔
      SlotDegree 1 (fun columns => f (packDoubleRow 3 columns)) := by
  let anchor : DoubleRowState 3 := fun _ => (false, false)
  let read : Observation (DoubleRowState 3) := fun columns => f (packDoubleRow 3 columns)
  rw [anchoredDifferences_degree_iff anchor (List.finRange 3) mem_finRange (finRange_distinct _) 1 read]
  constructor
  · intro zero tested distinct count
    match tested with
    | [a,b] =>
      have ne : a ≠ b := by
        intro same
        subst b
        exact ((List.nodup_cons.mp distinct).1 (by simp)).elim
      obtain ⟨test, permutes⟩ := columnPairs_cover a b ne
      rw [anchoredDifferences_perm anchor permutes]
      funext columns
      have image := congrFun zero (pairAddress test (packDoubleRow 3 columns))
      simp only [pairColumnProjection, testAt_address, boardAt_address, unpack_packDoubleRow,
        zeroObservation] at image
      exact image
    | [] => simp at count
    | [_] => simp at count
    | _ :: _ :: _ :: _ => simp at count
  · intro zero
    funext address
    change anchoredDifferences anchor (columnPairs (testAt address)) read (unpackDoubleRow 3 (boardAt address)) =
      zeroObservation address
    rw [zero _ (columnPairs_distinct _) (columnPairs_length _)]
    rfl

theorem pairColumnProjection_eq_iff_lowDifference (f g : Observation (InteriorBits 3 2)) :
    pairColumnProjection f = pairColumnProjection g ↔
      SlotDegree 1 (fun columns => addObservation f g (packDoubleRow 3 columns)) := by
  have scalar : ∀ a b : Bool, a = b ↔ Bool.xor a b = false := by decide
  rw [← pairColumnProjection_exact_kernel, pairColumnProjection_add]
  constructor
  · intro same
    funext address
    exact (scalar _ _).mp (congrFun same address)
  · intro vanish
    funext address
    exact (scalar _ _).mpr (congrFun vanish address)

def PairColumnOrbitImage (rule : Rule) (g : Observation (Fin 192)) : Prop :=
  ∃ f, OrbitSpan (packedTwoRowStep rule 3) packedTwoRowCoord f ∧ pairColumnProjection f = g

theorem pairColumnOrbit_same_rule : PairColumnOrbitImage highLife = PairColumnOrbitImage life := by
  unfold PairColumnOrbitImage
  rw [packedTwoRowStep_same_rule]

def projectPairPackedRow (row : Nat) : Nat :=
  tabulate (pairColumnProjection (rowObservation 64 row))

theorem pairColumnOrbit_iff_verified {rule : Rule} {t : Nat} {ordinary : List PivotRow}
    (early : verifyBasis 64 (packedTwoRowRows rule 3 t) ordinary = true)
    (late : verifyBasis 64 (packedTwoRowRows rule 3 (t + 1)) ordinary = true)
    (g : Observation (Fin 192)) :
    PairColumnOrbitImage rule g ↔ rowSpan 192 ((packedTwoRowRows rule 3 t).map projectPairPackedRow) g := by
  constructor
  · rintro ⟨f, orbit, rfl⟩
    have rows := (packedTwoRowRows_plateau early late f).mp orbit
    clear orbit
    induction rows with
    | zero => rw [pairColumnProjection_zero]; exact .zero
    | generator original =>
      obtain ⟨row, present, rfl⟩ := original
      exact .generator ⟨projectPairPackedRow row, List.mem_map.mpr ⟨row, present, rfl⟩,
        (tabulate_observation _).symm⟩
    | add _ _ left right => rw [pairColumnProjection_add]; exact .add left right
  · intro member
    induction member with
    | zero => exact ⟨zeroObservation, .zero, pairColumnProjection_zero⟩
    | generator current =>
      obtain ⟨tabulated, present, rfl⟩ := current
      obtain ⟨row, member, rfl⟩ := List.mem_map.mp present
      exact ⟨rowObservation 64 row, (packedTwoRowRows_plateau early late _).mpr
        (.generator ⟨row, member, rfl⟩), (tabulate_observation _).symm⟩
    | add _ _ left right =>
      obtain ⟨a, aMem, rfl⟩ := left
      obtain ⟨b, bMem, rfl⟩ := right
      exact ⟨addObservation a b, .add aMem bMem, pairColumnProjection_add a b⟩

theorem twoByThree_orbit_vacuum (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (f : Observation (InteriorBits 3 2))
    (span : OrbitSpan (packedTwoRowStep rule 3) packedTwoRowCoord f) : f 0 = false := by
  have fixed : packedTwoRowStep rule 3 0 = 0 := by
    rcases supported with rfl | rfl <;> decide +kernel
  induction span with
  | zero => rfl
  | generator generator =>
    obtain ⟨i, t, rfl⟩ := generator
    induction t with
    | zero => simp [coordAt, packedTwoRowCoord]
    | succ t ih => simpa only [coordAt, pullback, fixed] using ih
  | add _ _ left right => simp only [addObservation, left, right, Bool.false_xor]

theorem twoByThree_degree_zero (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (f : Observation (InteriorBits 3 2)) (span : OrbitSpan (packedTwoRowStep rule 3) packedTwoRowCoord f)
    (low : SlotDegree 0 (fun columns => f (packDoubleRow 3 columns))) : f = zeroObservation := by
  funext state
  have same := slotDegree_zero_constant low (unpackDoubleRow 3 state) (unpackDoubleRow 3 0)
  simpa only [pack_unpackDoubleRow, twoByThree_orbit_vacuum rule supported f span, zeroObservation] using same

end CVLab

import CVLab.AnchoredInteractions
import CVLab.Certificates.TwoRowLift

namespace CVLab

theorem allColumnProjection_as_anchored (w : Nat) (f : Observation (InteriorBits w 2))
    (packed : InteriorBits w 2) :
    allColumnProjection w f packed =
      anchoredDifferences (fun _ : Fin w => (false, false)) (List.finRange w)
        (fun columns => f (packDoubleRow w columns)) (unpackDoubleRow w packed) := by
  rw [anchoredDifferences_at _ _ (finRange_distinct w)]
  rfl

theorem allColumnProjection_complete_kernel (w : Nat) (positive : 0 < w) (f : Observation (InteriorBits w 2)) :
    allColumnProjection w f = zeroObservation ↔
      SlotDegree (w - 1) (fun columns => f (packDoubleRow w columns)) := by
  have localKernel :=
    anchoredDifferences_complete_kernel (fun _ : Fin w => (false, false)) (List.finRange w)
      mem_finRange (finRange_distinct w) (by simpa using positive) (fun columns => f (packDoubleRow w columns))
  rw [List.length_finRange] at localKernel
  rw [← localKernel]
  constructor
  · intro vanish
    funext columns
    have atPacked := congrFun vanish (packDoubleRow w columns)
    rw [allColumnProjection_as_anchored, unpack_packDoubleRow] at atPacked
    exact atPacked
  · intro vanish
    funext packed
    rw [allColumnProjection_as_anchored, vanish]
    rfl

theorem allColumnProjection_idempotent (w : Nat) (f : Observation (InteriorBits w 2)) :
    allColumnProjection w (allColumnProjection w f) = allColumnProjection w f := by
  funext packed
  rw [allColumnProjection_as_anchored, allColumnProjection_as_anchored w f packed]
  have compose : (fun columns => allColumnProjection w f (packDoubleRow w columns)) =
      anchoredDifferences (fun _ : Fin w => (false, false)) (List.finRange w)
        (fun columns => f (packDoubleRow w columns)) := by
    funext columns
    rw [allColumnProjection_as_anchored, unpack_packDoubleRow]
  rw [compose, anchoredDifferences_idempotent]

theorem allColumnProjection_eq_iff_lowDifference (w : Nat) (positive : 0 < w)
    (f g : Observation (InteriorBits w 2)) :
    allColumnProjection w f = allColumnProjection w g ↔
      SlotDegree (w - 1) (fun columns => addObservation f g (packDoubleRow w columns)) := by
  have scalar : ∀ a b : Bool, a = b ↔ Bool.xor a b = false := by decide
  rw [← allColumnProjection_complete_kernel w positive, allColumnProjection_add]
  constructor
  · intro same
    funext packed
    exact (scalar _ _).mp (congrFun same packed)
  · intro disjoint
    funext packed
    exact (scalar _ _).mpr (congrFun disjoint packed)

theorem allColumnOrbitSpan_image (rule : Rule) (w : Nat) (g : Observation (InteriorBits w 2)) :
    AllColumnOrbitSpan rule w g ↔
      ∃ f, OrbitSpan (packedTwoRowStep rule w) packedTwoRowCoord f ∧ allColumnProjection w f = g := by
  constructor
  · intro member
    induction member with
    | zero => exact ⟨zeroObservation, .zero, allColumnProjection_zero w⟩
    | generator seed =>
      obtain ⟨coordinate, time, rfl⟩ := seed
      exact ⟨_, .generator ⟨coordinate, time, rfl⟩, rfl⟩
    | add _ _ left right =>
      obtain ⟨a, aMem, rfl⟩ := left
      obtain ⟨b, bMem, rfl⟩ := right
      exact ⟨addObservation a b, .add aMem bMem, allColumnProjection_add w a b⟩
  · rintro ⟨f, member, rfl⟩
    induction member with
    | zero => rw [allColumnProjection_zero]; exact .zero
    | generator seed =>
      obtain ⟨coordinate, time, rfl⟩ := seed
      exact .generator ⟨coordinate, time, rfl⟩
    | add _ _ left right => rw [allColumnProjection_add]; exact .add left right

abbrev TwoRowOrbitObservation (rule : Rule) (w : Nat) :=
  {f : Observation (InteriorBits w 2) // OrbitSpan (packedTwoRowStep rule w) packedTwoRowCoord f}

def lowerColumnSetoid (rule : Rule) (w : Nat) : Setoid (TwoRowOrbitObservation rule w) where
  r a b := allColumnProjection w a.val = allColumnProjection w b.val
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

def lowerColumnQuotient (rule : Rule) (w : Nat) := Quotient (lowerColumnSetoid rule w)

theorem lowerColumnQuotient_eq_iff (rule : Rule) (w : Nat) (positive : 0 < w)
    (a b : TwoRowOrbitObservation rule w) :
    (Quotient.mk (lowerColumnSetoid rule w) a : lowerColumnQuotient rule w) = Quotient.mk _ b ↔
      SlotDegree (w - 1) (fun columns => addObservation a.val b.val (packDoubleRow w columns)) := by
  exact ⟨fun equal => (allColumnProjection_eq_iff_lowDifference w positive _ _).mp (Quotient.exact equal),
    fun low => Quotient.sound ((allColumnProjection_eq_iff_lowDifference w positive _ _).mpr low)⟩

def projectLowerColumnQuotient (rule : Rule) (w : Nat) :
    lowerColumnQuotient rule w → {g : Observation (InteriorBits w 2) // AllColumnOrbitSpan rule w g} :=
  Quotient.lift
    (fun a => ⟨allColumnProjection w a.val, (allColumnOrbitSpan_image rule w _).mpr ⟨a.val, a.property, rfl⟩⟩)
    (fun _ _ same => Subtype.ext same)

theorem projectLowerColumnQuotient_injective (rule : Rule) (w : Nat)
    (a b : lowerColumnQuotient rule w)
    (same : projectLowerColumnQuotient rule w a = projectLowerColumnQuotient rule w b) : a = b := by
  induction a using Quotient.inductionOn
  rename_i a
  induction b using Quotient.inductionOn
  rename_i b
  exact Quotient.sound (congrArg Subtype.val same)

theorem projectLowerColumnQuotient_surjective (rule : Rule) (w : Nat)
    (g : {g : Observation (InteriorBits w 2) // AllColumnOrbitSpan rule w g}) :
    ∃ value, projectLowerColumnQuotient rule w value = g := by
  obtain ⟨original, member, same⟩ := (allColumnOrbitSpan_image rule w g.val).mp g.property
  exact ⟨Quotient.mk _ ⟨original, member⟩, Subtype.ext same⟩

end CVLab

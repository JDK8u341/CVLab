import CVLab.StripLift
import CVLab.TwoStripFeedback

namespace CVLab

universe u v

variable {Left : Type u} {Right : Type v}

/-- The four-corner GF(2) sum vanishes for every sum of separate observations. -/
theorem separate_observations_four_corners (left : Observation Left) (right : Observation Right)
    (a₀ a₁ : Left) (b₀ b₁ : Right) :
    Bool.xor (Bool.xor (Bool.xor (left a₀) (right b₀)) (Bool.xor (left a₀) (right b₁)))
      (Bool.xor (Bool.xor (left a₁) (right b₀)) (Bool.xor (left a₁) (right b₁))) = false := by
  cases left a₀ <;> cases left a₁ <;> cases right b₀ <;> cases right b₁ <;> decide

def SeparateObservation (f : Observation (Left × Right)) : Prop :=
  ∃ left : Observation Left, ∃ right : Observation Right, ∀ a b, f (a, b) = Bool.xor (left a) (right b)

theorem separate_add {f g : Observation (Left × Right)} (sepF : SeparateObservation f)
    (sepG : SeparateObservation g) : SeparateObservation (addObservation f g) := by
  obtain ⟨leftF, rightF, eqF⟩ := sepF
  obtain ⟨leftG, rightG, eqG⟩ := sepG
  refine ⟨addObservation leftF leftG, addObservation rightF rightG, fun a b => ?_⟩
  rw [addObservation, eqF, eqG]
  change Bool.xor (Bool.xor (leftF a) (rightF b)) (Bool.xor (leftG a) (rightG b)) =
    Bool.xor (Bool.xor (leftF a) (leftG a)) (Bool.xor (rightF b) (rightG b))
  cases leftF a <;> cases rightF b <;> cases leftG a <;> cases rightG b <;> decide

theorem span_of_separate_observations {seed : Observation (Left × Right) → Prop}
    (separate : ∀ f, seed f → SeparateObservation f) {f : Observation (Left × Right)}
    (member : BoolSpan seed f) : SeparateObservation f := by
  induction member with
  | zero => exact ⟨zeroObservation, zeroObservation, fun _ _ => rfl⟩
  | generator original => exact separate _ original
  | add _ _ left right => exact separate_add left right

def coupledNextCountBit (rule : Rule) (a b : Fin 4) : Bool :=
  stripCountBit 2 1
    ((twoStripFeedback rule 1 1 2).emit
      ((twoStripFeedback rule 1 1 2).advance () (pairSplitStrip (a, b))) false)

theorem coupled_count_bit_four_cases (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    coupledNextCountBit rule 0 0 = false ∧ coupledNextCountBit rule 0 1 = false ∧
      coupledNextCountBit rule 3 0 = false ∧ coupledNextCountBit rule 3 1 = true := by
  rcases supported with rfl | rfl <;> decide +kernel

/-- Even arbitrary local coordinates cannot give a separate linear readout of this next seam bit. -/
theorem coupled_count_bit_not_separable (rule : Rule) (supported : rule = life ∨ rule = highLife) :
    ¬ ∃ left right : Observation (Fin 4), ∀ a b,
      coupledNextCountBit rule a b = Bool.xor (left a) (right b) := by
  rintro ⟨left, right, assumes⟩
  have corners := separate_observations_four_corners left right 0 3 0 1
  rw [← assumes 0 0, ← assumes 0 1, ← assumes 3 0, ← assumes 3 1] at corners
  obtain ⟨none, rightOnly, leftOnly, both⟩ := coupled_count_bit_four_cases rule supported
  rw [none, rightOnly, leftOnly, both] at corners
  contradiction

theorem coupled_count_bit_outside_local_span (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (seed : Observation (Fin 4 × Fin 4) → Prop) (localOnly : ∀ f, seed f → SeparateObservation f) :
    ¬ BoolSpan seed (fun state => coupledNextCountBit rule state.1 state.2) := by
  intro member
  exact coupled_count_bit_not_separable rule supported (span_of_separate_observations localOnly member)

end CVLab

import CVLab.ObservationPivots

namespace CVLab

/-- A finite list of features may compute arbitrary Boolean functions. -/
abbrev FeatureSpan {State : Type} (features : List (Observation State)) :
    Observation State → Prop :=
  BoolSpan (fun f => f ∈ features)

namespace FeatureSpan

theorem replace {State : Type} {a b : List (Observation State)} {f : Observation State}
    (generators : ∀ g ∈ a, FeatureSpan b g) (derived : FeatureSpan a f) : FeatureSpan b f := by
  induction derived with
  | zero => exact .zero
  | generator seed => exact generators _ seed
  | add _ _ left right => exact .add left right

theorem append_replace {State : Type} {a b c : List (Observation State)}
    (left : ∀ f, FeatureSpan a f ↔ FeatureSpan b f) (f : Observation State) :
    FeatureSpan (a ++ c) f ↔ FeatureSpan (b ++ c) f := by
  constructor <;> apply replace
  · intro g member
    rcases List.mem_append.mp member with before|after
    · exact replace (fun _ use => .generator (List.mem_append_left _ use)) ((left g).mp (.generator before))
    · exact .generator (List.mem_append_right _ after)
  · intro g member
    rcases List.mem_append.mp member with before|after
    · exact replace (fun _ use => .generator (List.mem_append_left _ use)) ((left g).mpr (.generator before))
    · exact .generator (List.mem_append_right _ after)

theorem prepend_replace {State : Type} {a b c : List (Observation State)}
    (right : ∀ f, FeatureSpan a f ↔ FeatureSpan b f) (f : Observation State) :
    FeatureSpan (c ++ a) f ↔ FeatureSpan (c ++ b) f := by
  constructor <;> apply replace
  · intro g member
    rcases List.mem_append.mp member with before|after
    · exact .generator (List.mem_append_left _ before)
    · exact replace (fun _ use => .generator (List.mem_append_right _ use)) ((right g).mp (.generator after))
  · intro g member
    rcases List.mem_append.mp member with before|after
    · exact .generator (List.mem_append_left _ before)
    · exact replace (fun _ use => .generator (List.mem_append_right _ use)) ((right g).mpr (.generator after))

theorem pull {State Other : Type} (address : Other → State) {features : List (Observation State)}
    {f : Observation State} (derived : FeatureSpan features f) :
    FeatureSpan (features.map fun g => g ∘ address) (f ∘ address) := by
  induction derived with
  | zero => exact .zero
  | generator member => exact .generator (List.mem_map_of_mem member)
  | add _ _ left right => exact .add left right

theorem pull_rows {State : Type} (address : State → Fin n) {rows : List Nat} {f : Observation (Fin n)}
    (derived : rowSpan n rows f) :
    FeatureSpan (rows.map fun row => rowObservation n row ∘ address) (f ∘ address) := by
  induction derived with
  | zero => exact .zero
  | generator member =>
    obtain ⟨row,present,rfl⟩ := member
    exact .generator (List.mem_map_of_mem present)
  | add _ _ left right => exact .add left right

def constant {State : Type} (b : Bool) : Observation State := fun _ => b

def centered {State : Type} (base : State) (f : Observation State) : Observation State :=
  fun x => Bool.xor (f x) (f base)

private theorem centered_add {State : Type} (base : State) (f g : Observation State) :
    centered base (addObservation f g) = addObservation (centered base f) (centered base g) := by
  funext x
  simp only [centered,addObservation]
  cases f x <;> cases f base <;> cases g x <;> cases g base <;> decide

private theorem centered_const {State : Type} (base : State) (b : Bool) :
    centered base (constant b) = zeroObservation := by
  funext x
  simp [centered,constant,zeroObservation]

theorem const_affine {State : Type} (features : List (Observation State)) (b : Bool) :
    FeatureSpan (constant true :: features) (constant b) := by
  cases b
  · exact .zero
  · exact .generator List.mem_cons_self

private theorem apply_center {State : Type} (base : State) (f : Observation State) :
    centered base f = addObservation f (constant (f base)) := rfl

theorem restore {State : Type} (base : State) (f : Observation State) :
    addObservation (centered base f) (constant (f base)) = f := by
  funext x
  simp [centered,constant,addObservation, Bool.xor_assoc]

/-- An affine readout is exactly a linear readout after taking differences at a common base point. -/
theorem affine_iff {State : Type} (base : State) (features : List (Observation State))
    (f : Observation State) :
    FeatureSpan (constant true :: features) f ↔
      FeatureSpan (features.map (centered base)) (centered base f) := by
  constructor
  · intro used
    induction used with
    | zero => exact .zero
    | generator member =>
      rcases List.mem_cons.mp member with same|inside
      · rw [same,centered_const]
        exact .zero
      · exact .generator (List.mem_map_of_mem inside)
    | add _ _ first second =>
      rw [centered_add]
      exact .add first second
  · intro used
    have lifted : FeatureSpan (constant true :: features) (centered base f) := by
      apply replace ?_ used
      intro g inside
      obtain ⟨original,present,rfl⟩ := List.mem_map.mp inside
      rw [apply_center]
      exact .add (.generator (List.mem_cons_of_mem _ present)) (const_affine _ _)
    rw [← restore base f]
    exact .add lifted (const_affine _ _)

end FeatureSpan

theorem rank_le_observation_features {State Probe : Type} (basis : List Probe)
    (observe : Probe → Observation State) (samples : Probe → List State)
    (diagonal : ∀ p ∈ basis, observationParity (samples p) (observe p) = true)
    (ordered : basis.Pairwise (fun earlier later => observationParity (samples earlier) (observe later) = false))
    (features : List (Observation State)) (spans : ∀ p ∈ basis, FeatureSpan features (observe p)) :
    basis.length ≤ features.length := by
  let size := basis.length
  let lift (obs : Observation State) : Observation (Fin size) :=
    fun i => observationParity (samples (basis.get i)) obs
  let coefficients := features.map fun obs => tabulate (lift obs)
  have projects (obs : Observation State) (member : FeatureSpan features obs) :
      rowSpan size coefficients (lift obs) := by
    induction member with
    | zero =>
      have gone : lift zeroObservation = zeroObservation := funext fun i => observationParity_zero _
      rw [gone]
      exact .zero
    | generator member =>
      exact .generator ⟨_,List.mem_map_of_mem member,(tabulate_observation _).symm⟩
    | @add f g _ _ hf hg =>
      have additive : lift (addObservation f g) = addObservation (lift f) (lift g) :=
        funext fun _ => observationParity_add _ _ _
      rw [additive]
      exact .add hf hg
  let rows := (List.finRange size).map (observationPivot id (fun i => lift (observe (basis.get i))))
  have checked : triangular size rows = true := by
    apply observationPivots_triangular
    · intro i _
      exact diagonal _ (List.getElem_mem i.isLt)
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj before
      rw [List.getElem_finRange,List.getElem_finRange]
      exact List.pairwise_iff_getElem.mp ordered i j (by simpa [size] using hi) (by simpa [size] using hj) before
  have bound := rank_le_linear_features size rows coefficients checked (by
    intro p member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    change rowSpan size coefficients (rowObservation size (tabulate (lift (observe (basis.get i)))))
    rw [tabulate_observation]
    exact projects _ (spans _ (List.getElem_mem i.isLt)))
  simpa only [rows,coefficients,List.length_map,List.length_finRange,size] using bound

end CVLab

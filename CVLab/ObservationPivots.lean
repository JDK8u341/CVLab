import CVLab.FiniteBoard
import CVLab.RankDimension

namespace CVLab

def observationPivot {states : Nat} {Probe : Type} (sample : Probe → Fin states)
    (observe : Probe → Observation (Fin states)) (test : Probe) : PivotRow :=
  ⟨(sample test).val, tabulate (observe test), 0⟩

/-- Samples that make the chosen observations triangular certify independent generators. -/
theorem observationPivots_triangular {states : Nat} {Probe : Type} (sample : Probe → Fin states)
    (observe : Probe → Observation (Fin states)) (probes : List Probe)
    (diagonal : ∀ p ∈ probes, observe p (sample p) = true)
    (ordered : probes.Pairwise (fun earlier later => observe later (sample earlier) = false)) :
    triangular states (probes.map (observationPivot sample observe)) = true := by
  have read (a b : Probe) :
      (observationPivot sample observe b).row.testBit (observationPivot sample observe a).pivot =
        observe b (sample a) := congrFun (tabulate_observation (observe b)) (sample a)
  induction probes with
  | nil => rfl
  | cons head rest ih =>
    have direction := List.pairwise_cons.mp ordered
    have fits : (observationPivot sample observe head).pivot < states := (sample head).isLt
    have bitSet : (observationPivot sample observe head).row.testBit (observationPivot sample observe head).pivot = true := by
      rw [read, diagonal _ List.mem_cons_self]
    have later : (rest.map (observationPivot sample observe)).all
        (fun p => !p.row.testBit (observationPivot sample observe head).pivot) = true := by
      apply List.all_eq_true.mpr
      intro p present
      obtain ⟨source,within,rfl⟩ := List.mem_map.mp present
      rw [read, direction.1 source within]
      rfl
    simp only [List.map_cons, triangular, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨⟨⟨fits,bitSet⟩,later⟩,ih (fun p member => diagonal p (List.mem_cons_of_mem _ member)) direction.2⟩

/-- A linear sample can combine readings at several configurations by parity. -/
def observationParity {State : Type} (samples : List State) (f : Observation State) : Bool :=
  samples.foldr (fun state total => Bool.xor (f state) total) false

@[simp] theorem observationParity_zero {State : Type} (samples : List State) :
    observationParity samples zeroObservation = false := by
  induction samples with
  | nil => rfl
  | cons head tail ih => simpa [observationParity,zeroObservation] using ih

theorem observationParity_add {State : Type} (samples : List State) (f g : Observation State) :
    observationParity samples (addObservation f g) =
      Bool.xor (observationParity samples f) (observationParity samples g) := by
  induction samples with
  | nil => rfl
  | cons head tail ih =>
    simp only [observationParity,List.foldr_cons,addObservation] at *
    rw [ih, Bool.xor_assoc, ← Bool.xor_assoc (g head), Bool.xor_comm (g head),
      Bool.xor_assoc] <;> simp only [Bool.xor_assoc]

private theorem rowSpan_parity {n s : Nat} (samples : Fin s → List (Fin n)) {features : List Nat}
    {f : Observation (Fin n)} (member : rowSpan n features f) :
    rowSpan s (features.map fun row => tabulate (fun i => observationParity (samples i) (rowObservation n row)))
      (fun i => observationParity (samples i) f) := by
  induction member with
  | zero =>
    have gone : (fun i => observationParity (samples i) zeroObservation) = zeroObservation := by
      funext i
      exact observationParity_zero _
    rw [gone]
    exact .zero
  | generator seed =>
    obtain ⟨row,present,rfl⟩ := seed
    exact .generator ⟨_,List.mem_map.mpr ⟨row,present,rfl⟩,(tabulate_observation _).symm⟩
  | @add f g _ _ first second =>
    have sum : (fun i => observationParity (samples i) (addObservation f g)) =
        addObservation (fun i => observationParity (samples i) f)
          (fun i => observationParity (samples i) g) := by
      funext i
      exact observationParity_add _ _ _
    rw [sum]
    exact .add first second

/-- Triangular readings from linear samples give a feature lower bound even
    when a sample combines several configurations. -/
theorem rank_le_parity_sample_features {n : Nat} {Probe : Type}
    (probes : List Probe) (samples : Probe → List (Fin n)) (observe : Probe → Observation (Fin n))
    (diagonal : ∀ p ∈ probes, observationParity (samples p) (observe p) = true)
    (ordered : probes.Pairwise (fun earlier later => observationParity (samples earlier) (observe later) = false))
    (features : List Nat) (spans : ∀ p ∈ probes, rowSpan n features (observe p)) :
    probes.length ≤ features.length := by
  let states := probes.length
  let sample (i : Fin states) := samples (probes.get i)
  let lift (i : Fin states) : Observation (Fin states) :=
    fun j => observationParity (sample j) (observe (probes.get i))
  let basis := (List.finRange states).map (observationPivot id lift)
  have triangularProof : triangular states basis = true := by
    apply observationPivots_triangular
    · intro i _
      exact diagonal _ (List.getElem_mem i.isLt)
    · apply List.pairwise_iff_getElem.mpr
      intro i j hi hj before
      rw [List.getElem_finRange,List.getElem_finRange]
      exact List.pairwise_iff_getElem.mp ordered i j (by simpa [states] using hi) (by simpa [states] using hj) before
  have bound := rank_le_linear_features states basis
    (features.map fun row => tabulate (fun i => observationParity (sample i) (rowObservation n row)))
    triangularProof (by
      intro p present
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
      change rowSpan _ _ (rowObservation _ (tabulate (lift i)))
      rw [tabulate_observation]
      exact rowSpan_parity sample (spans _ (List.getElem_mem i.isLt)))
  simpa [basis,states] using bound

end CVLab

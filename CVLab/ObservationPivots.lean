import CVLab.FiniteBoard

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

end CVLab

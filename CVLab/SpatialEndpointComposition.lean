import CVLab.SpatialEndpoint

namespace CVLab

private theorem spatialFold_exact (rule : Rule) (seeds : List (Fin 512))
    (incoming : Nat) (word : List (Fin 128)) (out : Fin 6) :
    (word.foldr (spatialAdvanceMask rule seeds) incoming).testBit out.val = true ↔
      ∃ start : Fin 6, incoming.testBit start.val = true ∧
        (spatialEndMask rule seeds start word).testBit out.val = true := by
  induction word generalizing out with
  | nil =>
    simp only [List.foldr_nil, spatialEndMask, Nat.testBit_two_pow, decide_eq_true_eq]
    exact ⟨fun live => ⟨out, live, rfl⟩, fun ⟨state, inside, equal⟩ => Fin.ext equal ▸ inside⟩
  | cons label rest ih =>
    rw [List.foldr_cons, spatialAdvanceMask_member]
    constructor
    · rintro ⟨middle, arrives, localEdge⟩
      obtain ⟨start, supplied, possible⟩ := (ih middle).mp arrives
      exact ⟨start, supplied, (spatialAdvanceMask_member rule seeds label _ out).mpr ⟨middle, possible, localEdge⟩⟩
    · rintro ⟨start, supplied, possible⟩
      obtain ⟨middle, arrives, localEdge⟩ := (spatialAdvanceMask_member rule seeds label _ out).mp possible
      exact ⟨middle, (ih middle).mpr ⟨start, supplied, arrives⟩, localEdge⟩

/-- A spatial subword is a relation on its two ports. Concatenation is relational composition. -/
theorem spatialEndpoints_append (rule : Rule) (seeds : List (Fin 512))
    (left right : List (Fin 128)) (incoming outgoing : Fin 6) :
    SpatialEndpoints rule seeds incoming outgoing (left ++ right) ↔
      ∃ shared : Fin 6,
        SpatialEndpoints rule seeds incoming shared right ∧ SpatialEndpoints rule seeds shared outgoing left := by
  simp only [← spatialEndMask_exact]
  unfold spatialEndMask
  rw [List.foldr_append]
  exact spatialFold_exact rule seeds _ left outgoing

end CVLab

import CVLab.SpatialEndpoint

namespace CVLab

open BoundaryMachine

def spatialTableGet (table : Array (Array Nat)) (label : Fin 128) (incoming : Fin 6) : Nat :=
  table[incoming.val]![label.val]!

/-- Separation between physical sampling and extraction of all labelled transitions. -/
theorem spatialTable_matches (rule : Rule) (seeds : List (Fin 512)) (samples : Array (List SpatialSample))
    (table : Array (Array Nat))
    (simulated : ∀ i : Fin 6, spatialSamples rule seeds i = samples[i.val]!)
    (assembled : ∀ i : Fin 6, (List.finRange 128).map
      (fun label => packStateSet (selectSpatialSamples samples[i.val]! label)) =
      (List.finRange 128).map (fun label => spatialTableGet table label i)) :
    ∀ label incoming, spatialLocalRow rule seeds label incoming = spatialTableGet table label incoming := by
  intro label incoming
  have same := List.map_inj_left.mp (assembled incoming) label (mem_finRange label)
  simpa only [spatialLocalRow, spatialLocalOutputs, simulated incoming] using same

end CVLab

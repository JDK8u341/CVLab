import CVLab.PartialEndpointColors
import CVLab.EndpointUnionSpan

namespace CVLab

/-- When all ports of the compact exact table have a color, a proof for complete recoloring
also verifies every subset of seams with the two raw exterior checks still in force. -/
theorem partialColorPath_exact_of_cover {ports : Nat} (table : PortTable) (classes : Array Nat)
    (bounded : ∀ c : Fin classes.size, colorClass classes c < 2 ^ ports)
    (cover : ∀ p : Fin ports, ∃ c : Fin classes.size, (colorClass classes c).testBit p.val = true)
    (left right : Fin ports → Bool) (word : List (Fin 128)) (selected : Fin (word.reverse.length + 1) → Prop)
    (sound : let rawLeft := packedEndpointBoundary ports left
      let rawRight := packedEndpointBoundary ports right
      let coded := codedUnionObserver ports table classes rawLeft
      coded.emit (coded.run (colorImage classes rawRight) word) = true →
      let raw := packedEndpointMachine ports table rawLeft
      raw.emit (raw.run rawRight word) = true) :
    let raw := packedEndpointMachine ports table (packedEndpointBoundary ports left)
    raw.emit (raw.run (packedEndpointBoundary ports right) word) = true ↔
      PartialColorPath table classes left right word selected := by
  constructor
  · intro fits
    obtain ⟨path,west,east,edges⟩ := (packedEndpointMachine_exact table left right word).mp fits
    exact ⟨path,path,west,east,fun i => ⟨(cover (path i)).choose,(cover (path i)).choose_spec,
      (cover (path i)).choose_spec,Or.inl rfl⟩,edges⟩
  · intro valid
    exact sound ((colorPath_exact table classes bounded left right word).mpr (valid.toColorPath bounded))

end CVLab

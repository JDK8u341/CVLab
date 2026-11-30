import CVLab.EndpointColors

namespace CVLab

def coloredBoundary {ports : Nat} (classes : Array Nat) (boundary : Fin ports → Bool)
    (code : Fin classes.size) : Bool :=
  packedBoundaryAccepts (colorClass classes code) (packedEndpointBoundary ports boundary)

theorem coloredBoundary_exact {ports : Nat} (classes : Array Nat)
    (bounded : ∀ code : Fin classes.size, colorClass classes code < 2 ^ ports)
    (boundary : Fin ports → Bool) (code : Fin classes.size) :
    coloredBoundary classes boundary code = true ↔
      ∃ p : Fin ports, (colorClass classes code).testBit p.val = true ∧ boundary p = true := by
  have image := colorImage_member classes bounded (packedEndpointBoundary ports boundary) code
  change (packedEndpointBoundary classes.size (coloredBoundary classes boundary)).testBit code.val = true ↔ _ at image
  simp only [packedEndpointBoundary_member] at image
  constructor
  · intro enabled
    obtain ⟨p,member,read,eq,good⟩ := image.mp ⟨code,rfl,enabled⟩
    exact ⟨p,member,Fin.ext eq ▸ good⟩
  · rintro ⟨p,member,enabled⟩
    obtain ⟨other,eq,good⟩ := image.mpr ⟨p,member,p,rfl,enabled⟩
    exact Fin.ext eq ▸ good

def ColorPath {ports : Nat} (table : PortTable) (classes : Array Nat)
    (left right : Fin ports → Bool) (word : List (Fin 128)) : Prop :=
  ∃ path : Fin (word.reverse.length + 1) → Fin classes.size,
    coloredBoundary classes left (path 0) = true ∧
    coloredBoundary classes right (path (Fin.last word.reverse.length)) = true ∧
    ∀ i : Fin word.reverse.length, ∃ a b : Fin ports,
      (colorClass classes (path i.succ)).testBit a.val = true ∧
      (colorClass classes (path i.castSucc)).testBit b.val = true ∧
      (readLabelMask (labelMasks (portColumn table a)) word.reverse[i.val]).testBit b.val = true

/-- A certificate picks one color at each seam and independent physical witnesses in the adjoining tiles. -/
theorem colorPath_exact {ports : Nat} (table : PortTable) (classes : Array Nat)
    (bounded : ∀ code : Fin classes.size, colorClass classes code < 2 ^ ports)
    (left right : Fin ports → Bool) (word : List (Fin 128)) :
    let machine := packedEndpointMachine classes.size (coloredPortTable ports table classes)
      (colorImage classes (packedEndpointBoundary ports left))
    machine.emit (machine.run (colorImage classes (packedEndpointBoundary ports right)) word) = true ↔
      ColorPath table classes left right word := by
  dsimp only
  change (packedEndpointMachine classes.size (coloredPortTable ports table classes)
      (packedEndpointBoundary classes.size (coloredBoundary classes left))).emit
    ((packedEndpointMachine classes.size (coloredPortTable ports table classes)
      (packedEndpointBoundary classes.size (coloredBoundary classes left))).run
      (packedEndpointBoundary classes.size (coloredBoundary classes right)) word) = true ↔ _
  have exact := packedEndpointMachine_exact (coloredPortTable ports table classes)
    (coloredBoundary classes left) (coloredBoundary classes right) word
  dsimp only at exact
  rw [exact]
  simp only [ColorPath, coloredPortTable_edge table classes bounded]

end CVLab

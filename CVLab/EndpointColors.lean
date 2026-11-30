import CVLab.PackedEndpointBits

namespace CVLab

/-- Each color records which physical port histories can use it. Uncolored histories are dropped. -/
def colorClass (classes : Array Nat) (code : Fin classes.size) : Nat := classes[code.val]

@[nospecialize] def colorImage (classes : Array Nat) (mask : Nat) : Nat :=
  packedEndpointBoundary classes.size fun code => packedBoundaryAccepts (colorClass classes code) mask

private theorem mask_intersects {width a b : Nat} (bounded : a < 2 ^ width) :
    packedBoundaryAccepts a b = true ↔ ∃ p : Fin width, a.testBit p.val = true ∧ b.testBit p.val = true := by
  simp only [packedBoundaryAccepts, bne_iff_ne]
  constructor
  · intro nonzero
    apply Classical.byContradiction
    intro absent
    apply nonzero
    apply Nat.eq_of_testBit_eq
    intro bit
    simp only [Nat.zero_testBit, Nat.testBit_and]
    by_cases inside : bit < width
    · cases ha : a.testBit bit <;> cases hb : b.testBit bit <;> try rfl
      exact (absent ⟨⟨bit,inside⟩,ha,hb⟩).elim
    · have bound : a < 2 ^ bit := Nat.lt_of_lt_of_le bounded (Nat.pow_le_pow_right (by decide) (by omega))
      simp only [Nat.testBit_lt_two_pow bound, Bool.false_and]
  · rintro ⟨p,first,second⟩ zero
    have failed := congrArg (fun n : Nat => n.testBit p.val) zero
    simp only [Nat.testBit_and, first, second, Nat.zero_testBit, Bool.true_and] at failed
    contradiction

theorem colorImage_bound (classes : Array Nat) (mask : Nat) : colorImage classes mask < 2 ^ classes.size := by
  apply Nat.lt_pow_two_of_testBit
  intro bit beyond
  cases found : (colorImage classes mask).testBit bit
  · rfl
  · unfold colorImage at found
    obtain ⟨code,eq,_⟩ := (packedEndpointBoundary_member _ _ _).mp found
    exact (Nat.not_le_of_gt (eq ▸ code.isLt) beyond).elim

theorem colorImage_member {ports : Nat} (classes : Array Nat)
    (bounded : ∀ c : Fin classes.size, colorClass classes c < 2 ^ ports)
    (mask : Nat) (code : Fin classes.size) :
    (colorImage classes mask).testBit code.val = true ↔
      ∃ p : Fin ports, (colorClass classes code).testBit p.val = true ∧ mask.testBit p.val = true := by
  unfold colorImage
  rw [packedEndpointBoundary_member]
  constructor
  · rintro ⟨other,eq,found⟩
    have eqCode : other = code := Fin.ext eq
    exact (mask_intersects (bounded code)).mp (eqCode ▸ found)
  · intro found
    exact ⟨code,rfl,(mask_intersects (bounded code)).mpr found⟩

/-- A colored edge is induced by a raw edge with independently colored input and output histories. -/
@[nospecialize] def coloredColumn (ports : Nat) (table : PortTable) (classes : Array Nat)
    (incoming : Fin classes.size) : PortColumn :=
  (List.finRange ports).flatMap fun raw =>
    if (colorClass classes incoming).testBit raw.val then
      (portColumn table raw).map fun (label, mask) => (label, colorImage classes mask)
    else []

@[nospecialize] def coloredPortTable (ports : Nat) (table : PortTable) (classes : Array Nat) : PortTable :=
  Array.ofFn (coloredColumn ports table classes)

theorem coloredPortTable_column (ports : Nat) (table : PortTable) (classes : Array Nat)
    (incoming : Fin classes.size) :
    portColumn (coloredPortTable ports table classes) incoming = coloredColumn ports table classes incoming := by
  simp [portColumn, coloredPortTable, Array.getElem?_eq_getElem, incoming.isLt]

theorem coloredPortTable_bounded (ports : Nat) (table : PortTable) (classes : Array Nat)
    (incoming : Fin classes.size) (label : Fin 128) (out : Nat)
    (present : (label,out) ∈ portColumn (coloredPortTable ports table classes) incoming) :
    out < 2 ^ classes.size := by
  rw [coloredPortTable_column] at present
  obtain ⟨raw,_,hit⟩ := List.mem_flatMap.mp present
  by_cases enabled : (colorClass classes incoming).testBit raw.val = true
  · obtain ⟨⟨_,mask⟩,_,equal⟩ := List.mem_map.mp (by simpa only [if_pos enabled] using hit)
    cases equal
    exact colorImage_bound classes mask
  · simp [enabled] at hit

theorem coloredPortTable_edge {ports : Nat} (table : PortTable) (classes : Array Nat)
    (bounded : ∀ c : Fin classes.size, colorClass classes c < 2 ^ ports)
    (label : Fin 128) (incoming outgoing : Fin classes.size) :
    (readLabelMask (labelMasks (portColumn (coloredPortTable ports table classes) incoming))
      label).testBit outgoing.val = true ↔
    ∃ a b : Fin ports, (colorClass classes incoming).testBit a.val = true ∧
      (colorClass classes outgoing).testBit b.val = true ∧
      (readLabelMask (labelMasks (portColumn table a)) label).testBit b.val = true := by
  simp only [coloredPortTable_column, coloredColumn, labelMasks_member, List.mem_flatMap, mem_finRange, true_and]
  constructor
  · rintro ⟨_,⟨a,hit⟩,bit⟩
    by_cases enabled : (colorClass classes incoming).testBit a.val = true
    · obtain ⟨⟨_,mask⟩,present,equal⟩ := List.mem_map.mp (by simpa only [if_pos enabled] using hit)
      cases equal
      obtain ⟨b,colored,found⟩ := (colorImage_member classes bounded mask outgoing).mp bit
      exact ⟨a,b,enabled,colored,mask,present,found⟩
    · simp [enabled] at hit
  · rintro ⟨a,b,enabled,colored,mask,present,found⟩
    refine ⟨colorImage classes mask,⟨a,?_⟩,(colorImage_member classes bounded mask outgoing).mpr ⟨b,colored,found⟩⟩
    rw [if_pos enabled]
    exact List.mem_map.mpr ⟨(label,mask),present,rfl⟩

end CVLab

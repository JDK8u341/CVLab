import CVLab.EndpointCutContext
import CVLab.ColoredEndpointPaths

namespace CVLab

open BoundaryMachine

section

variable {ports : Nat} (table : PortTable) (classes : Array Nat)
variable (encode : Fin ports → Fin classes.size)
variable (covered : ∀ p, (colorClass classes (encode p)).testBit p.val = true)
variable (bounded : ∀ code : Fin classes.size, colorClass classes code < 2 ^ ports)

include covered bounded

private theorem colorRun_contains (pool colored : Nat)
    (inclusion : ∀ p : Fin ports, pool.testBit p.val = true → colored.testBit (encode p).val = true)
    (word : List (Fin 128)) (p : Fin ports) :
    ((packedEndpointMachine ports table 0).run pool word).testBit p.val = true →
      ((packedEndpointMachine classes.size (coloredPortTable ports table classes) 0).run colored word).testBit
        (encode p).val = true := by
  induction word generalizing pool colored with
  | nil => exact inclusion p
  | cons label rest ih =>
    apply ih
    intro q found
    obtain ⟨r,seen,edge⟩ := (packedEndpointTransfers_member ports table pool label q.val).mp found
    apply (packedEndpointTransfers_member classes.size (coloredPortTable ports table classes) colored label (encode q).val).mpr
    exact ⟨encode r,inclusion r seen,(coloredPortTable_edge table classes bounded label (encode r) (encode q)).mpr
      ⟨r,q,covered r,covered q,edge⟩⟩

theorem endpointRightContext_color {east : Fin ports → Bool} {word : List (Fin 128)} {p : Fin ports}
    (fits : EndpointRightContext table east word p) :
    EndpointRightContext (coloredPortTable ports table classes) (coloredBoundary classes east) word (encode p) := by
  apply colorRun_contains table classes encode covered bounded _ _ _ word p fits
  intro raw seen
  obtain ⟨q,eq,hit⟩ := (packedEndpointBoundary_member ports east raw.val).mp seen
  have enabled : east raw = true := Fin.ext eq ▸ hit
  apply (packedEndpointBoundary_member classes.size (coloredBoundary classes east) (encode raw).val).mpr
  refine ⟨encode raw,rfl,(coloredBoundary_exact classes bounded east _).mpr ⟨raw,covered raw,enabled⟩⟩

theorem endpointLeftContext_color {west : Fin ports → Bool} {word : List (Fin 128)} {p : Fin ports}
    (fits : EndpointLeftContext table west word p) :
    EndpointLeftContext (coloredPortTable ports table classes) (coloredBoundary classes west) word (encode p) := by
  obtain ⟨q,atWest,reached⟩ := fits
  refine ⟨encode q,(coloredBoundary_exact classes bounded west _).mpr ⟨q,covered q,atWest⟩,?_⟩
  apply colorRun_contains table classes encode covered bounded (2 ^ p.val) (2 ^ (encode p).val) _ word q reached
  intro raw present
  have same : p = raw := Fin.ext (by simpa only [Nat.testBit_two_pow, decide_eq_true_eq] using present)
  subst raw
  simp [Nat.testBit_two_pow]

/-- If allowing the palette at every seam is exact, using its code at just one seam is exact. -/
theorem exactCutCode_of_colorLanguage (west east : Fin ports → Bool)
    (sound : ∀ word,
      let coded := packedEndpointMachine classes.size (coloredPortTable ports table classes)
        (packedEndpointBoundary classes.size (coloredBoundary classes west))
      let raw := packedEndpointMachine ports table (packedEndpointBoundary ports west)
      coded.emit (coded.run (packedEndpointBoundary classes.size (coloredBoundary classes east)) word) = true →
        raw.emit (raw.run (packedEndpointBoundary ports east) word) = true) :
    ExactCutCode (EndpointLeftContext table west) (EndpointRightContext table east) encode := by
  intro left right
  constructor
  · rintro ⟨a,b,fitsLeft,fitsRight,same⟩
    have leftColored := endpointLeftContext_color table classes encode covered bounded fitsLeft
    have rightColored := endpointRightContext_color table classes encode covered bounded fitsRight
    have allowed := (endpointContexts_exact (coloredPortTable ports table classes)
      (coloredBoundary classes west) (coloredBoundary classes east) right left).mpr
        ⟨encode a,leftColored,same.symm ▸ rightColored⟩
    exact (endpointContexts_exact table west east right left).mp (sound _ allowed)
  · rintro ⟨p,fitsLeft,fitsRight⟩
    exact ⟨p,p,fitsLeft,fitsRight,rfl⟩

end

end CVLab

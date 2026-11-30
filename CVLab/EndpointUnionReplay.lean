import CVLab.EndpointUnionSpan
import CVLab.EndpointColorReplay

namespace CVLab

open BoundaryMachine

/-- For each union generator, store the target at every symbol as a packed index row. -/
structure EndpointUnionReplay (generators targets : Nat) where
  pools : Array Nat
  targetPools : Array Nat
  targetColors : Array Nat
  indexWidth : Nat
  transitions : Array Nat
  rawColumns : Array Nat
  codedColumns : Array Nat

namespace EndpointUnionReplay

variable {generators targets : Nat} [NeZero targets]
variable (cert : EndpointUnionReplay generators targets)

def pool (cert : EndpointUnionReplay generators targets) (i : Fin generators) : Nat := cert.pools[i.val]!
def targetPool (cert : EndpointUnionReplay generators targets) (i : Fin targets) : Nat := cert.targetPools[i.val]!
def targetColor (cert : EndpointUnionReplay generators targets) (i : Fin targets) : Nat := cert.targetColors[i.val]!
def basis (cert : EndpointUnionReplay generators targets) : List Nat := List.ofFn cert.pool

def successor (label : Fin 128) (state : Fin generators) : Fin targets :=
  ⟨((cert.transitions[state.val]! >>> (cert.indexWidth * label.val)) % 2 ^ cert.indexWidth) % targets,
    Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne _))⟩

@[nospecialize] def checkTarget (ports : Nat) (classes : Array Nat) (i : Fin targets) : Bool :=
  decide (cert.targetPool i < 2 ^ ports) &&
  decide (cert.targetColor i = colorImage classes (cert.targetPool i)) &&
  decide (unionHull cert.basis (cert.targetPool i) = cert.targetPool i)

@[nospecialize] def checkGenerator (ports : Nat) (classes : Array Nat) (left codedLeft : Nat) (i : Fin generators) : Bool :=
  let coded := colorImage classes (cert.pool i)
  decide (cachedPortStep ports cert.rawColumns (cert.pool i) =
    packPortColumn ports ((List.finRange 128).map fun l => (l,cert.targetPool (cert.successor l i)))) &&
  decide (cachedPortStep classes.size cert.codedColumns coded =
    packPortColumn classes.size ((List.finRange 128).map fun l => (l,cert.targetColor (cert.successor l i)))) &&
  (packedBoundaryAccepts codedLeft coded == packedBoundaryAccepts left (cert.pool i))

theorem language (ports : Nat) (table : PortTable) (classes : Array Nat) (left right codedLeft : Nat)
    (bounded : ∀ p : Fin ports, ∀ l m, (l,m) ∈ portColumn table p → m < 2 ^ ports)
    (cacheRaw : ∀ p : Fin ports, cert.rawColumns[p.val]! = packPortColumn ports (portColumn table p))
    (cacheCoded : ∀ p : Fin classes.size, cert.codedColumns[p.val]! =
      packPortColumn classes.size (portColumn (coloredPortTable ports table classes) p))
    (codedBoundary : codedLeft = colorImage classes left)
    (targetsOk : ∀ i, cert.checkTarget ports classes i = true)
    (generatorsOk : ∀ i, cert.checkGenerator ports classes left codedLeft i = true)
    (initial : unionHull cert.basis right = right) (word : List (Fin 128)) :
    (codedUnionObserver ports table classes left).emit
      ((codedUnionObserver ports table classes left).run (colorImage classes right) word) =
    (rawUnionObserver ports table left).emit ((rawUnionObserver ports table left).run right word) := by
  have allTargets (i : Fin targets) := targetsOk i
  simp only [checkTarget, Bool.and_eq_true, decide_eq_true_eq] at allTargets
  have allGenerators (i : Fin generators) := generatorsOk i
  simp only [checkGenerator, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at allGenerators
  have rawMove (i : Fin generators) (label : Fin 128) :
      (rawUnionObserver ports table left).advance label (cert.pool i) = cert.targetPool (cert.successor label i) := by
    apply packedPortStep_matches ports table _ _ bounded (fun l => (allTargets (cert.successor l i)).1.1) _ label
    rw [← cachedPortStep_exact ports cert.rawColumns table _ cacheRaw]
    exact (allGenerators i).1.1
  have codeMove (i : Fin generators) (label : Fin 128) :
      (codedUnionObserver ports table classes left).advance label (colorImage classes (cert.pool i)) =
        cert.targetColor (cert.successor label i) := by
    have inside (l : Fin 128) : cert.targetColor (cert.successor l i) < 2 ^ classes.size := by
      rw [(allTargets (cert.successor l i)).1.2]
      exact colorImage_bound classes _
    apply packedPortStep_matches classes.size (coloredPortTable ports table classes) _ _
      (coloredPortTable_bounded ports table classes) inside _ label
    rw [← cachedPortStep_exact _ cert.codedColumns _ _ cacheCoded]
    exact (allGenerators i).1.2
  apply colorImage_language_of_union ports table classes left cert.basis _ _ _ right (unionHull_checked initial) word
  · intro mask member label
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    rw [rawMove, codeMove]
    exact (allTargets (cert.successor label i)).1.2
  · intro mask member
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    simpa only [rawUnionObserver, codedUnionObserver, packedEndpointMachine, ← codedBoundary] using (allGenerators i).2
  · intro mask member label
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp member
    rw [rawMove]
    exact unionHull_checked (allTargets (cert.successor label i)).2

end EndpointUnionReplay

end CVLab

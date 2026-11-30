import CVLab.TwoStepSpatialTable

namespace CVLab

open BoundaryMachine

def twoStepPortCoordinate (port : TwoStepPort) (coordinate : Fin 3) : Nat :=
  Fin.cases (firstWest port).val (Fin.cases (secondEast port).val (fun _ => (secondWest port).val)) coordinate

def AgreeExcept (erased : Fin 3) (left right : TwoStepPort) : Prop :=
  ∀ i : Fin 3, i ≠ erased → twoStepPortCoordinate left i = twoStepPortCoordinate right i

private instance (erased : Fin 3) (left right : TwoStepPort) : Decidable (AgreeExcept erased left right) :=
  inferInstanceAs (Decidable (∀ i : Fin 3, i ≠ erased → twoStepPortCoordinate left i = twoStepPortCoordinate right i))

/-- The two one-tile certificates share the remaining internal messages. Both outside boundaries remain fixed. -/
def RelaxedTwoTileEndpoint (rule : Rule) (erased : Fin 3) (leftLabel rightLabel : Fin 128) : Prop :=
  ∃ farWest leftCut rightCut farEast : TwoStepPort,
    twoStepLeftBoundary farWest = true ∧ twoStepRightBoundary farEast = true ∧ AgreeExcept erased leftCut rightCut ∧
    SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
      (twoStepHistory farWest) (twoStepHistory leftCut) leftLabel ∧
    SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True)
      (twoStepHistory rightCut) (twoStepHistory farEast) rightLabel

def twoStepErasureLabel (erased : Fin 3) : Fin 128 :=
  Fin.cases 32 (Fin.cases 17 (fun _ => 1)) erased

private def erasureWitness (erased : Fin 3) : TwoStepPort × TwoStepPort × TwoStepPort :=
  Fin.cases (48,132,12) (Fin.cases (100,134,122) (fun _ => (52,88,84))) erased

private def localPortEdge (table : PortTable) (left right : TwoStepPort) (label : Fin 128) : Bool :=
  (readLabelMask (labelMasks (portColumn table right)) label).testBit left.val

def checkErasureWitness (table : PortTable) (erased : Fin 3) : Bool :=
  let (farWest, leftCut, rightCut) := erasureWitness erased
  decide (AgreeExcept erased leftCut rightCut) && twoStepLeftBoundary farWest && twoStepRightBoundary 0 &&
    localPortEdge table farWest leftCut (twoStepErasureLabel erased) && localPortEdge table rightCut 0 0

/-- Local positive witnesses match every retained internal coordinate while the exact language rejects the word. -/
theorem twoStepErasure_counterexample (rule : Rule) (table : PortTable)
    (physical : ∀ left right : TwoStepPort, ∀ label : Fin 128,
      (readLabelMask (labelMasks (portColumn table right)) label).testBit left.val = true ↔
      SpatialTileEndpoint rule (· ∈ fourSlotSeeds) (fun _ _ => True) (twoStepHistory left) (twoStepHistory right) label)
    (impossible : ∀ erased : Fin 3, ¬ TwoStepPlanarRight rule [0, twoStepErasureLabel erased])
    (relaxed : ∀ erased, checkErasureWitness table erased = true)
    (erased : Fin 3) :
    ¬ TwoStepPlanarRight rule [0,twoStepErasureLabel erased] ∧
      RelaxedTwoTileEndpoint rule erased (twoStepErasureLabel erased) 0 := by
  let cut := erasureWitness erased
  have checks := relaxed erased
  simp only [checkErasureWitness, Bool.and_eq_true, decide_eq_true_eq] at checks
  exact ⟨impossible erased, cut.1, cut.2.1, cut.2.2, 0, checks.1.1.1.2, checks.1.1.2, checks.1.1.1.1,
    (physical _ _ _).mp checks.1.2, (physical _ _ _).mp checks.2⟩

end CVLab

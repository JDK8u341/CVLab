import CVLab.HighLifeBoundaryBridgeCost
import CVLab.HighLifeBoundaryIntervalForest

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

variable {k n a b offset : Nat} {base : ClosedView k} {classify : Fin k → Nat}
variable {forest : OccurrenceForest base n}

/-- Two adjacent windows prepared only as directories. -/
structure OccurrenceForest.WindowSplit (forest : OccurrenceForest base n) (offset a b : Nat) where
  left : forest.PortWindow offset a
  right : forest.PortWindow (offset+a) b

def OccurrenceForest.windowSplit (forest : OccurrenceForest base n) (offset a b : Nat)
    (within : offset+a+b ≤ n) : forest.WindowSplit offset a b :=
  ⟨forest.windowPorts offset a (by omega),forest.windowPorts (offset+a) b within⟩

/-- Forecast the bridge at this cut for the memo to be used by that bridge. -/
def OccurrenceForest.WindowSplit.forecast (cut : forest.WindowSplit offset a b)
    (classify : Fin k → Nat) (memo : BridgeMemo base) : BridgeForecast :=
  cut.left.aligned.ports.forecastBridge cut.right.aligned.ports classify memo

/-- Either compiled representation of the slices produces the same forecast. -/
theorem OccurrenceForest.WindowSplit.forecast_eq (cut : forest.WindowSplit offset a b)
    (left : AlignedBlock base forest.edges offset a) (right : AlignedBlock base forest.edges (offset+a) b)
    (classify : Fin k → Nat) (memo : BridgeMemo base) :
    cut.forecast classify memo = left.block.ports.forecastBridge right.block.ports classify memo :=
  OccurrencePorts.forecastBridge_congr classify memo (cut.left.sameEdges left) (cut.right.sameEdges right)

/-- The count of fresh physical reads is exact and the auxiliary matrix lies within the forecast. -/
theorem OccurrenceForest.WindowSplit.forecast_join (cut : forest.WindowSplit offset a b)
    (left : AlignedBlock base forest.edges offset a) (right : AlignedBlock base forest.edges (offset+a) b)
    (stays : base.PreservesClasses classify) (memo : BridgeMemo base) :
    let forecast := cut.forecast classify memo
    let joined := left.block.join right.block stays memo
    joined.scan.reads = forecast.baseReads ∧ forecast.minBits ≤ joined.linkBits ∧ joined.linkBits ≤ forecast.maxBits := by
  rw [cut.forecast_eq left right classify memo]
  obtain ⟨reads,_,_,lower,upper⟩ := left.block.join_forecast right.block stays memo
  exact ⟨reads,lower,upper⟩

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

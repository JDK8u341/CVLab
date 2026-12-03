import CVLab.HighLifeChainQueries
import CVLab.DelayedBlockRectangleGlider

namespace CVLab.ThresholdGliderQueries

open HighLifeRowBlocks.Clause
open DelayedBlocks.Dense.Named.LifeHistory.RectangleCover

variable {n : Nat}

/-- One diagonal lane carries the same finite threshold word under either rule. -/
def grid (threshold : Fin (n+1)) : DiagonalGliderGrid :=
  ⟨fun _ => 0,fun lane row => (lane == 0) && Chain.word threshold row⟩

def read (threshold : Fin (n+1)) (time : Nat) : Config :=
  let drift : Int := ↑(time/4)
  let phase : Fin 4 := ⟨time%4,Nat.mod_lt _ (by decide)⟩
  let source := grid threshold
  fun p => (DiagonalGliderGrid.phaseKey source.alignment phase (sub p (drift,drift))).elim false
    (fun name => source.data name.1 name.2)

theorem read_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (threshold : Fin (n+1)) (time : Nat) :
    read threshold time = evolve rule time ((grid threshold).decode 0) :=
  funext fun p => DiagonalGliderGrid.observationKey_exact rule supported (grid threshold) (time,p)

theorem advance (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (threshold : Fin (n+1)) (time steps : Nat) :
    read threshold (time+steps) = evolve rule steps (read threshold time) := by
  rw [read_exact rule supported,read_exact rule supported,evolve_add]

theorem marker_read (threshold : Fin (n+1)) (time : Nat) (i : Fin n) :
    read threshold time (Glider.marker time 0 (i.val : Int)) = Chain.bits threshold i := by
  change (DiagonalGliderGrid.observationKey (fun _ => 0) (time,Glider.marker time 0 (i.val : Int))).elim
    false (fun name => (grid threshold).data name.1 name.2) = _
  simp [Glider.marker_key,grid,Chain.word,Chain.bits,i.isLt]

def locate (n : Nat) (time : Nat) (config : Config) : MonotoneSearch.Result :=
  Chain.locateBy n (fun i => config (Glider.marker time 0 (i : Int)))

theorem locate_exact (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (threshold : Fin (n+1)) (time : Nat) :
    (locate n time (evolve rule time ((grid threshold).decode 0))).index = threshold.val := by
  rw [← read_exact rule supported threshold time]
  exact Chain.locateBy_exact threshold _ (marker_read threshold time)

theorem locate_budget (time : Nat) (config : Config) : (locate n time config).comparisons ≤ Chain.budget n :=
  Chain.locateBy_budget _ _ ((Chain.budget_exact _ _).mp (Nat.le_refl _))

theorem optimal_depth (rule : Rule) (time : Nat) (plan : CellQueryPlan.Plan Nat Point)
    (decodes : ∀ t : Fin (n+1), CellQueryPlan.run (evolve rule time ((grid t).decode 0)) plan = t.val) :
    Chain.budget n ≤ plan.depth := Chain.optimal_depth plan _ decodes

theorem fixed_markers (time : Nat) (observed : List (Fin n)) :
    (∀ a b : Fin (n+1), (∀ i ∈ observed,
      read a time (Glider.marker time 0 (i.val : Int)) = read b time (Glider.marker time 0 (i.val : Int))) → a = b) ↔
      ∀ i, i ∈ observed := by
  simp only [marker_read,Chain.fixed_markers]

end CVLab.ThresholdGliderQueries

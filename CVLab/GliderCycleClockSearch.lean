import CVLab.GliderCycleClockProbes
import CVLab.CellQueryPlan

namespace CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

open CellQueryPlan

/-- One positive singleton query distinguishes the two remaining adjacent clocks. -/
private def distinguish (start : Nat) : Plan Nat :=
  .ask (singlePoint start) fun present => .done (if present then start else start+1)

/-- Search for an unknown cycle number in [start,start+size). An empty or
    singleton interval needs no query. For longer intervals one test covers
    two adjacent candidates at a time. -/
def search (start size : Nat) : Plan Nat :=
  match size with
  | 0 | 1 => .done start
  | 2 => distinguish start
  | k+3 => .ask (pairPoint start) fun present =>
    if present then distinguish start else search (start+2) (k+1)
termination_by size

/-- Worst-case number of point queries for this search. -/
def searchBudget : Nat → Nat
  | 0 | 1 => 0
  | k+2 => (k+3)/2

private theorem run_distinguish (start k : Nat) (member : k = start ∨ k = start+1) :
    run (frame k) (distinguish start) = k := by
  simp only [distinguish,run]
  by_cases first : k = start
  · rw [(single_iff k start).mpr first]
    exact first.symm
  · have off := Bool.eq_false_iff.mpr fun on => first ((single_iff k start).mp on)
    rw [off]
    exact (member.resolve_left first).symm

theorem search_exact (start size k : Nat) (lo : start ≤ k) (hi : k < start+size) :
    run (frame k) (search start size) = k := by
  match size with
  | 0 => omega
  | 1 => simpa [search,run] using (show start = k by omega)
  | 2 => rw [search]; exact run_distinguish start k (by omega)
  | n+3 =>
    rw [search]
    simp only [run]
    by_cases first : k = start ∨ k = start+1
    · simpa [(pair_iff k start).mpr first] using run_distinguish _ _ first
    · have off := Bool.eq_false_iff.mpr fun on => first ((pair_iff k start).mp on)
      simpa [off] using search_exact (start+2) (n+1) k (by omega) (by omega)
termination_by size

private theorem distinguish_depth (start : Nat) : depth (distinguish start) = 1 := rfl

theorem search_depth (start size : Nat) : depth (search start size) = searchBudget size := by
  match size with
  | 0 => simp [search,depth,searchBudget]
  | 1 => simp [search,depth,searchBudget]
  | 2 => simp [search,distinguish_depth,searchBudget]
  | n+3 =>
    rw [search]
    simp only [depth,Bool.false_eq_true,if_false,if_true,distinguish_depth,search_depth (start+2) (n+1)]
    cases n <;> simp [searchBudget] <;> omega
termination_by size

/-- Return the recovered cycle number. -/
def cyclePolicy (start size : Nat) := policy (search start size)

theorem cyclePolicy_exact (start size k budget : Nat) (lo : start ≤ k) (hi : k < start+size)
    (enough : searchBudget size ≤ budget) :
    (AdaptiveCellQueries.trace (cyclePolicy start size) (frame k) (cyclePolicy start size).start budget).2 =
      some k := by
  rw [cyclePolicy,policy_trace _ _ _ ((search_depth _ _).symm ▸ enough),search_exact _ _ _ lo hi]

/-- Map a recovered cycle number to its physical generation. -/
def clockPolicy (start size : Nat) := (cyclePolicy start size).mapAnswer (fun k => 4*k)

/-- Return a reusable decoder of the whole physical plane. -/
def planePolicy (start size : Nat) := (cyclePolicy start size).mapAnswer frame

theorem clockPolicy_exact (start size k budget : Nat) (lo : start ≤ k) (hi : k < start+size)
    (enough : searchBudget size ≤ budget) :
    (AdaptiveCellQueries.trace (clockPolicy start size) (frame k) (clockPolicy start size).start budget).2 =
      some (4*k) := by
  change (AdaptiveCellQueries.trace ((cyclePolicy start size).mapAnswer (fun j => 4*j)) (frame k)
    (cyclePolicy start size).start budget).2 = _
  rw [AdaptiveCellQueries.trace_mapAnswer]
  rw [cyclePolicy_exact _ _ _ _ lo hi enough]
  rfl

theorem planePolicy_exact (start size k budget : Nat) (lo : start ≤ k) (hi : k < start+size)
    (enough : searchBudget size ≤ budget) :
    (AdaptiveCellQueries.trace (planePolicy start size) (frame k) (planePolicy start size).start budget).2 =
      some (frame k) := by
  change (AdaptiveCellQueries.trace ((cyclePolicy start size).mapAnswer frame) (frame k)
    (cyclePolicy start size).start budget).2 = _
  rw [AdaptiveCellQueries.trace_mapAnswer]
  rw [cyclePolicy_exact _ _ _ _ lo hi enough]
  rfl

end CVLab.DelayedBlocks.Dense.Named.LifeHistory.RectangleCover.Glider.SingleClock

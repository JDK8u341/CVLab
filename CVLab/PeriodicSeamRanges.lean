import CVLab.PeriodicThreeLines

namespace CVLab.PeriodicColumns.SeamRanges

open TrailColumns (Gap)
open OrderedRangeFold (Interval taggedAt restrictTagged)
open OrderedCycles.WithState (labelledStep)

/-- The labels of increasing arcs are constant on these ordered successor intervals. -/
structure Layout (p n : Nat) where
  label : Nat → Fin n
  bands : Fin (p+1) → List (Interval × Fin n)
  ordered : ∀ start, (bands start).Pairwise (fun a b => a.1.hi ≤ b.1.lo)
  exactForward : ∀ start stop, start.val < stop.val →
    taggedAt (bands start) stop.val = some (label (Gap.mk start stop).width)

private structure Row (layout : Layout p n) (start : Fin (p+1)) (readings : List ThreeLines.Reading) where
  gap : ThreeLines.GapIndex start readings
  permission : Vector (Vector Bool n) n
  bands : Vector (List (Interval × Fin n)) n
  exactBands : ∀ s : Fin n, bands[s.val] =
    restrictTagged gap.forward (fun t => permission[s.val][t.val]) (layout.bands start)

private def prepare (layout : Layout p n) (start : Fin (p+1)) (readings : List ThreeLines.Reading)
    (allow : Fin n → Fin n → Bool) : Row layout start readings :=
  let gap := ThreeLines.GapIndex.prepare start readings
  let table := Vector.ofFn fun incoming => Vector.ofFn (allow incoming)
  let bands (incoming : Fin n) :=
    restrictTagged gap.forward (fun outgoing => table[incoming.val][outgoing.val]) (layout.bands start)
  ⟨gap,table,Vector.ofFn bands,fun _ => Vector.getElem_ofFn ..⟩

private def Row.step {layout : Layout p n} {start : Fin (p+1)} (row : Row layout start readings)
    (stop : Fin (p+1)) (incoming : Fin n) : Option (Fin n) :=
  let outgoing := layout.label (Gap.mk start stop).width
  if row.gap.allows stop && row.permission[incoming.val][outgoing.val] then some outgoing else none

private theorem Row.ordered {layout : Layout p n} {start : Fin (p+1)} (row : Row layout start readings)
    (incoming : Fin n) : (row.bands[incoming.val]).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  rw [row.exactBands]
  exact OrderedRangeFold.restrictTagged_ordered _ _ _ row.gap.forward_ordered (layout.ordered start)

private theorem Row.bandCount {layout : Layout p n} {start : Fin (p+1)} (row : Row layout start readings)
    (incoming : Fin n) : row.bands[incoming.val].length ≤ (layout.bands start).length*(row.gap.widths.size+1) := by
  rw [row.exactBands]
  exact Nat.le_trans (OrderedRangeFold.restrictTagged_length _ _ _)
    (Nat.mul_le_mul_left _ row.gap.forward_length)

private theorem Row.forward {layout : Layout p n} {start : Fin (p+1)} (row : Row layout start readings)
    (stop : Fin (p+1)) (incoming : Fin n) (forward : start.val < stop.val) :
    taggedAt row.bands[incoming.val] stop.val = row.step stop incoming := by
  rw [row.exactBands,OrderedRangeFold.restrictTagged_exact _ _ _ _ row.gap.forward_ordered (layout.ordered start),
    layout.exactForward _ _ forward,row.gap.forward_exact stop forward]
  rfl

/-- Both closure checks and forward successor queries use the same prepared permissions. -/
def solve (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (allow : Fin (p+1) → Fin n → Fin n → Bool) : Option (List (Fin (p+1))) :=
  let prepared := pool.map fun start =>
    (⟨start,prepare layout start readings (allow start)⟩ : Σ a : Fin (p+1), Row layout a readings)
  (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a s => a.2.bands[s.val]) prepared).map (List.map Sigma.fst)

theorem solve_exact (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (allow : Fin (p+1) → Fin n → Fin n → Bool) (ordered : pool.Pairwise (fun a b => a.val < b.val)) :
    solve layout pool readings allow =
      OrderedCycles.WithState.solve (labelledStep (fun a b => layout.label (Gap.mk a b).width)
        (fun a b i o => ThreeLines.allows readings a b && allow a i o)) pool := by
  let prep (start : Fin (p+1)) : Σ a : Fin (p+1), Row layout a readings :=
    ⟨start,prepare layout start readings (allow start)⟩
  change (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a s => a.2.bands[s.val]) (pool.map prep)).map (List.map Sigma.fst) = _
  have sorted : (pool.map prep).Pairwise (fun a b => a.1.val < b.1.val) := List.pairwise_map.mpr ordered
  rw [OrderedCycles.WithState.solveByRanges_exact _ _ _ _ sorted (fun a s => a.2.ordered s)
    (fun a b s forward => a.2.forward b.1 s forward)]
  let edge := fun (a b : Σ a : Fin (p+1), Row layout a readings) => a.2.step b.1
  rw [OrderedCycles.WithState.solve_map prep edge pool,Option.map_map]
  have restore (holes : List (Fin (p+1))) : (holes.map prep).map Sigma.fst = holes := by
    simp [List.map_map,Function.comp_def,prep]
  have project : List.map Sigma.fst ∘ List.map prep = id := funext restore
  rw [project,Option.map_id_fun]
  apply OrderedCycles.WithState.solve_congr
  intro a b state
  simp only [edge,prep,prepare,Row.step,labelledStep,Vector.getElem_ofFn,ThreeLines.GapIndex.allows_exact]

end CVLab.PeriodicColumns.SeamRanges

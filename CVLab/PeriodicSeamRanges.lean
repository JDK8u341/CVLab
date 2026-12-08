import CVLab.PeriodicThreeLines
import CVLab.WidthPartitions

namespace CVLab.PeriodicColumns.SeamRanges

open TrailColumns (Gap)
open OrderedRangeFold (Interval taggedAt restrictTransitions)
open OrderedCycles.WithState (labelledStep)

/-- The labels of increasing arcs are constant on these ordered successor intervals. -/
structure Layout (p n : Nat) where
  label : Nat → Fin n
  bands : Fin (p+1) → List (Interval × Fin n)
  ordered : ∀ start, (bands start).Pairwise (fun a b => a.1.hi ≤ b.1.lo)
  exactForward : ∀ start stop, start.val < stop.val →
    taggedAt (bands start) stop.val = some (label (Gap.mk start stop).width)

private def widthSpan (d : WidthPartitions.Directory) (start : Fin (p+1)) (i : Fin d.size) : Interval :=
  ⟨start.val+d.lower i,(d.upper i).elim (p+1) (start.val+·)⟩

private def widthBands (d : WidthPartitions.Directory) (code : Fin d.size → Fin n) (start : Fin (p+1)) :
    List (Interval × Fin n) :=
  (List.finRange d.size).map fun i => (widthSpan d start i,code i)

private theorem widthBands_ordered (d : WidthPartitions.Directory) (code : Fin d.size → Fin n) (start : Fin (p+1)) :
    (widthBands d code start).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj order
  simp only [List.getElem_finRange]
  change (widthSpan d start ⟨i,by simpa using hi⟩).hi ≤ (widthSpan d start ⟨j,by simpa using hj⟩).lo
  obtain ⟨limit,atI,bound⟩ := d.upper_before ⟨i,by simpa using hi⟩ ⟨j,by simpa using hj⟩ order
  simp only [widthSpan,atI,Option.elim]
  omega

private theorem widthBands_exact (d : WidthPartitions.Directory) (code : Fin d.size → Fin n)
    (start stop : Fin (p+1)) (forward : start.val < stop.val) :
    taggedAt (widthBands d code start) stop.val = some (code (d.label (Gap.mk start stop).width)) := by
  have distinct : start ≠ stop := fun h => Nat.ne_of_lt forward (congrArg Fin.val h)
  have width : (Gap.mk start stop).width = stop.val-start.val := by
    simp [Gap.width,distinct,TrailColumns.clockwise,Nat.le_of_lt forward]
  let label := d.label (stop.val-start.val)
  have inside := d.label_contains (stop.val-start.val) (by omega)
  have member : label ∈ List.finRange d.size := List.mem_iff_getElem.mpr ⟨label.val,by simp,by simp⟩
  rw [width,OrderedRangeFold.taggedAt_eq_some (widthBands_ordered d code start)]
  refine ⟨widthSpan d start label,List.mem_map.mpr ⟨label,member,rfl⟩,?_⟩
  simp only [widthSpan,Interval.contains,decide_eq_true_eq]
  have left := inside.1
  change d.lower label ≤ stop.val-start.val at left
  refine ⟨by omega,?_⟩
  have past := stop.isLt
  cases upper : d.upper label with
  | none => exact past
  | some cap =>
    have less := inside.2 cap upper
    simp only [Option.elim]
    omega

/-- Derive an ordered successor layout from the generated width partition.
The numbering map permits existing transition tables to retain their labels. -/
def fromWidths (d : WidthPartitions.Directory) (code : Fin d.size → Fin n) (p : Nat) : Layout p n :=
  ⟨fun width => code (d.label width),widthBands d code,widthBands_ordered d code,widthBands_exact d code⟩

private structure Row (layout : Layout p n) (states : Nat) (start : Fin (p+1)) (readings : List ThreeLines.Reading) where
  gap : ThreeLines.GapIndex start readings
  transitions : Vector (Vector (Option (Fin states)) n) states
  bands : Vector (List (Interval × Fin states)) states
  exactBands : ∀ s : Fin states, bands[s.val] =
    restrictTransitions gap.forward (fun t : Fin n => transitions[s.val][t.val]) (layout.bands start)

private def prepare (layout : Layout p n) (start : Fin (p+1)) (readings : List ThreeLines.Reading)
    (next : Fin states → Fin n → Option (Fin states)) : Row layout states start readings :=
  let gap := ThreeLines.GapIndex.prepare start readings
  let table := Vector.ofFn fun incoming => Vector.ofFn (next incoming)
  let geometry := layout.bands start
  let bands (incoming : Fin states) :=
    restrictTransitions gap.forward (fun outgoing : Fin n => table[incoming.val][outgoing.val]) geometry
  ⟨gap,table,Vector.ofFn bands,fun _ => Vector.getElem_ofFn ..⟩

private def Row.step {layout : Layout p n} {start : Fin (p+1)} (row : Row layout states start readings)
    (stop : Fin (p+1)) (incoming : Fin states) : Option (Fin states) :=
  let outgoing := layout.label (Gap.mk start stop).width
  if row.gap.allows stop then row.transitions[incoming.val][outgoing.val] else none

private theorem Row.ordered {layout : Layout p n} {start : Fin (p+1)} (row : Row layout states start readings)
    (incoming : Fin states) : (row.bands[incoming.val]).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  rw [row.exactBands]
  exact OrderedRangeFold.restrictTransitions_ordered _ _ _ row.gap.forward_ordered (layout.ordered start)

private theorem Row.bandCount {layout : Layout p n} {start : Fin (p+1)} (row : Row layout states start readings)
    (incoming : Fin states) : row.bands[incoming.val].length ≤ (layout.bands start).length*(row.gap.widths.size+1) := by
  rw [row.exactBands]
  exact Nat.le_trans (OrderedRangeFold.restrictTransitions_length _ _ _)
    (Nat.mul_le_mul_left _ row.gap.forward_length)

private theorem Row.forward {layout : Layout p n} {start : Fin (p+1)} (row : Row layout states start readings)
    (stop : Fin (p+1)) (incoming : Fin states) (forward : start.val < stop.val) :
    taggedAt row.bands[incoming.val] stop.val = row.step stop incoming := by
  rw [row.exactBands,OrderedRangeFold.restrictTransitions_exact _ _ _ _ row.gap.forward_ordered (layout.ordered start),
    layout.exactForward _ _ forward,row.gap.forward_exact stop forward]
  rfl

/-- Both closure and forward queries use a table of destinations for each input state and arc label. -/
def solveTransitions (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (next : Fin (p+1) → Fin states → Fin n → Option (Fin states)) : Option (List (Fin (p+1))) :=
  let prepared := pool.map fun start =>
    (⟨start,prepare layout start readings (next start)⟩ : Σ a : Fin (p+1), Row layout states a readings)
  (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a s => a.2.bands[s.val]) prepared).map (List.map Sigma.fst)

theorem solveTransitions_exact (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (next : Fin (p+1) → Fin states → Fin n → Option (Fin states)) (ordered : pool.Pairwise (fun a b => a.val < b.val)) :
    solveTransitions layout pool readings next =
      OrderedCycles.WithState.solve
        (fun a b s => if ThreeLines.allows readings a b then next a s (layout.label (Gap.mk a b).width) else none) pool := by
  let prep (start : Fin (p+1)) : Σ a : Fin (p+1), Row layout states a readings :=
    ⟨start,prepare layout start readings (next start)⟩
  change (OrderedCycles.WithState.solveByRanges (fun a => a.1.val) (fun a b => a.2.step b.1)
    (fun a s => a.2.bands[s.val]) (pool.map prep)).map (List.map Sigma.fst) = _
  have sorted : (pool.map prep).Pairwise (fun a b => a.1.val < b.1.val) := List.pairwise_map.mpr ordered
  rw [OrderedCycles.WithState.solveByRanges_exact _ _ _ _ sorted (fun a s => a.2.ordered s)
    (fun a b s forward => a.2.forward b.1 s forward)]
  let edge := fun (a b : Σ a : Fin (p+1), Row layout states a readings) => a.2.step b.1
  rw [OrderedCycles.WithState.solve_map prep edge pool,Option.map_map]
  have restore (holes : List (Fin (p+1))) : (holes.map prep).map Sigma.fst = holes := by
    simp [List.map_map,Function.comp_def,prep]
  have project : List.map Sigma.fst ∘ List.map prep = id := funext restore
  rw [project,Option.map_id_fun]
  apply OrderedCycles.WithState.solve_congr
  intro a b state
  simp only [edge,prep,prepare,Row.step,Vector.getElem_ofFn,ThreeLines.GapIndex.allows_exact]

private def indexedRows (layout : Layout p n) (readings : List ThreeLines.Reading)
    (next : Fin (p+1) → Fin states → Fin n → Option (Fin states)) :=
  Σ a : Fin (p+1), {r : Row layout states a readings // r = prepare layout a readings (next a)}

private def indexRow (layout : Layout p n) (readings : List ThreeLines.Reading)
    (next : Fin (p+1) → Fin states → Fin n → Option (Fin states)) (a : Fin (p+1)) :
    indexedRows layout readings next :=
  ⟨a,⟨prepare layout a readings (next a),rfl⟩⟩

/-- Cache projected transitions in the same interval index. At closure, use the actual gap to
check the original target against the cached projected destination. -/
def solveProjected (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (next : Fin (p+1) → Fin states → Fin n → Option (Fin states))
    (state : Fin m → Fin states) (reaches : Fin (p+1) → Fin (p+1) → Fin m → Fin states → Bool) :
    Option (List (Fin (p+1))) :=
  let prepared := pool.map (indexRow layout readings next)
  (OrderedCycles.WithState.solveByRangesProjected (fun a => a.1.val)
    (fun a s => a.2.val.bands[s.val]) state
    (fun a b i s => ((a.2.val.step b.1 s).map (reaches a.1 b.1 i)).getD false) prepared).map (List.map Sigma.fst)

theorem solveProjected_exact (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (next : Fin (p+1) → Fin states → Fin n → Option (Fin states))
    (state : Fin m → Fin states) (reaches : Fin (p+1) → Fin (p+1) → Fin m → Fin states → Bool)
    (full : Fin (p+1) → Fin (p+1) → Fin m → Option (Fin m)) (ordered : pool.Pairwise (fun a b => a.val < b.val))
    (agree : ∀ a b s, (if ThreeLines.allows readings a b then next a (state s) (layout.label (Gap.mk a b).width)
      else none) = (full a b s).map state)
    (check : ∀ a b s i, (((full a b s).map state).map (reaches a b i)).getD false =
      decide (full a b s = some i)) :
    solveProjected layout pool readings next state reaches = OrderedCycles.WithState.solve full pool := by
  let prep := indexRow layout readings next
  let edge (a b : indexedRows layout readings next) := a.2.val.step b.1
  have projects (a b : indexedRows layout readings next) (s : Fin m) :
      edge a b (state s) = (full a.1 b.1 s).map state := by
    unfold edge
    rw [a.2.property]
    simpa only [prepare,Row.step,Vector.getElem_ofFn,ThreeLines.GapIndex.allows_exact] using agree a.1 b.1 s
  have sorted : (pool.map prep).Pairwise (fun a b => a.1.val < b.1.val) := List.pairwise_map.mpr ordered
  change (OrderedCycles.WithState.solveByRangesProjected (fun a => a.1.val)
    (fun a s => a.2.val.bands[s.val]) state
    (fun a b i s => ((edge a b s).map (reaches a.1 b.1 i)).getD false) (pool.map prep)).map (List.map Sigma.fst) = _
  rw [OrderedCycles.WithState.solveByRangesProjected_exact _ (fun a b => full a.1 b.1) edge _ _ _ _ sorted
    (fun a s => a.2.val.ordered s) (fun a b s forward => a.2.val.forward b.1 s forward)
    projects (fun a b i s => by rw [projects,check]),
    OrderedCycles.WithState.solve_map prep,Option.map_map]
  have project : List.map Sigma.fst ∘ List.map prep = id := by
    funext holes
    simp [List.map_map,Function.comp_def,prep,indexRow]
  rw [project,Option.map_id_fun]
  rfl

def solve (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (allow : Fin (p+1) → Fin n → Fin n → Bool) : Option (List (Fin (p+1))) :=
  solveTransitions layout pool readings (fun a state out => if allow a state out then some out else none)

theorem solve_exact (layout : Layout p n) (pool : List (Fin (p+1))) (readings : List ThreeLines.Reading)
    (allow : Fin (p+1) → Fin n → Fin n → Bool) (ordered : pool.Pairwise (fun a b => a.val < b.val)) :
    solve layout pool readings allow =
      OrderedCycles.WithState.solve (labelledStep (fun a b => layout.label (Gap.mk a b).width)
        (fun a b i o => ThreeLines.allows readings a b && allow a i o)) pool := by
  rw [solve,solveTransitions_exact _ _ _ _ ordered]
  apply OrderedCycles.WithState.solve_congr
  intro a b state
  cases h : ThreeLines.allows readings a b <;> simp [labelledStep,h]

end CVLab.PeriodicColumns.SeamRanges

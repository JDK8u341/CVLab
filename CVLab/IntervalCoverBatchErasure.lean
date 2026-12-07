import CVLab.IntervalCoverAvoidance
import CVLab.IntervalCacheLayout

namespace CVLab.IntervalCover

variable {keys : List (Nat × Nat)} {slots start length : Nat}
variable {allowed after : Nat → Nat → Prop} {price : Nat → Nat → Nat → Nat}

/-- A batch keeps exact offer identities and the first affected right end
for each starting slot. A sentinel beyond the input gives an empty row. -/
structure ErasureBatch (keys : List (Nat × Nat)) (slots : Nat) where
  private addresses : Std.TreeSet (Nat × Nat)
  private exactAddresses : ∀ s w, addresses.contains (s,w) = true ↔ (s,w) ∈ keys
  firstEnds : Vector Nat slots
  firstEnds_iff : ∀ (s : Fin slots) stop, stop ≤ slots →
    (firstEnds.get s ≤ stop ↔ ∃ x w, (x,w) ∈ keys ∧ 0 < w ∧ s.val ≤ x ∧ x+w ≤ stop)

def ErasureBatch.reject (batch : ErasureBatch keys slots) (s w : Nat) : Bool :=
  batch.addresses.contains (s,w)

theorem ErasureBatch.reject_iff (batch : ErasureBatch keys slots) (s w : Nat) :
    batch.reject s w = true ↔ (s,w) ∈ keys := batch.exactAddresses s w

theorem ErasureBatch.reject_false_iff (batch : ErasureBatch keys slots) (s w : Nat) :
    batch.reject s w = false ↔ (s,w) ∉ keys := by
  rw [Bool.eq_false_iff,ne_eq,batch.reject_iff]

private def reflect (slots : Nat) (key : Nat × Nat) : Nat × Nat :=
  (slots-1-key.1,slots+1-(key.1+key.2))

private def reflected (keys : List (Nat × Nat)) (slots : Nat) : List (Nat × Nat) :=
  (keys.filter fun (x,w) => 0 < w && x+w ≤ slots).map (reflect slots)

private theorem reflect_contains (keys : List (Nat × Nat)) (s : Fin slots)
    (stop : Nat) (fits : stop ≤ slots) :
    (∀ p ∈ reflected keys slots, p.1 ≤ s.rev.val → p.2 ≤ slots-stop) ↔
      ¬ ∃ x w, (x,w) ∈ keys ∧ 0 < w ∧ s.val ≤ x ∧ x+w ≤ stop := by
  simp only [reflected,List.mem_map,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,Fin.val_rev]
  have bounds := s.isLt
  constructor
  · rintro outside ⟨x,w,key,positive,lo,hi⟩
    have seen := outside (reflect slots (x,w)) ⟨(x,w),⟨key,positive,by omega⟩,rfl⟩
    simp only [reflect] at seen
    omega
  · rintro missing p ⟨⟨x,w⟩,⟨key,positive,within⟩,rfl⟩ earlier
    simp only [reflect] at earlier ⊢
    by_cases far : stop < x+w
    · omega
    · exact (missing ⟨x,w,key,positive,by omega,by omega⟩).elim

/-- Reflect both boundaries to reuse the certified prefix-maximum sweep
as a suffix-minimum sweep for the original intervals. -/
def ErasureBatch.build (keys : List (Nat × Nat)) (slots : Nat) : ErasureBatch keys slots :=
  let layout := IntervalCacheLayout.build (reflected keys slots) slots
  let ends := Vector.ofFn fun s => slots+1-layout.rightEnds.get s.rev
  ⟨Std.TreeSet.ofList keys,fun s w => by
      rw [← Std.TreeSet.mem_iff_contains,Std.TreeSet.mem_ofList,List.contains_iff_mem],
    ends,fun s stop fits => by
      let peak := layout.rightEnds.get s.rev
      have scan := (layout.endsExact s.rev (slots-stop)).trans (reflect_contains keys s stop fits)
      change ends[s.val] ≤ stop ↔ _
      dsimp only [ends]
      rw [Vector.getElem_ofFn]
      change slots+1-peak ≤ stop ↔ _
      constructor
      · intro visible
        by_cases witness : ∃ x w, (x,w) ∈ keys ∧ 0 < w ∧ s.val ≤ x ∧ x+w ≤ stop
        · exact witness
        · have small : peak ≤ slots-stop := scan.mpr witness
          omega
      · intro witness
        have large : ¬ peak ≤ slots-stop := fun small => (scan.mp small) witness
        omega⟩

/-- The first width at this start that needs a joint-erasure check. -/
def ErasureBatch.offset (batch : ErasureBatch keys slots) (s : Fin slots) : Nat :=
  max 1 (batch.firstEnds.get s - s.val)

theorem ErasureBatch.offset_le_iff (batch : ErasureBatch keys slots) (s : Fin slots) {w : Nat}
    (positive : 0 < w) (fits : s.val+w ≤ slots) :
    batch.offset s ≤ w ↔ ∃ x y, (x,y) ∈ keys ∧ 0 < y ∧ s.val ≤ x ∧ x+y ≤ s.val+w := by
  rw [← batch.firstEnds_iff s (s.val+w) fits]
  unfold offset
  omega

private theorem ErasureBatch.avoids_early (batch : ErasureBatch keys slots)
    (s : Fin slots) (w : Nat) (positive : 0 < w) (fits : s.val+w ≤ slots)
    (early : w < batch.offset s) (minimum : Minimum allowed price s.val w) :
    minimum.AvoidsWhere batch.reject := by
  refine ⟨minimum.tree,minimum.exactCost.symm,fun x y used => (batch.reject_false_iff x y).mpr ?_⟩
  intro blocked
  have ⟨begins,nonempty,ends⟩ := minimum.tree.cacheLeaves_within used
  exact (Nat.not_le_of_gt early) ((batch.offset_le_iff s positive fits).mpr ⟨x,y,blocked,nonempty,begins,ends⟩)

private structure Column (chart : Chart allowed price slots) (batch : ErasureBatch keys slots)
    (s : Fin slots) (filled : Nat) where
  answers : Vector Bool filled
  exact : ∀ (i : Fin filled) (fits : s.val+(batch.offset s+i.val) ≤ slots),
    answers.get i = true ↔ (chart.spanMinimum s.val (batch.offset s+i.val)
      (by unfold ErasureBatch.offset; omega) fits).AvoidsWhere batch.reject

private def Column.empty (chart : Chart allowed price slots) (batch : ErasureBatch keys slots)
    (s : Fin slots) : Column chart batch s 0 := ⟨#v[],fun i => i.elim0⟩

private def Column.read {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    {s : Fin slots} (column : Column chart batch s filled) (w : Nat) (ready : w < batch.offset s+filled) : Bool :=
  if early : w < batch.offset s then true else column.answers.get ⟨w-batch.offset s,by omega⟩

private theorem Column.read_iff {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    {s : Fin slots} (column : Column chart batch s filled) (w : Nat) (positive : 0 < w)
    (fits : s.val+w ≤ slots) (ready : w < batch.offset s+filled) :
    column.read w ready = true ↔ (chart.spanMinimum s.val w positive fits).AvoidsWhere batch.reject := by
  unfold read
  split
  · next early => simp [batch.avoids_early s w positive fits early]
  · next early =>
    let i : Fin filled := ⟨w-batch.offset s,by omega⟩
    have width : batch.offset s+i.val = w := by dsimp [i]; omega
    have same := chart.spanMinimum_congr (fun m => m.AvoidsWhere batch.reject)
      (by unfold ErasureBatch.offset; omega) (by omega) positive fits rfl width
    dsimp only at same
    rw [← same]
    exact column.exact i (by omega)

private def Column.push {chart : Chart allowed price slots} {batch : ErasureBatch keys slots} {s : Fin slots}
    (column : Column chart batch s filled) (answer : Bool) (fits : s.val+(batch.offset s+filled) ≤ slots)
    (exactAnswer : answer = true ↔ (chart.spanMinimum s.val (batch.offset s+filled)
      (by unfold ErasureBatch.offset; omega) fits).AvoidsWhere batch.reject) : Column chart batch s (filled+1) :=
  ⟨column.answers.push answer,fun i valid => by
    by_cases previous : i.val < filled
    · change (column.answers.push answer)[i.val] = true ↔ _
      rw [Vector.getElem_push_lt previous]
      exact column.exact ⟨i.val,previous⟩ valid
    · have same : i = ⟨filled,Nat.lt_succ_self filled⟩ := Fin.ext (by change i.val = filled; have := i.isLt; omega)
      subst i
      change (column.answers.push answer)[filled] = true ↔ _
      rw [Vector.getElem_push_eq]
      exact exactAnswer⟩

private def ErasureBatch.columnSize (batch : ErasureBatch keys slots) (s : Fin slots) : Nat :=
  slots+1-s.val-batch.offset s

private structure Columns (chart : Chart allowed price slots) (batch : ErasureBatch keys slots) (filled : Nat) where
  columns : Vector (Σ s : Fin slots, Column chart batch s (batch.columnSize s)) filled
  indexed : ∀ i : Fin filled, (columns.get i).1.val = slots-(i.val+1)
  cells : Nat

private def Columns.empty (chart : Chart allowed price slots) (batch : ErasureBatch keys slots) :
    Columns chart batch 0 := ⟨#v[],fun i => i.elim0,0⟩

private def Columns.column {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (columns : Columns chart batch filled) (s : Fin slots) (built : slots-(s.val+1) < filled) :
    Column chart batch s (batch.columnSize s) :=
  let i : Fin filled := ⟨slots-(s.val+1),built⟩
  have same : (columns.columns.get i).1 = s := Fin.ext ((columns.indexed i).trans (by
    have inside := s.isLt
    dsimp [i]
    omega))
  same ▸ (columns.columns.get i).2

private def Columns.push {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (columns : Columns chart batch filled) (s : Fin slots) (latest : s.val = slots-(filled+1))
    (column : Column chart batch s (batch.columnSize s)) : Columns chart batch (filled+1) :=
  ⟨columns.columns.push ⟨s,column⟩,fun i => by
    change (columns.columns.push ⟨s,column⟩)[i.val].1.val = _
    by_cases previous : i.val < filled
    · rw [Vector.getElem_push_lt previous]
      exact columns.indexed ⟨i.val,previous⟩
    · have same : i.val = filled := by have := i.isLt; omega
      simpa only [same,Vector.getElem_push_eq] using latest,
    columns.cells+batch.columnSize s⟩

private def Columns.read {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (columns : Columns chart batch filled) (s : Fin slots) (built : slots-(s.val+1) < filled)
    (w : Nat) (fits : s.val+w ≤ slots) : Bool :=
  (columns.column s built).read w (by unfold ErasureBatch.columnSize; omega)

private theorem Columns.read_iff {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (columns : Columns chart batch filled) (s : Fin slots) (built : slots-(s.val+1) < filled)
    (w : Nat) (positive : 0 < w) (fits : s.val+w ≤ slots) :
    columns.read s built w fits = true ↔ (chart.spanMinimum s.val w positive fits).AvoidsWhere batch.reject :=
  (columns.column s built).read_iff w positive fits _

private def Columns.next {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (columns : Columns chart batch filled) (available : (s w : Nat) → Decidable (allowed s w))
    (s : Fin slots) (latest : s.val = slots-(filled+1)) (more : filled < slots)
    (column : Column chart batch s computed) (fits : s.val+(batch.offset s+computed) ≤ slots) :
    Column chart batch s (computed+1) :=
  let width := batch.offset s+computed
  have positive : 0 < width := by unfold width ErasureBatch.offset; omega
  let fromEarlier (t w : Nat) (p : 0 < w) (smaller : w < width) (lo : s.val ≤ t) (inside : t+w ≤ slots) :=
    if atStart : t = s.val then column.read w (by omega)
    else columns.read ⟨t,by omega⟩ (by change slots-(t+1) < filled; omega) w inside
  have exactEarlier (t w : Nat) (p : 0 < w) (smaller : w < width) (lo : s.val ≤ t) (inside : t+w ≤ slots) :
      fromEarlier t w p smaller lo inside = true ↔ (chart.spanMinimum t w p inside).AvoidsWhere batch.reject := by
    unfold fromEarlier
    split
    · next equal => subst t; exact column.read_iff w p inside _
    · exact columns.read_iff _ _ w p inside
  let result := chart.tiedAlternatives available batch.reject s.val width positive fits fromEarlier
  column.push result fits (chart.tiedAlternatives_iff available batch.reject s.val width positive fits fromEarlier exactEarlier)

private def Columns.fillColumn {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (columns : Columns chart batch filled) (available : (s w : Nat) → Decidable (allowed s w))
    (s : Fin slots) (latest : s.val = slots-(filled+1)) (more : filled < slots)
    (column : Column chart batch s computed) :
    (remaining : Nat) → computed+remaining = batch.columnSize s → Column chart batch s (batch.columnSize s)
  | 0, done => (by omega : computed = batch.columnSize s) ▸ column
  | n+1, left =>
    have fits : s.val+(batch.offset s+computed) ≤ slots := by unfold ErasureBatch.columnSize at left; omega
    fillColumn columns available s latest more (columns.next available s latest more column fits) n (by omega)
termination_by remaining => remaining

private def Columns.finish {chart : Chart allowed price slots} {batch : ErasureBatch keys slots}
    (available : (s w : Nat) → Decidable (allowed s w)) (columns : Columns chart batch filled) :
    (remaining : Nat) → filled+remaining = slots → Columns chart batch slots
  | 0, done => (by omega : filled = slots) ▸ columns
  | n+1, left =>
    let s : Fin slots := ⟨slots-(filled+1),by omega⟩
    let column := columns.fillColumn available s rfl (by omega) (.empty chart batch s)
      (batch.columnSize s) (Nat.zero_add _)
    finish available (columns.push s rfl column) n (by omega)
termination_by remaining => remaining

private def chosenAvoids (keys : List (Nat × Nat)) (tree : IntervalCover allowed start length) : Bool :=
  keys.all (fun (s,w) => !tree.usesCache s w)

private theorem chosenAvoids_iff (tree : IntervalCover allowed start length) (batch : ErasureBatch keys slots) :
    chosenAvoids keys tree = true ↔ tree.Admits batch.reject := by
  rw [chosenAvoids,List.all_eq_true]
  constructor
  · intro scan s w used
    apply (batch.reject_false_iff s w).mpr
    intro erased
    have compatible := scan (s,w) erased
    have seen := (tree.usesCache_iff _ _).mpr used
    simp [seen] at compatible
  · rintro admits ⟨s,w⟩ erased
    simp only [Bool.not_eq_true']
    apply Bool.eq_false_iff.mpr
    intro seen
    have safe := admits s w ((tree.usesCache_iff _ _).mp seen)
    rw [batch.reject_false_iff] at safe
    exact safe erased

structure BatchErasureCheck (minimum : Minimum allowed price start length) (reject : Nat → Nat → Bool) where
  avoids : Bool
  chosenAvoids : Bool
  cells : Nat
  exact : avoids = true ↔ minimum.AvoidsWhere reject
  exactChosen : chosenAvoids = true ↔ minimum.tree.Admits reject

/-- Check the original chosen tree first, then share the exact Boolean
answers of affected subintervals across all tied splits and all erased keys. -/
def Chart.checkErasingBatch (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1)) :
    BatchErasureCheck chart.root batch.reject :=
  if chosen : chosenAvoids keys chart.root.tree = true then
    have safe := (chosenAvoids_iff chart.root.tree batch).mp chosen
    have avoids : chart.root.AvoidsWhere batch.reject := ⟨chart.root.tree,chart.root.exactCost.symm,safe⟩
    ⟨true,true,0,by simp [avoids],by simp [safe]⟩
  else
    let computed := (Columns.empty chart batch).finish available (slots+1) (Nat.zero_add _)
    let s : Fin (slots+1) := ⟨0,by omega⟩
    ⟨computed.read s (by dsimp [s]; omega) (slots+1) (by simp [s]),false,computed.cells,
      by
        have correct := computed.read_iff s (by dsimp [s]; omega) (slots+1) (by omega) (by simp [s])
        simpa only [s,Chart.spanMinimum_root] using correct,
      by rw [← chosenAvoids_iff chart.root.tree batch]; simp [chosen]⟩

theorem Chart.checkErasingBatch_equiv (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1))
    (other : ErasureBatch otherKeys (slots+1))
    (sameKeys : ∀ key, key ∈ keys ↔ key ∈ otherKeys) :
    (chart.checkErasingBatch available batch).avoids = (chart.checkErasingBatch available other).avoids := by
  have sameReject : batch.reject = other.reject := by
    funext s w
    exact Bool.eq_iff_iff.mpr ((batch.reject_iff s w).trans ((sameKeys (s,w)).trans (other.reject_iff s w).symm))
  apply Bool.eq_iff_iff.mpr
  rw [(chart.checkErasingBatch available batch).exact,(chart.checkErasingBatch available other).exact,sameReject]

def ErasesWhere (allowed after : Nat → Nat → Prop) (reject : Nat → Nat → Bool) : Prop :=
  ∀ s w, after s w ↔ allowed s w ∧ reject s w = false

theorem Minimum.lowerBound_afterErasingWhere (minimum : Minimum allowed price start length)
    (erases : ErasesWhere allowed after reject) (tree : IntervalCover after start length) :
    minimum.value ≤ tree.cost price := by
  let accepts s w used := ((erases s w).mp (tree.cacheLeaves_allowed used)).1
  simpa only [mapCaches_cost] using minimum.minimal (tree.mapCaches accepts)

private def Minimum.retainedAfterErasingWhere (minimum : Minimum allowed price start length)
    (hit : minimum.AvoidsWhere reject) (erases : ErasesWhere allowed after reject) :
    MinimumValue after price start length :=
  ⟨minimum.value,by
    obtain ⟨tree,tied,admits⟩ := hit
    let accepts s w used := (erases s w).mpr ⟨tree.cacheLeaves_allowed used,admits s w used⟩
    exact ⟨tree.mapCaches accepts,(mapCaches_cost tree accepts price).trans tied⟩,
    minimum.lowerBound_afterErasingWhere erases⟩

theorem Minimum.value_eq_afterErasingWhere_iff (minimum : Minimum allowed price start length)
    (computed : Minimum after price start length) (erases : ErasesWhere allowed after reject) :
    computed.value = minimum.value ↔ minimum.AvoidsWhere reject := by
  constructor
  · intro equal
    let tree := computed.tree
    let accepts s w used := ((erases s w).mp (tree.cacheLeaves_allowed used)).1
    refine ⟨tree.mapCaches accepts,(mapCaches_cost tree accepts price).trans (computed.exactCost.symm.trans equal),?_⟩
    intro s w used
    rw [mapCaches_cacheLeaves] at used
    exact ((erases s w).mp (tree.cacheLeaves_allowed used)).2
  · intro hit
    exact ((minimum.retainedAfterErasingWhere hit erases).eq_minimum computed).symm

/-- Read the optimum after the joint deletion, using the full fallback only
when the existing optimal value has no jointly admissible witness. -/
def Chart.valueAfterErasingBatch (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1))
    (erases : ErasesWhere allowed after batch.reject) (fallback : Unit → Minimum after price 0 (slots+1)) :
    MinimumValue after price 0 (slots+1) × ErasureWork :=
  let checked := chart.checkErasingBatch available batch
  if hit : checked.avoids = true then
    (chart.root.retainedAfterErasingWhere (checked.exact.mp hit) erases,⟨checked.chosenAvoids,checked.cells,false⟩)
  else ((fallback ()).valueCertificate,⟨checked.chosenAvoids,checked.cells,true⟩)

theorem Chart.valueAfterErasingBatch_rebuilt (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1))
    (erases : ErasesWhere allowed after batch.reject) (fallback : Unit → Minimum after price 0 (slots+1)) :
    (chart.valueAfterErasingBatch available batch erases fallback).2.rebuilt = true ↔
      chart.root.value < (fallback ()).value := by
  let checked := chart.checkErasingBatch available batch
  have exact := checked.exact.trans (chart.root.value_eq_afterErasingWhere_iff (fallback ()) erases).symm
  have monotone := chart.root.lowerBound_afterErasingWhere erases (fallback ()).tree
  rw [← (fallback ()).exactCost] at monotone
  unfold valueAfterErasingBatch
  dsimp only
  by_cases hit : (chart.checkErasingBatch available batch).avoids = true
  · simp [hit,exact.mp hit]
  · have different : (fallback ()).value ≠ chart.root.value := fun same => hit (exact.mpr same)
    simp [hit,show chart.root.value < (fallback ()).value by omega]

end CVLab.IntervalCover

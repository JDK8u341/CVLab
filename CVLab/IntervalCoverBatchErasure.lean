import CVLab.IntervalCoverValueSnapshot
import CVLab.IntervalCacheLayout

namespace CVLab.IntervalCover

variable {keys : List (Nat × Nat)} {slots start length : Nat}
variable {allowed after : Nat → Nat → Prop} {price : Nat → Nat → Nat → Nat}
variable {α : Type}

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
    (early : w < batch.offset s) (minimum : MinimumValue allowed price s.val w) :
    minimum.AvoidsWhere batch.reject := by
  obtain ⟨tree,exactCost⟩ := minimum.attained
  refine ⟨tree,exactCost,fun x y used => (batch.reject_false_iff x y).mpr ?_⟩
  intro blocked
  have ⟨begins,nonempty,ends⟩ := tree.cacheLeaves_within used
  exact (Nat.not_le_of_gt early) ((batch.offset_le_iff s positive fits).mpr ⟨x,y,blocked,nonempty,begins,ends⟩)

private structure CellRule (batch : ErasureBatch keys slots) (Valid : Nat → Nat → α → Prop) where
  early : ∀ (s : Fin slots) w, 0 < w → s.val+w ≤ slots → w < batch.offset s → {a // Valid s.val w a}
  next : ∀ (s : Fin slots) w, 0 < w → s.val+w ≤ slots →
    (∀ t v, 0 < v → v < w → s.val ≤ t → t+v ≤ slots → {a // Valid t v a}) →
    {a // Valid s.val w a} × PatchWork

private structure Column (batch : ErasureBatch keys slots) (Valid : Nat → Nat → α → Prop)
    (s : Fin slots) (filled : Nat) where
  answers : Vector α filled
  exact : ∀ (i : Fin filled), Valid s.val (batch.offset s+i.val) (answers.get i)

private def Column.empty (batch : ErasureBatch keys slots) (Valid : Nat → Nat → α → Prop)
    (s : Fin slots) : Column batch Valid s 0 := ⟨#v[],fun i => i.elim0⟩

private def Column.read {batch : ErasureBatch keys slots} {Valid : Nat → Nat → α → Prop}
    {s : Fin slots} (column : Column batch Valid s filled) (rule : CellRule batch Valid)
    (w : Nat) (positive : 0 < w) (fits : s.val+w ≤ slots) (ready : w < batch.offset s+filled) :
    {a // Valid s.val w a} :=
  if early : w < batch.offset s then rule.early s w positive fits early else
    let i : Fin filled := ⟨w-batch.offset s,by omega⟩
    have width : batch.offset s+i.val = w := by dsimp [i]; omega
    ⟨column.answers.get i,width ▸ column.exact i⟩

private def Column.push {batch : ErasureBatch keys slots} {Valid : Nat → Nat → α → Prop}
    {s : Fin slots} (column : Column batch Valid s filled) (answer : {a // Valid s.val (batch.offset s+filled) a}) :
    Column batch Valid s (filled+1) :=
  ⟨column.answers.push answer.val,fun i => by
    by_cases previous : i.val < filled
    · change Valid s.val (batch.offset s+i.val) (column.answers.push answer.val)[i.val]
      rw [Vector.getElem_push_lt previous]
      exact column.exact ⟨i.val,previous⟩
    · have same : i = ⟨filled,Nat.lt_succ_self filled⟩ := Fin.ext (by change i.val = filled; have := i.isLt; omega)
      subst i
      change Valid s.val (batch.offset s+filled) (column.answers.push answer.val)[filled]
      rw [Vector.getElem_push_eq]
      exact answer.property⟩

private def ErasureBatch.columnSize (batch : ErasureBatch keys slots) (s : Fin slots) : Nat :=
  slots+1-s.val-batch.offset s

private structure Columns (batch : ErasureBatch keys slots) (Valid : Nat → Nat → α → Prop) (filled : Nat) where
  columns : Vector (Σ s : Fin slots, Column batch Valid s (batch.columnSize s)) filled
  indexed : ∀ i : Fin filled, (columns.get i).1.val = slots-(i.val+1)
  work : PatchWork

private def Columns.empty (batch : ErasureBatch keys slots) (Valid : Nat → Nat → α → Prop) :
    Columns batch Valid 0 := ⟨#v[],fun i => i.elim0,{}⟩

private def Columns.read {batch : ErasureBatch keys slots} {Valid : Nat → Nat → α → Prop}
    (columns : Columns batch Valid filled) (rule : CellRule batch Valid) (s : Fin slots)
    (built : slots-(s.val+1) < filled) (w : Nat) (positive : 0 < w) (fits : s.val+w ≤ slots) :
    {a // Valid s.val w a} :=
  let i : Fin filled := ⟨slots-(s.val+1),built⟩
  have same : (columns.columns.get i).1 = s := Fin.ext ((columns.indexed i).trans (by
    have inside := s.isLt
    dsimp [i]
    omega))
  let column : Column batch Valid s (batch.columnSize s) := same ▸ (columns.columns.get i).2
  column.read rule w positive fits (by unfold ErasureBatch.columnSize; omega)

private def Columns.push {batch : ErasureBatch keys slots} {Valid : Nat → Nat → α → Prop}
    (columns : Columns batch Valid filled) (s : Fin slots) (latest : s.val = slots-(filled+1))
    (column : Column batch Valid s (batch.columnSize s)) (work : PatchWork) : Columns batch Valid (filled+1) :=
  ⟨columns.columns.push ⟨s,column⟩,fun i => by
    change (columns.columns.push ⟨s,column⟩)[i.val].1.val = _
    by_cases previous : i.val < filled
    · rw [Vector.getElem_push_lt previous]
      exact columns.indexed ⟨i.val,previous⟩
    · have same : i.val = filled := by have := i.isLt; omega
      simpa only [same,Vector.getElem_push_eq] using latest,
    columns.work.add work⟩

private def Columns.fillColumn {batch : ErasureBatch keys slots} {Valid : Nat → Nat → α → Prop}
    (columns : Columns batch Valid filled) (rule : CellRule batch Valid)
    (s : Fin slots) (latest : s.val = slots-(filled+1)) (more : filled < slots)
    (column : Column batch Valid s computed) (work : PatchWork) :
    (remaining : Nat) → computed+remaining = batch.columnSize s → Column batch Valid s (batch.columnSize s) × PatchWork
  | 0, done => ⟨(by omega : computed = batch.columnSize s) ▸ column,work⟩
  | n+1, left =>
    let width := batch.offset s+computed
    have positive : 0 < width := by unfold width ErasureBatch.offset; omega
    have fits : s.val+width ≤ slots := by unfold width; unfold ErasureBatch.columnSize at left; omega
    let fromEarlier (t w : Nat) (p : 0 < w) (smaller : w < width) (lo : s.val ≤ t) (inside : t+w ≤ slots) :=
      if atStart : t = s.val then atStart.symm ▸ column.read rule w p (atStart ▸ inside) (by omega)
      else columns.read rule ⟨t,by omega⟩ (by change slots-(t+1) < filled; omega) w p inside
    let (cell,spent) := rule.next s width positive fits fromEarlier
    fillColumn columns rule s latest more (column.push cell) (work.add { spent with visited := 1 }) n (by omega)
termination_by remaining => remaining

private def Columns.finish {batch : ErasureBatch keys slots} {Valid : Nat → Nat → α → Prop}
    (rule : CellRule batch Valid) (columns : Columns batch Valid filled) :
    (remaining : Nat) → filled+remaining = slots → Columns batch Valid slots
  | 0, done => (by omega : filled = slots) ▸ columns
  | n+1, left =>
    let s : Fin slots := ⟨slots-(filled+1),by omega⟩
    let (column,work) := columns.fillColumn rule s rfl (by omega) (.empty batch Valid s) {}
      (batch.columnSize s) (Nat.zero_add _)
    finish rule (columns.push s rfl column work) n (by omega)
termination_by remaining => remaining

private def avoidsSpec (reader : ValueReader allowed price slots) (batch : ErasureBatch keys slots)
    (s w : Nat) (answer : Bool) : Prop :=
  ∀ p f, answer = true ↔ (reader.get s w p f).AvoidsWhere batch.reject

private def avoidanceRule (reader : ValueReader allowed price slots) (batch : ErasureBatch keys slots)
    (available : (s w : Nat) → Decidable (allowed s w)) : CellRule batch (avoidsSpec reader batch) where
  early s w p f before := ⟨true,fun _ _ => by simp [batch.avoids_early s w p f before]⟩
  next s w p f read :=
    let earlier t v p h lo f := (read t v p h lo f).val
    let answer := reader.tiedAlternatives available batch.reject s.val w p f earlier
    ⟨⟨answer,fun _ _ => reader.tiedAlternatives_iff available batch.reject s.val w p f earlier
      (fun t v p h lo f => (read t v p h lo f).property p f)⟩,{}⟩

private def ValueReader.batchAvoidance (reader : ValueReader allowed price slots) (batch : ErasureBatch keys slots)
    (available : (s w : Nat) → Decidable (allowed s w)) : Columns batch (avoidsSpec reader batch) slots :=
  (Columns.empty batch (avoidsSpec reader batch)).finish (avoidanceRule reader batch available) slots (Nat.zero_add _)

private def ValueReader.batchAvoidanceAt (reader : ValueReader allowed price slots) (batch : ErasureBatch keys slots)
    (available : (s w : Nat) → Decidable (allowed s w)) (computed : Columns batch (avoidsSpec reader batch) slots)
    (s : Fin slots) (w : Nat) (p : 0 < w) (f : s.val+w ≤ slots) : {a // avoidsSpec reader batch s.val w a} :=
  computed.read (avoidanceRule reader batch available) s (by have := s.isLt; omega) w p f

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
    let reader := chart.valueReader
    let computed := reader.batchAvoidance batch available
    let answer := reader.batchAvoidanceAt batch available computed ⟨0,by omega⟩ (slots+1) (by omega) (by simp)
    ⟨answer.val,false,computed.work.visited,
      by simpa only [reader,Chart.valueReader,Chart.spanMinimum_root] using answer.property (by omega) (by simp),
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

theorem MinimumValue.lowerBound_afterErasingWhere (minimum : MinimumValue allowed price start length)
    (erases : ErasesWhere allowed after reject) (tree : IntervalCover after start length) :
    minimum.value ≤ tree.cost price := by
  let accepts s w used := ((erases s w).mp (tree.cacheLeaves_allowed used)).1
  simpa only [mapCaches_cost] using minimum.lowerBound (tree.mapCaches accepts)

theorem Minimum.lowerBound_afterErasingWhere (minimum : Minimum allowed price start length)
    (erases : ErasesWhere allowed after reject) (tree : IntervalCover after start length) :
    minimum.value ≤ tree.cost price :=
  minimum.valueCertificate.lowerBound_afterErasingWhere erases tree

private def MinimumValue.retainedAfterErasingWhere (minimum : MinimumValue allowed price start length)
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
    exact ((minimum.valueCertificate.retainedAfterErasingWhere hit erases).eq_minimum computed).symm

/-- Read the optimum after the joint deletion, using the full fallback only
when the existing optimal value has no jointly admissible witness. -/
def Chart.valueAfterErasingBatch (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1))
    (erases : ErasesWhere allowed after batch.reject) (fallback : Unit → Minimum after price 0 (slots+1)) :
    MinimumValue after price 0 (slots+1) × ErasureWork :=
  let checked := chart.checkErasingBatch available batch
  if hit : checked.avoids = true then
    (chart.root.valueCertificate.retainedAfterErasingWhere (checked.exact.mp hit) erases,
      {chosenReused := checked.chosenAvoids,checkedCells := checked.cells,rebuilt := false})
  else ((fallback ()).valueCertificate,{chosenReused := checked.chosenAvoids,checkedCells := checked.cells,rebuilt := true})

theorem Chart.valueAfterErasingBatch_rebuilt (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1))
    (erases : ErasesWhere allowed after batch.reject) (fallback : Unit → Minimum after price 0 (slots+1)) :
    (chart.valueAfterErasingBatch available batch erases fallback).2.rebuilt = true ↔
      chart.root.value < (fallback ()).value := by
  let checked := chart.checkErasingBatch available batch
  have exact := checked.exact.trans (chart.root.value_eq_afterErasingWhere_iff (fallback ()) erases).symm
  have monotone := chart.root.valueCertificate.lowerBound_afterErasingWhere erases (fallback ()).tree
  rw [← (fallback ()).exactCost] at monotone
  change chart.root.value ≤ (fallback ()).value at monotone
  unfold valueAfterErasingBatch
  dsimp only
  by_cases hit : (chart.checkErasingBatch available batch).avoids = true
  · simp [hit,exact.mp hit]
  · have different : (fallback ()).value ≠ chart.root.value := fun same => hit (exact.mpr same)
    simp [hit,show chart.root.value < (fallback ()).value by omega]

private theorem MinimumValue.requiresSplit (minimum : MinimumValue allowed price start length)
    (erases : ErasesWhere allowed after reject) (blocked : ¬minimum.AvoidsWhere reject) :
    1 < length ∧ ¬after start length := by
  obtain ⟨plan,_⟩ := minimum.attained
  have positive := plan.positive
  have tiedIfZero (tree : IntervalCover allowed start length) (zero : tree.cost price = 0) :
      tree.cost price = minimum.value := by
    have bound := minimum.lowerBound tree
    omega
  constructor
  · by_cases single : length = 1
    · subst length
      exact (blocked ⟨.leaf start,tiedIfZero (.leaf start) rfl,by simp [Admits,cacheLeaves]⟩).elim
    · omega
  · intro permitted
    have ⟨original,safe⟩ := (erases start length).mp permitted
    let tree : IntervalCover allowed start length := .cached positive original
    apply blocked
    refine ⟨tree,tiedIfZero tree rfl,fun s w listed => ?_⟩
    simp only [tree,cacheLeaves,List.mem_singleton,Prod.mk.injEq] at listed
    obtain ⟨rfl,rfl⟩ := listed
    exact safe

private def repairRule (reader : ValueReader allowed price slots) (batch : ErasureBatch keys slots)
    (available : (s w : Nat) → Decidable (allowed s w)) (erases : ErasesWhere allowed after batch.reject)
    (checked : Columns batch (avoidsSpec reader batch) slots) : CellRule batch (IsMinimumValue after price) where
  early s w p f before :=
    let old := reader.get s.val w p f
    let saved := old.retainedAfterErasingWhere (batch.avoids_early s w p f before old) erases
    ⟨saved.value,saved.isMinimum⟩
  next s w p f read :=
    let permits := reader.batchAvoidanceAt batch available checked s w p f
    let old := reader.get s.val w p f
    if yes : permits.val = true then
      let saved := old.retainedAfterErasingWhere ((permits.property p f).mp yes) erases
      (⟨saved.value,saved.isMinimum⟩,{reused := 1})
    else
      have mustSplit := old.requiresSplit erases (fun hit => yes ((permits.property p f).mpr hit))
      let d := w-2
      have size : d+2 = w := by dsimp [d]; have := mustSplit.1; omega
      let children (i : Fin (d+1)) :=
        have bound := i.isLt
        (read s.val (i.val+1) (by omega) (by omega) (by omega) (by omega),
         read (s.val+(i.val+1)) (d-i.val+1) (by omega) (by omega) (by omega) (by omega))
      let best := minimumFromSplits price s.val d children (size.symm ▸ mustSplit.2)
      (⟨best.val,size ▸ best.property⟩,{refreshed := 1,splitPrices := d+1})

/-- Repair the exact root value using the original chart and the same sparse
schedule as the joint avoidance check. Only cells with no surviving optimum
are repriced. -/
def Chart.valueAfterUpdatingBatch (chart : Chart allowed price (slots+1))
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys (slots+1))
    (erases : ErasesWhere allowed after batch.reject) : MinimumValue after price 0 (slots+1) × ErasureWork :=
  if chosen : chosenAvoids keys chart.root.tree = true then
    have safe := (chosenAvoids_iff chart.root.tree batch).mp chosen
    have hit : chart.root.AvoidsWhere batch.reject := ⟨chart.root.tree,chart.root.exactCost.symm,safe⟩
    (chart.root.valueCertificate.retainedAfterErasingWhere hit erases,{chosenReused := true,checkedCells := 0,rebuilt := false})
  else
    let reader := chart.valueReader
    let checked := reader.batchAvoidance batch available
    let s : Fin (slots+1) := ⟨0,by omega⟩
    let root := reader.batchAvoidanceAt batch available checked s (slots+1) (by omega) (by simp [s])
    let work : ErasureWork := {chosenReused := false,checkedCells := checked.work.visited,rebuilt := false}
    if yes : root.val = true then
      have hit : chart.root.AvoidsWhere batch.reject := by
        simpa only [s,reader,Chart.valueReader,Chart.spanMinimum_root] using (root.property (by omega) (by simp [s])).mp yes
      (chart.root.valueCertificate.retainedAfterErasingWhere hit erases,work)
    else
      let rule := repairRule reader batch available erases checked
      let repaired := (Columns.empty batch (IsMinimumValue after price)).finish rule (slots+1) (Nat.zero_add _)
      let answer := repaired.read rule s (by dsimp [s]; omega) (slots+1) (by omega) (by simp [s])
      (MinimumValue.ofIsMinimum answer.val answer.property,
        {work with repairedCells := repaired.work.refreshed,splitPrices := repaired.work.splitPrices})

private structure AffectedSpan (batch : ErasureBatch keys slots) where
  start : Fin slots
  width : Nat
  positive : 0 < width
  fits : start.val+width ≤ slots
  affected : batch.offset start ≤ width

private def AffectedSpan.atIndex (batch : ErasureBatch keys slots) (s : Fin slots)
    (i : Fin (batch.columnSize s)) : AffectedSpan batch :=
  ⟨s,batch.offset s+i.val,by unfold ErasureBatch.offset; omega,
    by have bound := i.isLt; unfold ErasureBatch.columnSize at bound; omega,by omega⟩

private def ErasureBatch.affectedSpans (batch : ErasureBatch keys slots) : List (AffectedSpan batch) :=
  (List.finRange slots).flatMap fun s => (List.finRange (batch.columnSize s)).map (AffectedSpan.atIndex batch s)

private theorem AffectedSpan.listed {batch : ErasureBatch keys slots} (span : AffectedSpan batch) :
    span ∈ batch.affectedSpans := by
  apply List.mem_flatMap.mpr
  refine ⟨span.start,by simp [List.finRange],List.mem_map.mpr ?_⟩
  let i : Fin (batch.columnSize span.start) := ⟨span.width-batch.offset span.start,by
    have lo := span.affected
    have hi := span.fits
    unfold ErasureBatch.columnSize
    omega⟩
  have width : batch.offset span.start+i.val = span.width := by dsimp [i]; have := span.affected; omega
  refine ⟨i,by simp [List.finRange],?_⟩
  cases span
  simp [AffectedSpan.atIndex,width]

private def valueWrite {batch : ErasureBatch keys slots}
    (checked : AffectedSpan batch → Bool)
    (repaired : (span : AffectedSpan batch) → {v // IsMinimumValue after price span.start.val span.width v})
    (span : AffectedSpan batch) : Option ((Nat × Nat) × Nat) :=
  if checked span then none else some ((span.start.val,span.width),(repaired span).val)

/-- Keep a complete repaired snapshot. A second edit uses the first snapshot's
numeric values and the same certified sparse schedule. -/
def ValueSnapshot.eraseBatch (source : ValueSnapshot allowed price slots)
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys slots)
    (erases : ErasesWhere allowed after batch.reject) : ValueSnapshot after price slots × ErasureWork :=
  let reader := source.reader
  let checked := reader.batchAvoidance batch available
  let rule := repairRule reader batch available erases checked
  let repaired := (Columns.empty batch (IsMinimumValue after price)).finish rule slots (Nat.zero_add _)
  let allows (span : AffectedSpan batch) :=
    reader.batchAvoidanceAt batch available checked span.start span.width span.positive span.fits
  let fresh (span : AffectedSpan batch) :=
    repaired.read rule span.start (by have := span.start.isLt; omega) span.width span.positive span.fits
  let write := valueWrite (fun span => (allows span).val) fresh
  let updates := batch.affectedSpans.filterMap write
  let next := source.withChanges updates
    (fun s w _ _ v member => by
      obtain ⟨span,_,hit⟩ := List.mem_filterMap.mp member
      unfold write valueWrite at hit
      split at hit
      · contradiction
      · have ⟨sameSpan,sameValue⟩ := Prod.mk.inj (Option.some.inj hit)
        have ⟨sameStart,sameWidth⟩ := Prod.mk.inj sameSpan
        exact (congr (congr (congrArg (IsMinimumValue after price) sameStart) sameWidth) sameValue) ▸
          (fresh span).property)
    (fun s w p f unwritten => by
      let i : Fin slots := ⟨s,by omega⟩
      let old := reader.get s w p f
      have hit : old.AvoidsWhere batch.reject := by
        by_cases affected : batch.offset i ≤ w
        · let span : AffectedSpan batch := ⟨i,w,p,f,affected⟩
          by_cases yes : (allows span).val = true
          · exact ((allows span).property p f).mp yes
          · have listed : ((s,w),(fresh span).val) ∈ updates :=
              List.mem_filterMap.mpr ⟨span,span.listed,by simp [write,valueWrite,yes,span,i]⟩
            exact (unwritten _ listed).elim
        · exact batch.avoids_early i w p f (by omega) old
      exact (old.retainedAfterErasingWhere hit erases).isMinimum)
  let work : ErasureWork := ⟨false,checked.work.visited,false,repaired.work.refreshed,repaired.work.splitPrices⟩
  (next,work)

theorem ValueSnapshot.eraseBatch_value_eq (source : ValueSnapshot allowed price slots)
    (available : (s w : Nat) → Decidable (allowed s w)) (batch : ErasureBatch keys slots)
    (erases : ErasesWhere allowed after batch.reject) (rebuilt : Chart after price slots)
    (s w : Nat) (p : 0 < w) (f : s+w ≤ slots) :
    ((source.eraseBatch available batch erases).1.get s w p f).value = (rebuilt.spanMinimum s w p f).value :=
  MinimumValue.eq_minimum _ _

end CVLab.IntervalCover

import CVLab.ParallelStoppedChains
import CVLab.OrderedIntLookup

namespace CVLab.IndexedChainQueries

open GuardedGliderOutput ParallelStoppedChains

structure Lane where
  anchor : Int
  read : Nat → Config

structure Index where
  highLife : Bool
  lanes : Array Lane

private def laneFor (high : Bool) (slots : List ChainSlot) (fills : Fillings slots)
    (layout : Array ChainSlot) (same : layout = slots.toArray) (i : Fin slots.length) : Lane :=
  let slot := layout[i.val]'(by rw [same]; simp)
  let aligned : slot = slots[i.val] := by simp [slot,same]
  let inputs : ChainInputs slot := cast (congrArg ChainInputs aligned.symm) (fills i)
  ⟨transverse slot.source.anchor,fun time => slot.query high inputs time⟩

/-- Materialize the layout once, with an array of one point evaluator per
    lane. Querying the array does not traverse the original layout list. -/
def compile (high : Bool) (slots : List ChainSlot) (fills : Fillings slots) : Index :=
  let layout := slots.toArray
  ⟨high,(List.ofFn (laneFor high slots fills layout rfl)).toArray⟩

private theorem compile_size (high : Bool) (slots : List ChainSlot) (fills : Fillings slots) :
    (compile high slots fills).lanes.size = slots.length := by simp [compile]

private theorem entryAt (high : Bool) (slots : List ChainSlot) (fills : Fillings slots) (i : Fin slots.length) :
    (compile high slots fills).lanes[i.val]'(by rw [compile_size]; exact i.isLt) =
      ⟨transverse slots[i.val].source.anchor,fun t => slots[i.val].query high (fills i) t⟩ := by
  simp [compile,laneFor]

private def anchorAt (index : Index) (i : Nat) : Int :=
  if h : i < index.lanes.size then index.lanes[i].anchor else 0

private theorem anchorAt_compiled (high : Bool) (slots : List ChainSlot) (fills : Fillings slots) (i : Fin slots.length) :
    anchorAt (compile high slots fills) i.val = transverse slots[i.val].source.anchor := by
  unfold anchorAt
  have valid : i.val < (compile high slots fills).lanes.size := by rw [compile_size]; exact i.isLt
  rw [dif_pos valid,entryAt]

private theorem anchorOrder (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots) (fills : Fillings slots)
    (i j : Nat) (order : i ≤ j) (valid : j < slots.length) :
    anchorAt (compile high slots fills) i ≤ anchorAt (compile high slots fills) j := by
  by_cases same : i = j
  · simp only [same,Int.le_refl]
  · have inside : i < slots.length := by omega
    change anchorAt (compile high slots fills) (⟨i,inside⟩ : Fin slots.length).val ≤
      anchorAt (compile high slots fills) (⟨j,valid⟩ : Fin slots.length).val
    rw [anchorAt_compiled,anchorAt_compiled]
    have gap := (List.pairwise_iff_getElem.mp layout) i j inside valid (by omega)
    have nonnegative : 0 ≤ (strideFor high slots[j].waits.length : Int) := by omega
    change transverse slots[i].source.anchor ≤ transverse slots[j].source.anchor
    omega

private def candidate (index : Index) (time : Nat) (p : Point) : Nat :=
  OrderedIntLookup.firstAtLeast (anchorAt index) index.lanes.size
    (transverse p-(FiveInput.sourceBand index.highLife time).hi)

/-- Binary-search the first lane whose upper transverse edge reaches the point.
    At most one cached chain evaluator is then called. -/
def read (index : Index) (time : Nat) : Config := fun p =>
  let j := candidate index time p
  if h : j < index.lanes.size then index.lanes[j].read time p else false

theorem read_eq_query (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (fills : Fillings slots) (time : Nat) :
    read (compile high slots fills) time = ParallelStoppedChains.query high slots fills time := by
  let index := compile high slots fills
  let key := anchorAt index
  let upper := (FiveInput.sourceBand high time).hi
  funext p
  let threshold := transverse p-upper
  let j := candidate index time p
  have len : index.lanes.size = slots.length := compile_size high slots fills
  have cutoff : j = OrderedIntLookup.firstAtLeast key slots.length threshold := by
    unfold j candidate threshold upper
    rw [len]
    rfl
  have where_ := OrderedIntLookup.firstAtLeast_spec key slots.length threshold (anchorOrder high slots layout fills)
  change _ ∧ _ ∧ _ at where_
  rw [← cutoff] at where_
  obtain ⟨withinSize,skipped,remaining⟩ := where_
  have onlyHit (i : Fin slots.length) (live : slots[i.val].query high (fills i) time p = true) : i.val = j := by
    have inside : (slots[i.val].band high time).contains p := by
      unfold ChainSlot.query at live
      split at live
      · assumption
      · cases live
    by_cases before : i.val < j
    · have prev := skipped i.val before
      change anchorAt (compile high slots fills) i.val < threshold at prev
      rw [anchorAt_compiled high slots fills i] at prev
      have hi := inside.2
      change transverse p ≤ upper+transverse slots[i.val].source.anchor at hi
      change _ < transverse p-upper at prev
      omega
    · by_cases after : j < i.val
      · have there : j < slots.length := by omega
        let first : Fin slots.length := ⟨j,there⟩
        have reaches := remaining j (Nat.le_refl _) there
        change threshold ≤ anchorAt (compile high slots fills) first.val at reaches
        rw [anchorAt_compiled high slots fills first] at reaches
        have distance := bands_ordered high slots layout time first i after
        have lo := inside.1
        change upper+transverse slots[first.val].source.anchor+4 ≤ (slots[i.val].band high time).lo at distance
        change transverse p-upper ≤ _ at reaches
        omega
      · omega
  change (if h : j < index.lanes.size then index.lanes[j].read time p else false) =
    overlay ((List.finRange slots.length).map fun i => slots[i.val].query high (fills i) time) p
  split
  · rename_i present
    have withinList : j < slots.length := by omega
    let first : Fin slots.length := ⟨j,withinList⟩
    have picked := entryAt high slots fills first
    change index.lanes[j].read time p =
      overlay ((List.finRange slots.length).map fun i => slots[i.val].query high (fills i) time) p
    change index.lanes[j] =
      ⟨transverse slots[first.val].source.anchor,fun t => slots[first.val].query high (fills first) t⟩ at picked
    rw [picked]
    apply Bool.eq_iff_iff.mpr
    rw [overlay_live]
    constructor
    · intro live
      have listed : first ∈ List.finRange slots.length :=
        List.mem_iff_getElem.mpr ⟨j,by simpa only [List.length_finRange] using withinList,by simp [first]⟩
      exact ⟨_,List.mem_map.mpr ⟨first,listed,rfl⟩,live⟩
    · rintro ⟨_,listed,live⟩
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp listed
      have equal : i = first := Fin.ext (onlyHit i live)
      subst i
      exact live
  · rename_i missing
    apply Eq.symm
    apply Bool.eq_false_iff.mpr
    intro active
    obtain ⟨_,inList,live⟩ := overlay_live.mp active
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp inList
    have hit := onlyHit i live
    have inside := i.isLt
    omega

/-- Indexed reads equal the actual whole-plane evolution under the proven
    spacing contract. -/
theorem read_exact (high : Bool) (slots : List ChainSlot) (layout : Spaced high slots)
    (fills : Fillings slots) (time : Nat) :
    evolve (PlanarRaster.rasterRule high) time (ParallelStoppedChains.initial slots fills) =
      read (compile high slots fills) time := by
  rw [read_eq_query high slots layout fills,ParallelStoppedChains.query_exact high slots layout fills]

end CVLab.IndexedChainQueries

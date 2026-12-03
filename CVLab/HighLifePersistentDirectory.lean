import CVLab.HighLifeRouteReadout
import CVLab.PersistentCutSlots

namespace CVLab.HighLifeRowBlocks.Clause

variable {n k : Nat} {α : Type}

abbrev RouteEntry (n k : Nat) := RouteFrame n k × Summary k

private def RouteTrace.localRows : RouteTrace n k → List (RouteEntry n k)
  | .root _ => []
  | .step summary frame _ outer => (frame, summary) :: outer.localRows

private theorem RouteTrace.localRows_collect (trace : RouteTrace n k) : trace.localRows.reverse = trace.collect [] := by
  induction trace with
  | root => rfl
  | step summary frame _ outer ih => simp [localRows, collect, ih, outer.collect_append [(frame,summary)]]

private theorem RouteTrace.localRows_length (trace : RouteTrace n k) : trace.localRows.length = trace.frames.length := by
  rw [← List.length_reverse, localRows_collect, collect_length]

private theorem RouteTrace.localRows_drop (trace : RouteTrace n k) (top next : Summary k) :
    let patch := trace.update top next
    patch.trace.localRows.drop patch.factors.length = trace.localRows.drop patch.factors.length := by
  induction trace generalizing next with
  | root => dsimp only; rw [RouteTrace.update]; split <;> rfl
  | step old frame factor outer ih =>
    dsimp only
    rw [RouteTrace.update]
    split
    · rfl
    · simp only [localRows, List.length_cons, List.drop_succ_cons]
      exact ih (frame.prepare next).1

/-- Collect only the changed leaf-side frames, in root order within the changed interval. -/
private def RouteTrace.collectRecent (acc : List (RouteEntry n k)) : Nat → RouteTrace n k → List (RouteEntry n k)
  | 0, _ | _, .root _ => acc
  | count+1, .step summary frame _ outer => outer.collectRecent ((frame,summary) :: acc) count

private theorem RouteTrace.collectRecent_exact (trace : RouteTrace n k) (count : Nat) (acc : List (RouteEntry n k)) :
    trace.collectRecent acc count = (trace.localRows.take count).reverse ++ acc := by
  induction count generalizing trace acc with
  | zero => simp [collectRecent]
  | succ count ih =>
    cases trace <;> simp [collectRecent, localRows, ih, List.append_assoc]

private theorem RouteTrace.collect_after_edit (trace : RouteTrace n k) (top next : Summary k) :
    let patch := trace.update top next
    patch.trace.collect [] = (trace.collect []).take (trace.frames.length-patch.factors.length) ++
      patch.trace.collectRecent [] patch.factors.length := by
  dsimp only
  rw [← localRows_collect trace, ← localRows_collect, collectRecent_exact, List.append_nil]
  rw [← trace.localRows_length, ← List.reverse_drop, ← trace.localRows_drop top next,
    ← List.reverse_append, List.take_append_drop]

/-- Random access rows tied to the same snapshot as the witness transfers. -/
structure IndexedRoute.PersistentDirectory (cache : IndexedRoute n k) where
  slots : CutSlots (Option (RouteEntry n k)) 0 cache.capacity cache.height
  layout : ∀ cut, cut < cache.capacity → slots.get cut = some ((cache.trace.collect [])[cut]?)

def IndexedRoute.persistentDirectory (cache : IndexedRoute n k) : cache.PersistentDirectory :=
  let rows := (cache.trace.collect []).toArray
  ⟨CutSlots.build (fun cut => rows[cut]?) cache.tree,
   fun cut inside => by
     simpa only [rows, List.getElem?_toArray] using
       (CutSlots.get_build (fun j => rows[j]?) cache.tree cut (Nat.zero_le _) inside)⟩

variable {cache : IndexedRoute n k}

def IndexedRoute.PersistentDirectory.get (dir : cache.PersistentDirectory) (cut : Nat) : Option (RouteEntry n k) :=
  (dir.slots.get cut).join

theorem IndexedRoute.PersistentDirectory.get_exact (dir : cache.PersistentDirectory) (cut : Nat) :
    dir.get cut = (cache.trace.collect [])[cut]? := by
  by_cases inside : cut < cache.capacity
  · rw [get, dir.layout cut inside]; rfl
  · have past := Nat.le_of_not_gt inside
    rw [get, dir.slots.get_outside cut (.inr past)]
    exact (List.getElem?_eq_none (by rw [cache.trace.collect_length, ← cache.lengthEq]; exact Nat.le_trans cache.covered past)).symm

structure IndexedRoute.DirectoryEdit (cache : IndexedRoute n k) (next : Summary k) (closed : next.Closed) where
  routeEdit : IndexedRoute.Edit n k
  directory : routeEdit.cache.PersistentDirectory
  work : SlotChanges
  routeExact : routeEdit = cache.replace next closed

/-- Update the directory of an existing snapshot without traversing its unchanged ancestor chain. -/
def IndexedRoute.PersistentDirectory.replace (dir : cache.PersistentDirectory) (next : Summary k) (closed : next.Closed) :
    cache.DirectoryEdit next closed :=
  let edited := cache.replace next closed
  let start := cache.length-edited.closures
  let delta := (edited.cache.trace.collectRecent [] edited.closures).toArray
  let replacement := fun cut => delta[cut-start]?
  let patched := dir.slots.replaceRange start cache.length replacement
  ⟨edited, ⟨patched.1, by
    intro cut inside
    have segment : edited.cache.trace.collect [] = (cache.trace.collect []).take start ++
        edited.cache.trace.collectRecent [] edited.closures := by
      simpa only [edited, IndexedRoute.replace, start, List.size_toArray, List.length_reverse, cache.lengthEq] using
        cache.trace.collect_after_edit cache.root next
    have oldSize : (cache.trace.collect []).length = cache.length := by rw [RouteTrace.collect_length, cache.lengthEq]
    have prefixSize : ((cache.trace.collect []).take start).length = start := by
      simp only [List.length_take, oldSize, Nat.min_eq_left (show start ≤ cache.length from Nat.sub_le _ _)]
    have newSize : (edited.cache.trace.collect []).length = cache.length := by
      rw [RouteTrace.collect_length, ← edited.cache.lengthEq, IndexedRoute.replace_length]
    change patched.1.get cut = some ((edited.cache.trace.collect [])[cut]?)
    rw [CutSlots.get_replaceRange _ _ _ _ _ (Nat.zero_le _) inside, dir.layout cut inside]
    by_cases front : cut < start
    · have unchanged : ¬(start ≤ cut ∧ cut < cache.length) := by omega
      rw [if_neg unchanged, segment, List.getElem?_append_left (prefixSize.symm ▸ front), List.getElem?_take_of_lt front]
    · by_cases last : cut < cache.length
      · rw [if_pos ⟨Nat.le_of_not_gt front,last⟩, segment,
          List.getElem?_append_right (prefixSize.symm ▸ Nat.le_of_not_gt front), prefixSize]
        simp only [replacement, delta, List.getElem?_toArray]
      · rw [if_neg (fun h => last h.2), List.getElem?_eq_none (oldSize.symm ▸ Nat.le_of_not_gt last),
          List.getElem?_eq_none (newSize.symm ▸ Nat.le_of_not_gt last)]⟩, patched.2, rfl⟩

theorem IndexedRoute.PersistentDirectory.replace_count (dir : cache.PersistentDirectory) (next : Summary k) (closed : next.Closed) :
    let edit := dir.replace next closed
    edit.work.leaves = edit.routeEdit.closures ∧ edit.work.branches ≤ edit.routeEdit.closures-1+2*cache.height ∧
      (edit.routeEdit.closures = 0 → edit.work = ⟨0,0⟩) := by
  have count := (cache.replace_exact next closed).2.2.2.1
  have actual := dir.slots.replaceRange_leaves (cache.length-(cache.replace next closed).closures) cache.length
    (fun cut => (RouteTrace.collectRecent [] (cache.replace next closed).closures
      (cache.replace next closed).cache.trace).toArray[cut-(cache.length-(cache.replace next closed).closures)]?)
  have bounded := dir.slots.replaceRange_branches (cache.length-(cache.replace next closed).closures) cache.length
    (fun cut => (RouteTrace.collectRecent [] (cache.replace next closed).closures
      (cache.replace next closed).cache.trace).toArray[cut-(cache.length-(cache.replace next closed).closures)]?)
  have reduce := Nat.sub_sub_self count
  refine ⟨?_, ?_, ?_⟩
  · simpa only [replace, Nat.min_eq_right cache.covered, Nat.max_eq_right (Nat.zero_le _), reduce] using actual
  · simpa only [replace, Nat.min_eq_right cache.covered, Nat.max_eq_right (Nat.zero_le _), reduce] using bounded
  · intro empty
    have noClosures : (cache.replace next closed).closures = 0 := empty
    have noRange : cache.length ≤ cache.length-(cache.replace next closed).closures := by rw [noClosures, Nat.sub_zero]; exact Nat.le_refl _
    exact congrArg Prod.snd (dir.slots.replaceRange_empty _ _ _ (.inr (.inr noRange)))

theorem IndexedRoute.PersistentDirectory.replace_prefix (dir : cache.PersistentDirectory) (next : Summary k)
    (closed : next.Closed) (cut : Nat) (prior : cut < cache.length-(dir.replace next closed).routeEdit.closures) :
    (dir.replace next closed).directory.get cut = dir.get cut := by
  have before : cut < cache.length-(cache.replace next closed).closures := prior
  have inside : cut < cache.capacity := Nat.lt_of_lt_of_le before (Nat.le_trans (Nat.sub_le _ _) cache.covered)
  have misses : ¬(cache.length-(cache.replace next closed).closures ≤ cut ∧ cut < cache.length) :=
    fun h => Nat.not_le_of_gt before h.1
  simp only [replace, get, CutSlots.get_replaceRange _ _ _ _ _ (Nat.zero_le _) inside, if_neg misses]

def IndexedRoute.PersistentDirectory.query (dir : cache.PersistentDirectory) (cut : Nat) (input : Vector Bool k)
    (exit : RouteExit n) : Option Bool :=
  (dir.get cut).bind fun entry => entry.1.readExit entry.2 input.get exit

theorem IndexedRoute.PersistentDirectory.query_exact (dir : cache.PersistentDirectory) {program : NamedNetwork n k}
    (leaf : Prepared program) (same : cache.trace.start.Same leaf.view.summary) (v : Vector Bool k)
    (legal : cache.root.Accepts v.get) (cut : Nat) (bound : cut ≤ cache.length) (exit : RouteExit n)
    (entry : RouteEntry n k) (found : dir.get cut = some entry) :
    let frames := cache.trace.frames.reverse
    let whole := (RouteFrame.path frames).apply leaf
    dir.query cut (cache.readCut cut bound v.get) exit =
      whole.view.query v.get ((RouteFrame.path (frames.take cut)).address (entry.1.exitAddress exit)) := by
  have occurs := (dir.get_exact cut).symm.trans found
  simpa only [query, found, Option.some_bind] using cache.queryAt_exact leaf same v legal cut bound exit entry occurs

structure ExitReads (n : Nat) (α : Type) where
  results : List ((Nat × (α × RouteExit n)) × Option Bool)
  applications : Nat
  closures : Nat

private def IndexedRoute.PersistentDirectory.queryGroup (dir : cache.PersistentDirectory)
    (group : CutGroup k (α × RouteExit n)) : List ((Nat × (α × RouteExit n)) × Option Bool) × Nat :=
  match dir.get group.cut with
  | none => (group.requests.map fun q => (q, none), 0)
  | some entry =>
    (entry.1.readExits entry.2 group.input.get group.requests (fun q => q.2.2), 1)

private theorem IndexedRoute.PersistentDirectory.queryGroup_exact (dir : cache.PersistentDirectory)
    (group : CutGroup k (α × RouteExit n)) (aligned : ∀ q ∈ group.requests, q.1 = group.cut) :
    (dir.queryGroup group).1 = group.answers.map (fun (q, v) => (q, dir.query q.1 v q.2.2)) := by
  rw [queryGroup, CutGroup.answers, List.map_map]
  split <;> rename_i lookup <;> simp only [RouteFrame.readExits_exact] <;>
    apply List.map_congr_left <;> intro q member <;>
    simp [Function.comp_def, query, aligned q member, lookup]

/-- Query each occupied cut once, and share its bag closure across all exits from that cut. -/
def IndexedRoute.PersistentDirectory.queryBatch (dir : cache.PersistentDirectory)
    (pending : List (Nat × (α × RouteExit n))) (v : Vector Bool k) (inside : ∀ q ∈ pending, q.1 < cache.length) :
    ExitReads n α :=
  let grouped := cache.tree.readGroupedBatch pending v
    (fun q member => ⟨Nat.zero_le _, Nat.le_trans (Nat.le_of_lt (inside q member)) cache.covered⟩)
  let decoded := grouped.1.map dir.queryGroup
  ⟨decoded.flatMap Prod.fst, grouped.2, (decoded.map Prod.snd).sum⟩

theorem IndexedRoute.PersistentDirectory.queryBatch_exact (dir : cache.PersistentDirectory) {program : NamedNetwork n k}
    (leaf : Prepared program) (same : cache.trace.start.Same leaf.view.summary) (v : Vector Bool k)
    (legal : cache.root.Accepts v.get) (pending : List (Nat × (α × RouteExit n)))
    (inside : ∀ q ∈ pending, q.1 < cache.length) :
    let frames := cache.trace.frames.reverse
    let whole := (RouteFrame.path frames).apply leaf
    (dir.queryBatch pending v inside).results.Perm (pending.map fun q =>
      (q, (dir.get q.1).bind fun entry =>
        whole.view.query v.get ((RouteFrame.path (frames.take q.1)).address (entry.1.exitAddress q.2.2)))) := by
  let fit := fun q member => (⟨Nat.zero_le q.1, Nat.le_trans (Nat.le_of_lt (inside q member)) cache.covered⟩ :
    0 ≤ q.1 ∧ q.1 ≤ cache.capacity)
  let read := fun (answer : (Nat × (α × RouteExit n)) × Vector Bool k) =>
    (answer.1, dir.query answer.1.1 answer.2 answer.1.2.2)
  let grouped := (cache.tree.readGroupedBatch pending v fit).1
  have shape := cache.tree.readGroupedBatch_groups pending v fit
  have flatten : (grouped.map dir.queryGroup).flatMap Prod.fst = (grouped.flatMap CutGroup.answers).map read := by
    rw [List.flatMap_map, List.map_flatMap, List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro group member
    exact dir.queryGroup_exact group (shape.2 group member).2.2
  change ((grouped.map dir.queryGroup).flatMap Prod.fst).Perm _
  rw [flatten]
  refine ((cache.tree.readBatch_exact cache.validTree pending v fit).map read).trans (.of_eq ?_)
  rw [List.map_map, ← List.attach_map_val (l := pending)]
  apply List.map_congr_left
  intro ⟨q, member⟩ _
  change read (q, cache.readCut q.1 (Nat.le_of_lt (inside q member)) v.get) = _
  apply congrArg (Prod.mk q)
  cases found : dir.get q.1 with
  | none => simp [read, query, found]
  | some entry =>
    simpa only [read, found, Option.some_bind] using
      dir.query_exact leaf same v legal q.1 (Nat.le_of_lt (inside q member)) q.2.2 entry found

theorem IndexedRoute.PersistentDirectory.queryBatch_closures (dir : cache.PersistentDirectory)
    (pending : List (Nat × (α × RouteExit n))) (v : Vector Bool k) (inside : ∀ q ∈ pending, q.1 < cache.length) :
    let fit := fun q member => (⟨Nat.zero_le q.1, Nat.le_trans (Nat.le_of_lt (inside q member)) cache.covered⟩ :
      0 ≤ q.1 ∧ q.1 ≤ cache.capacity)
    let cuts := (cache.tree.readGroupedBatch pending v fit).1.map CutGroup.cut
    (dir.queryBatch pending v inside).closures = cuts.length ∧ cuts.Pairwise (· < ·) ∧
      ∀ cut, cut ∈ cuts ↔ ∃ q ∈ pending, q.1 = cut := by
  dsimp only
  let fit := fun q member => (⟨Nat.zero_le q.1, Nat.le_trans (Nat.le_of_lt (inside q member)) cache.covered⟩ :
    0 ≤ q.1 ∧ q.1 ≤ cache.capacity)
  let groups := (cache.tree.readGroupedBatch pending v fit).1
  have shape := cache.tree.readGroupedBatch_groups pending v fit
  have identifiers := (cache.tree.readBatch_exact cache.validTree pending v fit).map Prod.fst
  have memberships : ((groups.flatMap CutGroup.answers).map Prod.fst).Perm pending := by
    have projected : pending.attach.map (fun q => q.val) = pending := by
      simpa only [List.map_id_fun] using (List.attach_map_val (l := pending) (f := id))
    simpa only [TransferIndex.readBatch, List.map_map, Function.comp_def, projected] using identifiers
  have request_mem (g : CutGroup k (α × RouteExit n)) (groupMem : g ∈ groups) (q : Nat × (α × RouteExit n))
      (mem : q ∈ g.requests) : q ∈ pending := by
    apply memberships.subset
    refine List.mem_map.mpr ⟨(q, g.input), ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨g, groupMem, List.mem_map.mpr ⟨q, mem, rfl⟩⟩
  have hasRequest (g : CutGroup k (α × RouteExit n)) (member : g ∈ groups) : ∃ q ∈ pending, q.1 = g.cut := by
    have data := shape.2 g member
    cases pendingAt : g.requests with
    | nil => exact (data.2.1 pendingAt).elim
    | cons q tail =>
      have there : q ∈ g.requests := by rw [pendingAt]; simp
      exact ⟨q, request_mem g member q there, data.2.2 q there⟩
  refine ⟨?_, List.pairwise_map.mpr shape.1, ?_⟩
  · change (((groups.map dir.queryGroup).map Prod.snd).sum) = (groups.map CutGroup.cut).length
    rw [List.map_map, List.length_map]
    have oneEach : groups.map (Prod.snd ∘ dir.queryGroup) = groups.map (fun _ => 1) := by
      apply List.map_congr_left
      intro g member
      obtain ⟨q, qIn, cut⟩ := hasRequest g member
      have real : g.cut < (cache.trace.collect []).length := by
        rw [RouteTrace.collect_length, ← cache.lengthEq, ← cut]
        exact inside q qIn
      have existsEntry : dir.get g.cut = some (cache.trace.collect [])[g.cut] := by
        rw [dir.get_exact, List.getElem?_eq_getElem real]
      simp [Function.comp_def, queryGroup, existsEntry]
    rw [oneEach]
    induction groups with
    | nil => rfl
    | cons g rest ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; rw [ih, Nat.add_comm]
  · intro cut
    constructor
    · intro member
      obtain ⟨g, groupMem, rfl⟩ := List.mem_map.mp member
      exact hasRequest g groupMem
    · rintro ⟨q, member, rfl⟩
      obtain ⟨answer, answered, rfl⟩ := List.mem_map.mp (memberships.symm.subset member)
      obtain ⟨group, groupMem, inGroup⟩ := List.mem_flatMap.mp answered
      obtain ⟨request, asked, same⟩ := List.mem_map.mp inGroup
      subst answer
      exact List.mem_map.mpr ⟨group, groupMem, (shape.2 group groupMem).2.2 request asked |>.symm⟩

end CVLab.HighLifeRowBlocks.Clause

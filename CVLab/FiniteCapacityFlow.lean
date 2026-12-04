import CVLab.FiniteReachability

namespace CVLab.FiniteCapacityFlow

abbrev Arc := Nat × Nat

/-- Finite residual capacities. An absent arc has capacity zero. -/
structure Network where
  rows : Array (Array Nat)

def Network.ofFn (size : Nat) (capacity : Nat → Nat → Nat) : Network :=
  ⟨Array.ofFn (n := size) fun i => Array.ofFn (n := size) fun j => capacity i.val j.val⟩

def Network.size (net : Network) : Nat := net.rows.size

def Network.capacity (net : Network) (i j : Nat) : Nat := (net.rows[i]?.getD #[])[j]?.getD 0

theorem Network.capacity_ofFn (size : Nat) (capacity : Nat → Nat → Nat) {i j : Nat}
    (source : i < size) (target : j < size) : (Network.ofFn size capacity).capacity i j = capacity i j := by
  simp [Network.ofFn,Network.capacity,getElem?_def,source,target]

theorem Network.size_ofFn (size : Nat) (capacity : Nat → Nat → Nat) : (Network.ofFn size capacity).size = size := by
  simp [Network.size,ofFn]

/-- All rows have the same size as the vertex set. -/
def Network.Square (net : Network) : Prop :=
  ∀ {i : Nat} {row : Array Nat}, net.rows[i]? = some row → row.size = net.size

theorem Network.square_ofFn (size : Nat) (capacity : Nat → Nat → Nat) :
    (Network.ofFn size capacity).Square := by
  intro i row found
  by_cases bounded : i < size
  · simp [Network.ofFn,getElem?_def,bounded] at found
    subst row
    simp [Network.size_ofFn]
  · simp [Network.ofFn,getElem?_def,bounded] at found

theorem Network.capacity_bounds {net : Network} (square : net.Square) {i j : Nat}
    (room : 0 < net.capacity i j) : i < net.size ∧ j < net.size := by
  unfold Network.capacity at room
  cases row : net.rows[i]? with
  | none => simp [row] at room
  | some entries =>
    have index : i < net.size := by
      unfold Network.size
      by_cases valid : i < net.rows.size
      · exact valid
      · simp [getElem?_def,valid] at row
    have same := square row
    refine ⟨index,?_⟩
    by_cases bounded : j < net.size
    · exact bounded
    · have absent : ¬ j < entries.size := by rwa [same]
      simp [row,getElem?_def,absent] at room

private def Network.write (net : Network) (i j value : Nat) : Network :=
  ⟨net.rows.modify i (fun row => row.setIfInBounds j value)⟩

@[simp] private theorem Network.size_write (net : Network) (i j value : Nat) :
    (net.write i j value).size = net.size := by simp [Network.write,Network.size]

private theorem Network.square_write {net : Network} (square : net.Square) (i j value : Nat) :
    (net.write i j value).Square := by
  intro u row found
  change (net.rows.modify i (fun entries => entries.setIfInBounds j value))[u]? = some row at found
  rw [Array.getElem?_modify] at found
  split at found
  · cases old : net.rows[u]? with
    | none => simp [old] at found
    | some before =>
      simp [old] at found
      subst row
      simp [square old]
  · rw [Network.size_write]
    exact square found

private theorem Network.write_capacity {net : Network} (square : net.Square) (arc : Arc)
    (inside : arc.1 < net.size ∧ arc.2 < net.size) (value : Nat) (read : Arc) :
    (net.write arc.1 arc.2 value).capacity read.1 read.2 = if arc = read then value else net.capacity read.1 read.2 := by
  obtain ⟨i,j⟩ := arc
  obtain ⟨u,v⟩ := read
  simp only [Network.write,Network.capacity,Prod.mk.injEq,Array.getElem?_modify]
  by_cases sameRow : i = u
  · subst u
    simp only [if_true,true_and]
    have within : i < net.rows.size := inside.1
    let entries := net.rows[i]'within
    have row : net.rows[i]? = some entries := by simp [getElem?_def,Network.size,within,entries]
    simp only [row,Option.map_some,Option.getD_some,Array.getElem?_setIfInBounds]
    have room : j < entries.size := square row ▸ inside.2
    by_cases sameCol : j = v
    · subst v
      simp [room]
    · simp [sameCol]
  · simp [sameRow]

structure Search where
  size : Nat
  labels : FiniteReachability.Labels size

def Search.reached (search : Search) (vertex : Nat) : Bool :=
  search.labels.seenAt vertex

def Network.positiveGraph (net : Network) : FiniteReachability.Graph net.size :=
  fun u v => decide (0 < net.capacity u.val v.val)

/-- Discover each vertex once. If the sink is unreached, the search exhausts the reachable set. -/
def Network.search (net : Network) (source sink : Nat) : Search :=
  ⟨net.size,if bounded : source < net.size then
    FiniteReachability.search net.positiveGraph ⟨source,bounded⟩ sink
  else Vector.replicate net.size none⟩

theorem Network.search_source (net : Network) {source sink : Nat} (bounded : source < net.size) :
    (net.search source sink).reached source = true := by
  change (if h : source < net.size then FiniteReachability.search net.positiveGraph ⟨source,h⟩ sink
    else Vector.replicate net.size none).seenAt source = true
  rw [dif_pos bounded]
  let root : Fin net.size := ⟨source,bounded⟩
  change (FiniteReachability.search net.positiveGraph root sink).seenAt root.val = true
  rw [FiniteReachability.Labels.seenAt_val]
  simp [FiniteReachability.Labels.seen,(FiniteReachability.search_spec net.positiveGraph root sink).1.rootLabel]

theorem Network.search_closed (net : Network) {source sink i j : Nat} (bounded : source < net.size)
    (missed : (net.search source sink).reached sink = false) (reach : (net.search source sink).reached i = true)
    (fromBound : i < net.size) (toBound : j < net.size) (link : 0 < net.capacity i j) :
    (net.search source sink).reached j = true := by
  let root : Fin net.size := ⟨source,bounded⟩
  let a : Fin net.size := ⟨i,fromBound⟩
  let b : Fin net.size := ⟨j,toBound⟩
  have searchLabels : (net.search source sink).labels = FiniteReachability.search net.positiveGraph root sink := by
    simp [Network.search,bounded,root]
  unfold Search.reached at *
  rw [searchLabels] at missed reach ⊢
  rw [← show a.val = i from rfl,FiniteReachability.Labels.seenAt_val] at reach
  rw [← show b.val = j from rfl,FiniteReachability.Labels.seenAt_val]
  exact (FiniteReachability.search_spec net.positiveGraph root sink).2 missed reach (decide_eq_true link)

/-- Erase the vertex bounds when passing a verified path to a residual matrix. -/
def rawArc {size : Nat} (edge : FiniteReachability.Arc size) : Arc :=
  (edge.1.val,edge.2.val)

private theorem rawArc_injective {size : Nat} (a b : FiniteReachability.Arc size)
    (same : rawArc a = rawArc b) : a = b :=
  Prod.ext (Fin.ext (congrArg Prod.fst same)) (Fin.ext (congrArg Prod.snd same))

def Search.path (search : Search) (source sink : Nat) : Option (List Arc) :=
  if start : source < search.size then
    if stop : sink < search.size then (search.labels.path ⟨source,start⟩ ⟨sink,stop⟩).map (List.map rawArc)
    else none
  else none

theorem Network.search_path_witness (net : Network) {source sink : Nat} (fromBound : source < net.size)
    (toBound : sink < net.size) (hit : (net.search source sink).reached sink = true) :
    ∃ path : List (FiniteReachability.Arc net.size),
      (net.search source sink).path source sink = some (path.map rawArc) ∧
      FiniteReachability.Walk (FiniteReachability.PathStep net.positiveGraph (net.search source sink).labels)
        ⟨source,fromBound⟩ path ⟨sink,toBound⟩ := by
  let root : Fin net.size := ⟨source,fromBound⟩
  let target : Fin net.size := ⟨sink,toBound⟩
  have searchLabels : (net.search source sink).labels = FiniteReachability.search net.positiveGraph root sink := by
    simp [Network.search,fromBound,root]
  have tree : FiniteReachability.Tree net.positiveGraph root (net.search source sink).labels := by
    rw [searchLabels]
    exact (FiniteReachability.search_spec net.positiveGraph root sink).1
  have seen : (net.search source sink).labels.seen target = true := by
    rw [← FiniteReachability.Labels.seenAt_val]
    exact hit
  obtain ⟨path,found,walk⟩ := tree.path_of_seen seen
  refine ⟨path,?_,walk⟩
  have both : (net.search source sink).path source sink =
      ((net.search source sink).labels.path root target).map (List.map rawArc) := by
    simp [Search.path,Network.search,fromBound,toBound,root,target]
  rw [both,found]
  rfl

def minimumFrom (capacity : α → Nat) : Nat → List α → Nat
  | bound, [] => bound
  | bound, arc::rest => minimumFrom capacity (min bound (capacity arc)) rest

theorem minimumFrom_exact (capacity : α → Nat) (bound amount : Nat) (arcs : List α) :
    amount ≤ minimumFrom capacity bound arcs ↔ amount ≤ bound ∧ ∀ arc ∈ arcs, amount ≤ capacity arc := by
  induction arcs generalizing bound with
  | nil => simp [minimumFrom]
  | cons arc rest ih =>
    simp only [minimumFrom,ih,Nat.le_min,List.mem_cons,forall_eq_or_imp,and_assoc]

def Network.bottleneck (net : Network) : List Arc → Nat
  | [] => 0
  | arc::rest =>
    minimumFrom (fun p => net.capacity p.1 p.2) (net.capacity arc.1 arc.2) rest

/-- Every positive admissible increment is bounded by the computed bottleneck. -/
theorem Network.bottleneck_exact (net : Network) (path : List Arc) (nonempty : path ≠ []) (amount : Nat) :
    amount ≤ net.bottleneck path ↔ ∀ arc ∈ path, amount ≤ net.capacity arc.1 arc.2 := by
  cases path with
  | nil => contradiction
  | cons arc rest => simp [Network.bottleneck,minimumFrom_exact,List.mem_cons,forall_eq_or_imp]

theorem minimumFrom_attained (capacity : α → Nat) (arcs : List α) (bound : Nat) :
    minimumFrom capacity bound arcs = bound ∨ ∃ arc ∈ arcs, minimumFrom capacity bound arcs = capacity arc := by
  induction arcs generalizing bound with
  | nil => exact .inl rfl
  | cons arc rest ih =>
    rw [minimumFrom]
    rcases ih (min bound (capacity arc)) with hit | ⟨next,used,hit⟩
    · by_cases small : bound ≤ capacity arc
      · exact .inl (hit.trans (Nat.min_eq_left small))
      · exact .inr ⟨arc,List.mem_cons_self,hit.trans (Nat.min_eq_right (Nat.le_of_not_le small))⟩
    · exact .inr ⟨next,List.mem_cons_of_mem _ used,hit⟩

theorem Network.bottleneck_attained (net : Network) (path : List Arc) (nonempty : path ≠ []) :
    ∃ arc ∈ path, net.bottleneck path = net.capacity arc.1 arc.2 := by
  cases path with
  | nil => contradiction
  | cons arc rest =>
    rcases minimumFrom_attained (fun p => net.capacity p.1 p.2) rest (net.capacity arc.1 arc.2) with
      atHead | ⟨next,used,atTail⟩
    · exact ⟨arc,List.mem_cons_self,atHead⟩
    · exact ⟨next,List.mem_cons_of_mem _ used,atTail⟩

structure AugmentingPath (net : Network) (path : List Arc) : Prop where
  nonempty : path ≠ []
  positive : ∀ arc ∈ path, 0 < net.capacity arc.1 arc.2
  distinct : path.Nodup
  noReverse : ∀ arc ∈ path, (arc.2,arc.1) ∉ path

theorem AugmentingPath.bottleneck_pos {net : Network} {path : List Arc} (good : AugmentingPath net path) :
    0 < net.bottleneck path :=
  (net.bottleneck_exact path good.nonempty 1).mpr good.positive

theorem Network.search_augmenting_path (net : Network) {source sink : Nat} (fromBound : source < net.size)
    (toBound : sink < net.size) (distinct : source ≠ sink) (hit : (net.search source sink).reached sink = true) :
    ∃ path, (net.search source sink).path source sink = some path ∧ AugmentingPath net path := by
  obtain ⟨arcs,found,walk⟩ := net.search_path_witness fromBound toBound hit
  refine ⟨_,found,⟨?_,?_,walk.nodup.map _ (fun a b diff same => diff (rawArc_injective a b same)),?_⟩⟩
  · intro empty
    have bare : arcs = [] := List.map_eq_nil_iff.mp empty
    rw [bare] at walk
    exact distinct (congrArg Fin.val walk.empty_end)
  · rintro _ used
    obtain ⟨arc,listed,rfl⟩ := List.mem_map.mp used
    exact of_decide_eq_true (walk.edges arc listed).1
  · intro arc used reverse
    obtain ⟨forward,forwardUsed,rfl⟩ := List.mem_map.mp used
    obtain ⟨back,backUsed,eq⟩ := List.mem_map.mp reverse
    have matchBack : back = (forward.2,forward.1) := rawArc_injective _ _ eq
    exact walk.no_reverse forwardUsed (matchBack ▸ backUsed)

private def Network.debit (net : Network) (amount : Nat) (arc : Arc) : Network :=
  net.write arc.1 arc.2 (net.capacity arc.1 arc.2 - amount)

private theorem Network.debit_capacity (net : Network) (amount : Nat) (arc read : Arc) :
    (net.debit amount arc).capacity read.1 read.2 =
      if arc = read then net.capacity read.1 read.2 - amount else net.capacity read.1 read.2 := by
  obtain ⟨i,j⟩ := arc
  obtain ⟨u,v⟩ := read
  simp only [debit,write,capacity,Prod.mk.injEq,Array.getElem?_modify]
  by_cases src : i = u
  · subst u
    simp only [if_true,true_and]
    cases val : net.rows[i]? with
    | none => simp [val]
    | some row =>
      simp only [val,Option.map_some,Option.getD_some,Array.getElem?_setIfInBounds]
      by_cases dst : j = v
      · subst v
        by_cases within : j < row.size
        · simp [within]
        · simp [within,getElem?_def]
      · simp [dst]
  · simp [src]

def Network.subtractPath (net : Network) (amount : Nat) (path : List Arc) : Network :=
  path.foldl (fun residual arc => residual.debit amount arc) net

theorem Network.subtractPath_capacity (net : Network) (amount : Nat) (path : List Arc)
    (simple : path.Nodup) (arc : Arc) :
    (net.subtractPath amount path).capacity arc.1 arc.2 =
      if arc ∈ path then net.capacity arc.1 arc.2 - amount else net.capacity arc.1 arc.2 := by
  induction path generalizing net with
  | nil => simp [subtractPath]
  | cons first rest ih =>
    obtain ⟨fresh,unique⟩ := List.nodup_cons.mp simple
    rw [subtractPath,List.foldl_cons,← subtractPath,ih _ unique,net.debit_capacity]
    by_cases same : first = arc
    · subst first
      simp [fresh]
    · simp [same,Ne.symm same]

/-- Subtracting a bottleneck on a simple positive path never adds a positive slot,
and exhausts at least one used slot. -/
theorem Network.subtractBottleneck_progress (net : Network) (path : List Arc)
    (nonempty : path ≠ []) (simple : path.Nodup) (positive : ∀ arc ∈ path, 0 < net.capacity arc.1 arc.2) :
    (∀ arc : Arc, (net.subtractPath (net.bottleneck path) path).capacity arc.1 arc.2 ≤ net.capacity arc.1 arc.2) ∧
    ∃ arc : Arc, 0 < net.capacity arc.1 arc.2 ∧
      (net.subtractPath (net.bottleneck path) path).capacity arc.1 arc.2 = 0 := by
  constructor
  · intro arc
    rw [net.subtractPath_capacity _ _ simple]
    split
    · exact Nat.sub_le _ _
    · exact Nat.le_refl _
  · obtain ⟨arc,used,hit⟩ := net.bottleneck_attained path nonempty
    exact ⟨arc,positive arc used,by simp [net.subtractPath_capacity _ _ simple,used,hit]⟩

/-- Update one ordered arc and the corresponding reverse residual capacity. -/
def Network.augmentArc (net : Network) (amount : Nat) (arc : Arc) : Network :=
  let forward := net.debit amount arc
  forward.write arc.2 arc.1 (forward.capacity arc.2 arc.1 + amount)

def flipArc (arc : Arc) : Arc := (arc.2,arc.1)

@[simp] private theorem flipArc_flipArc (arc : Arc) : flipArc (flipArc arc) = arc := by
  cases arc <;> rfl

private theorem flipArc_eq_iff (a b : Arc) : flipArc a = b ↔ a = flipArc b := by
  constructor <;> intro hit
  · simpa only [flipArc_flipArc] using congrArg flipArc hit
  · simpa only [flipArc_flipArc] using congrArg flipArc hit

theorem Network.augmentArc_capacity {net : Network} (square : net.Square) (amount : Nat) {arc : Arc}
    (inside : arc.1 < net.size ∧ arc.2 < net.size) (different : flipArc arc ≠ arc) (read : Arc) :
    (net.augmentArc amount arc).capacity read.1 read.2 =
      if arc = read then net.capacity read.1 read.2 - amount
      else if flipArc arc = read then net.capacity read.1 read.2 + amount else net.capacity read.1 read.2 := by
  have forwardSquare : (net.debit amount arc).Square := Network.square_write square _ _ _
  have forwardSize : (net.debit amount arc).size = net.size := by simp [Network.debit]
  have reverseBounds : (flipArc arc).1 < (net.debit amount arc).size ∧
      (flipArc arc).2 < (net.debit amount arc).size := by
    rw [forwardSize]
    exact ⟨inside.2,inside.1⟩
  change ((net.debit amount arc).write (flipArc arc).1 (flipArc arc).2
    ((net.debit amount arc).capacity (flipArc arc).1 (flipArc arc).2 + amount)).capacity read.1 read.2 = _
  rw [Network.write_capacity forwardSquare (flipArc arc) reverseBounds,net.debit_capacity,net.debit_capacity]
  by_cases same : arc = read
  · subst read
    simp [different]
  · simp [same,Ne.symm different]
    split
    · rename_i isReverse
      rw [isReverse]
    · rfl

def Network.augment (net : Network) (amount : Nat) (path : List Arc) : Network :=
  path.foldl (fun residual arc =>
    residual.augmentArc amount arc) net

@[simp] theorem Network.size_augment (net : Network) (amount : Nat) (path : List Arc) :
    (net.augment amount path).size = net.size := by
  induction path generalizing net with
  | nil => rfl
  | cons arc rest ih =>
    rw [Network.augment,List.foldl_cons,← Network.augment,ih]
    simp [Network.augmentArc,Network.debit]

theorem Network.square_augment {net : Network} (square : net.Square) (amount : Nat) (path : List Arc) :
    (net.augment amount path).Square := by
  induction path generalizing net with
  | nil => exact square
  | cons arc rest ih =>
    rw [Network.augment,List.foldl_cons,← Network.augment]
    exact ih (Network.square_write (Network.square_write square _ _ _) _ _ _)

/-- On a simple path, debit its forward arcs, credit their reverses, and preserve every other slot. -/
theorem Network.augment_capacity {net : Network} (square : net.Square) (amount : Nat) {path : List Arc}
    (bounds : ∀ arc ∈ path, arc.1 < net.size ∧ arc.2 < net.size) (unique : path.Nodup)
    (opposite : ∀ arc ∈ path, flipArc arc ∉ path) (read : Arc) :
    (net.augment amount path).capacity read.1 read.2 =
      if read ∈ path then net.capacity read.1 read.2 - amount
      else if flipArc read ∈ path then net.capacity read.1 read.2 + amount else net.capacity read.1 read.2 := by
  induction path generalizing net with
  | nil => simp [Network.augment]
  | cons arc rest ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    have used : arc ∈ arc::rest := List.mem_cons_self
    have noBack := opposite arc used
    have notSelf : flipArc arc ≠ arc := fun same => noBack (same.symm ▸ used)
    have nextSquare : (net.augmentArc amount arc).Square := Network.square_write (Network.square_write square _ _ _) _ _ _
    have nextSize : (net.augmentArc amount arc).size = net.size := by simp [Network.augmentArc,Network.debit]
    have nextBounds (item : Arc) (used : item ∈ rest) :
        item.1 < (net.augmentArc amount arc).size ∧ item.2 < (net.augmentArc amount arc).size := by
      rw [nextSize]
      exact bounds item (List.mem_cons_of_mem _ used)
    have noOpp (item : Arc) (used : item ∈ rest) : flipArc item ∉ rest :=
      fun reversed => opposite item (List.mem_cons_of_mem _ used) (List.mem_cons_of_mem _ reversed)
    rw [Network.augment,List.foldl_cons,← Network.augment,ih nextSquare nextBounds distinct noOpp,
      Network.augmentArc_capacity square amount (bounds arc used) notSelf]
    by_cases forward : read = arc
    · subst read
      have noBackTail : flipArc arc ∉ rest := fun seen => noBack (List.mem_cons_of_mem _ seen)
      simp [fresh,notSelf,noBackTail]
    · by_cases reverse : read = flipArc arc
      · subst read
        have noBackTail : flipArc arc ∉ rest := fun seen => noBack (List.mem_cons_of_mem _ seen)
        simp [fresh,notSelf,Ne.symm notSelf,noBackTail,noBack]
      · have notReverse : flipArc read ≠ arc := fun eq => reverse ((flipArc_eq_iff _ _).mp eq)
        simp [forward,Ne.symm forward,reverse,Ne.symm reverse,notReverse]

/-- Forward and reverse residual capacities always sum to their original pair total. -/
theorem Network.augment_pair {net : Network} (square : net.Square) (amount : Nat) {path : List Arc}
    (good : AugmentingPath net path) (fits : ∀ arc ∈ path, amount ≤ net.capacity arc.1 arc.2) (i j : Nat) :
    (net.augment amount path).capacity i j + (net.augment amount path).capacity j i =
      net.capacity i j + net.capacity j i := by
  have bounds := fun arc used => Network.capacity_bounds square (good.positive arc used)
  rw [Network.augment_capacity square amount bounds good.distinct good.noReverse (i,j),
    Network.augment_capacity square amount bounds good.distinct good.noReverse (j,i)]
  change (if (i,j) ∈ path then _ else if (j,i) ∈ path then _ else _) +
    (if (j,i) ∈ path then _ else if (i,j) ∈ path then _ else _) = _
  by_cases forward : (i,j) ∈ path
  · have noBack := good.noReverse (i,j) forward
    have le : amount ≤ net.capacity i j := fits (i,j) forward
    simp only [if_pos forward,if_neg noBack]
    omega
  · by_cases reverse : (j,i) ∈ path
    · have le : amount ≤ net.capacity j i := fits (j,i) reverse
      simp only [if_pos reverse,if_neg forward]
      omega
    · simp [forward,reverse]

def Network.rowTotal (net : Network) (vertex : Nat) : Nat :=
  ((List.range net.size).map (net.capacity vertex)).sum

private theorem sum_change (xs : List Nat) (f g : Nat → Nat) (unique : xs.Nodup) {changed : Nat}
    (present : changed ∈ xs) (unchanged : ∀ x ∈ xs, x ≠ changed → g x = f x) :
    (xs.map g).sum + f changed = (xs.map f).sum + g changed := by
  induction xs with
  | nil => contradiction
  | cons x tail ih =>
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp present with rfl | remains
    · have tailEq : tail.map g = tail.map f := List.map_congr_left fun y used =>
        unchanged y (List.mem_cons_of_mem _ used) (fun same => fresh (same ▸ used))
      simp [tailEq,Nat.add_left_comm,Nat.add_comm]
    · have diff : x ≠ changed := fun same => fresh (same.symm ▸ remains)
      simp only [List.map_cons,List.sum_cons,unchanged x List.mem_cons_self diff]
      have rest := ih distinct remains (fun y used => unchanged y (List.mem_cons_of_mem _ used))
      omega

theorem Network.row_augmentArc {net : Network} (square : net.Square) (amount : Nat) {arc : Arc}
    (inside : arc.1 < net.size ∧ arc.2 < net.size) (different : arc.1 ≠ arc.2)
    (enough : amount ≤ net.capacity arc.1 arc.2) (i : Nat) :
    ((net.augmentArc amount arc).rowTotal i : Int) =
      (net.rowTotal i : Int) + (if i = arc.2 then (amount : Int) else 0) -
        (if i = arc.1 then (amount : Int) else 0) := by
  obtain ⟨u,v⟩ := arc
  have flipDiff : flipArc (u,v) ≠ (u,v) := fun hit => different (congrArg Prod.snd hit)
  have nextSize : (net.augmentArc amount (u,v)).size = net.size := by simp [Network.augmentArc,Network.debit]
  unfold Network.rowTotal
  rw [nextSize]
  by_cases fromHere : i = u
  · subst i
    have same (j : Nat) (away : j ≠ v) :
        (net.augmentArc amount (u,v)).capacity u j = net.capacity u j := by
      rw [show (net.augmentArc amount (u,v)).capacity u j = _ from
        Network.augmentArc_capacity square amount inside flipDiff (u,j)]
      simp [flipArc,Ne.symm away,Ne.symm different]
    have difference := sum_change _ (net.capacity u) ((net.augmentArc amount (u,v)).capacity u)
      List.nodup_range (List.mem_range.mpr inside.2) (fun j _ => same j)
    have slot : (net.augmentArc amount (u,v)).capacity u v = net.capacity u v - amount := by
      exact (Network.augmentArc_capacity square amount inside flipDiff (u,v)).trans (if_pos rfl)
    simp only [Prod.snd] at difference
    rw [slot] at difference
    simp only [if_true,if_neg different,Int.add_zero]
    change amount ≤ net.capacity u v at enough
    omega
  · by_cases toHere : i = v
    · subst i
      have same (j : Nat) (away : j ≠ u) :
          (net.augmentArc amount (u,v)).capacity v j = net.capacity v j := by
        rw [show (net.augmentArc amount (u,v)).capacity v j = _ from
          Network.augmentArc_capacity square amount inside flipDiff (v,j)]
        simp [flipArc,different,Ne.symm away]
      have difference := sum_change _ (net.capacity v) ((net.augmentArc amount (u,v)).capacity v)
        List.nodup_range (List.mem_range.mpr inside.1) (fun j _ => same j)
      have slot : (net.augmentArc amount (u,v)).capacity v u = net.capacity v u + amount := by
        simpa [flipArc,different] using Network.augmentArc_capacity square amount inside flipDiff (v,u)
      simp only [Prod.fst] at difference
      rw [slot] at difference
      simp only [if_true,if_neg fromHere,Int.sub_zero]
      omega
    · have same : (List.range net.size).map ((net.augmentArc amount (u,v)).capacity i) =
          (List.range net.size).map (net.capacity i) := by
        apply List.map_congr_left
        intro j _
        rw [show (net.augmentArc amount (u,v)).capacity i j = _ from
          Network.augmentArc_capacity square amount inside flipDiff (i,j)]
        simp [flipArc,Ne.symm fromHere,Ne.symm toHere]
      rw [same]
      simp [fromHere,toHere]

/-- A path augmentation conserves the total outgoing residual capacity at every internal vertex. -/
theorem Network.augment_row {n : Nat} {edge : FiniteReachability.Graph n}
    {labels : FiniteReachability.Labels n} {source sink : Fin n} {arcs : List (FiniteReachability.Arc n)}
    (walk : FiniteReachability.Walk (FiniteReachability.PathStep edge labels) source arcs sink)
    {net : Network} (size : net.size = n) (square : net.Square) (amount : Nat)
    (fits : ∀ arc ∈ arcs, amount ≤ net.capacity arc.1.val arc.2.val) (vertex : Nat) :
    ((net.augment amount (arcs.map rawArc)).rowTotal vertex : Int) =
      (net.rowTotal vertex : Int) + (if vertex = sink.val then (amount : Int) else 0) -
        (if vertex = source.val then (amount : Int) else 0) := by
  induction walk generalizing net with
  | nil =>
    change (net.rowTotal vertex : Int) = _
    omega
  | @cons u v w rest link tail ih =>
    let arc : Arc := (u.val,v.val)
    have inside : arc.1 < net.size ∧ arc.2 < net.size := size.symm ▸ ⟨u.isLt,v.isLt⟩
    have different : arc.1 ≠ arc.2 := by
      intro same
      have eq : u = v := Fin.ext same
      have proper := link.2
      rw [eq] at proper
      omega
    have enough : amount ≤ net.capacity arc.1 arc.2 := fits _ List.mem_cons_self
    let after := net.augmentArc amount arc
    have nextSquare : after.Square := Network.square_write (Network.square_write square _ _ _) _ _ _
    have nextSize : after.size = n := by simp [after,Network.augmentArc,Network.debit,size]
    have nextFits (a : FiniteReachability.Arc n) (used : a ∈ rest) :
        amount ≤ after.capacity a.1.val a.2.val := by
      have original := fits a (List.mem_cons_of_mem _ used)
      have current := FiniteReachability.Walk.cons link tail
      have neq : arc ≠ rawArc a := by
        intro same
        have exactArc := rawArc_injective (u,v) a same
        exact (List.nodup_cons.mp current.nodup).1 (exactArc.symm ▸ used)
      have noFlip : flipArc arc ≠ rawArc a := by
        intro same
        have exactArc := rawArc_injective (v,u) a same
        have noReverse := current.no_reverse (u := u) (v := w) (i := u) (j := v) List.mem_cons_self
        exact noReverse (List.mem_cons_of_mem _ (exactArc.symm ▸ used))
      have noSelf : flipArc arc ≠ arc := fun same => different (congrArg Prod.snd same)
      change amount ≤ after.capacity (rawArc a).1 (rawArc a).2
      rw [show after.capacity (rawArc a).1 (rawArc a).2 = _ from
        Network.augmentArc_capacity square amount inside noSelf (rawArc a),if_neg neq,if_neg noFlip]
      exact original
    have first := Network.row_augmentArc square amount inside different enough vertex
    have remaining := ih nextSize nextSquare nextFits
    change ((after.augment amount (rest.map rawArc)).rowTotal vertex : Int) = _
    rw [remaining]
    change (after.rowTotal vertex : Int) = _ at first
    rw [first]
    change _ + (if vertex = v.val then (amount : Int) else 0) - (if vertex = u.val then (amount : Int) else 0) +
      (if vertex = w.val then (amount : Int) else 0) - (if vertex = v.val then (amount : Int) else 0) = _
    omega

structure Result where
  residual : Network
  cut : Search
  augmentations : Nat

/-- The reference augmentation loop with an explicit remaining round budget. -/
def saturateFrom (source sink : Nat) : Nat → Nat → Network → Option Result
  | 0, _, _ => none
  | fuel+1, round, net =>
    let search := net.search source sink
    if !search.reached sink then some ⟨net,search,round⟩ else
      match search.path source sink with
      | none => none
      | some path =>
        let amount := net.bottleneck path
        if amount == 0 then none
        else saturateFrom source sink fuel (round+1) (net.augment amount path)

/-- Shortest residual paths with a graph-size bound on augmentations. -/
def Network.saturate (initial : Network) (source sink : Nat) : Option Result :=
  saturateFrom source sink (initial.size^3+1) 0 initial

private theorem saturateFrom_rounds {source sink : Nat} (fuel round : Nat) (net : Network)
    {result : Result} (found : saturateFrom source sink fuel round net = some result) :
    result.augmentations < round+fuel := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    unfold saturateFrom at found
    dsimp only at found
    split at found
    · obtain rfl := Option.some.inj found
      simp
    · split at found
      · contradiction
      · split at found
        · contradiction
        · have remaining := ih (round+1) _ found
          omega

theorem Network.saturate_rounds_le (net : Network) {source sink : Nat} {result : Result}
    (found : net.saturate source sink = some result) : result.augmentations ≤ net.size^3 := by
  have rounds := saturateFrom_rounds (net.size^3+1) 0 net found
  omega

/-- All these rounds start with a reachable sink and take a positive augmentation. -/
inductive Exhausted (source sink : Nat) : Nat → Network → Prop
  | zero (net : Network) : Exhausted source sink 0 net
  | step {fuel : Nat} {net : Network} {path : List Arc} :
    (net.search source sink).reached sink = true →
    (net.search source sink).path source sink = some path →
    AugmentingPath net path →
    Exhausted source sink fuel (net.augment (net.bottleneck path) path) →
    Exhausted source sink (fuel+1) net

private theorem saturateFrom_none {net : Network} {source sink : Nat} (fuel round : Nat)
    (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink) :
    saturateFrom source sink fuel round net = none ↔ Exhausted source sink fuel net := by
  induction fuel generalizing net round with
  | zero => exact ⟨fun _ => .zero _,fun _ => rfl⟩
  | succ fuel ih =>
    cases seen : (net.search source sink).reached sink with
    | false =>
      constructor
      · simp [saturateFrom,seen]
      · intro impossible
        cases impossible with
        | step hit => simp [seen] at hit
    | true =>
      obtain ⟨path,found,good⟩ := net.search_augmenting_path fromBound toBound distinct seen
      have positive := good.bottleneck_pos
      let next := net.augment (net.bottleneck path) path
      have size : next.size = net.size := net.size_augment _ _
      change saturateFrom source sink (fuel+1) round net = none ↔ _
      simp only [saturateFrom,seen,Bool.not_true,Bool.false_eq_true,if_false,found,
        beq_iff_eq,if_neg (Nat.ne_of_gt positive)]
      rw [ih (net := next) (round+1) (size.symm ▸ fromBound) (size.symm ▸ toBound)]
      constructor
      · exact .step seen found good
      · intro all
        cases all with
        | step _ other _ rest =>
          have same := Option.some.inj (other.symm.trans found)
          simpa [same,next] using rest

/-- With valid distinct endpoints, lack of a returned cut means the round budget was exhausted. -/
theorem Network.saturate_none {net : Network} {source sink : Nat} (fromBound : source < net.size)
    (toBound : sink < net.size) (distinct : source ≠ sink) :
    net.saturate source sink = none ↔ Exhausted source sink (net.size^3+1) net :=
  saturateFrom_none _ _ fromBound toBound distinct

private theorem saturateFrom_of_source_le {net : Network} {source sink : Nat} (fuel round : Nat)
    (square : net.Square) (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    (enough : net.rowTotal source < fuel) :
    ∃ result, saturateFrom source sink fuel round net = some result := by
  induction fuel generalizing net round with
  | zero => omega
  | succ fuel ih =>
    cases reached : (net.search source sink).reached sink with
    | false => exact ⟨⟨net,net.search source sink,round⟩,by simp [saturateFrom,reached]⟩
    | true =>
      obtain ⟨arcs,found,walk⟩ := net.search_path_witness fromBound toBound reached
      obtain ⟨path,hit,good⟩ := net.search_augmenting_path fromBound toBound distinct reached
      have same := Option.some.inj (hit.symm.trans found)
      subst path
      let amount := net.bottleneck (arcs.map rawArc)
      let next := net.augment amount (arcs.map rawArc)
      have positive : 0 < amount := good.bottleneck_pos
      have fits (arc : FiniteReachability.Arc net.size) (used : arc ∈ arcs) :
          amount ≤ net.capacity arc.1.val arc.2.val :=
        (net.bottleneck_exact _ good.nonempty amount).mp (Nat.le_refl _) (rawArc arc) (List.mem_map_of_mem used)
      have balance : (next.rowTotal source : Int) = (net.rowTotal source : Int) - amount := by
        have decrease := Network.augment_row walk rfl square amount fits source
        simpa [distinct] using decrease
      have smaller : next.rowTotal source < fuel := by omega
      have size : next.size = net.size := net.size_augment _ _
      obtain ⟨result,success⟩ := ih (round+1) (net := next) (Network.square_augment square _ _)
        (size.symm ▸ fromBound) (size.symm ▸ toBound) smaller
      have nonzero : net.bottleneck (arcs.map rawArc) ≠ 0 := Nat.ne_of_gt positive
      exact ⟨result,by simpa [saturateFrom,reached,found,nonzero,next] using success⟩

/-- The source capacity gives a value-dependent sufficient condition for the fixed bound. -/
theorem Network.saturate_of_source_le {net : Network} {source sink : Nat}
    (square : net.Square) (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    (enough : net.rowTotal source ≤ net.size^3) : ∃ result, net.saturate source sink = some result :=
  saturateFrom_of_source_le _ _ square fromBound toBound distinct (by omega)

private theorem saturateFrom_found {net : Network} (source sink fuel round : Nat) (square : net.Square)
    {result : Result} (success : saturateFrom source sink fuel round net = some result) :
    result.residual.size = net.size ∧ result.residual.Square ∧
      result.cut = result.residual.search source sink ∧ result.cut.reached sink = false := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    unfold saturateFrom at success
    dsimp only at success
    split at success
    · rename_i stop
      change some (Result.mk net (net.search source sink) round) = some result at success
      obtain rfl := Option.some.inj success
      exact ⟨rfl,square,rfl,by simpa using stop⟩
    · split at success
      · contradiction
      · rename_i path found
        split at success
        · contradiction
        · have good := ih _ (Network.square_augment square (net.bottleneck path) path) success
          simpa [Network.size_augment] using good

private theorem saturateFrom_closed {net : Network} (square : net.Square) {source sink fuel round : Nat}
    (sourceBound : source < net.size) {result : Result} (success : saturateFrom source sink fuel round net = some result) :
    result.cut.reached source = true ∧ result.cut.reached sink = false ∧
      ∀ {i j}, result.cut.reached i = true → 0 < result.residual.capacity i j → result.cut.reached j = true := by
  obtain ⟨size,shape,cut,missed⟩ := saturateFrom_found source sink _ _ square success
  have bounded : source < result.residual.size := size ▸ sourceBound
  have unseen : (result.residual.search source sink).reached sink = false := cut ▸ missed
  refine ⟨cut ▸ result.residual.search_source bounded,missed,fun {i j} reached adjacent => ?_⟩
  obtain ⟨fromBound,toBound⟩ := Network.capacity_bounds shape adjacent
  exact cut ▸ result.residual.search_closed bounded unseen (cut ▸ reached) fromBound toBound adjacent

/-- When the bounded search returns, its labels really are the closed source side of a residual cut. -/
theorem Network.saturate_closed {net : Network} (square : net.Square) {source sink : Nat}
    (sourceBound : source < net.size) {result : Result} (success : net.saturate source sink = some result) :
    result.cut.reached source = true ∧ result.cut.reached sink = false ∧
      ∀ {i j}, result.cut.reached i = true → 0 < result.residual.capacity i j → result.cut.reached j = true :=
  saturateFrom_closed square sourceBound success

structure Conserved (before after : Network) (source sink : Nat) : Prop where
  size : after.size = before.size
  pairs : ∀ i j, after.capacity i j + after.capacity j i = before.capacity i j + before.capacity j i
  rows : ∀ i, i ≠ source → i ≠ sink → after.rowTotal i = before.rowTotal i

theorem Conserved.trans {before between after : Network} {source sink : Nat}
    (a : Conserved before between source sink) (b : Conserved between after source sink) :
    Conserved before after source sink :=
  ⟨b.size.trans a.size,fun i j => (b.pairs i j).trans (a.pairs i j),
    fun i noSource noSink => (b.rows i noSource noSink).trans (a.rows i noSource noSink)⟩

private theorem saturateFrom_conserved {net : Network} {source sink : Nat} (fuel round : Nat)
    (square : net.Square) (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    {result : Result} (success : saturateFrom source sink fuel round net = some result) :
    Conserved net result.residual source sink := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    unfold saturateFrom at success
    dsimp only at success
    split at success
    · change some (Result.mk net (net.search source sink) round) = some result at success
      obtain rfl := Option.some.inj success
      exact ⟨rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩
    · rename_i notOver
      have reached : (net.search source sink).reached sink = true := by simpa using notOver
      split at success
      · contradiction
      · rename_i path found
        obtain ⟨typed,read,walk⟩ := net.search_path_witness fromBound toBound reached
        obtain ⟨paths,other,good⟩ := net.search_augmenting_path fromBound toBound distinct reached
        have exactArcs := Option.some.inj (found.symm.trans read)
        have same := Option.some.inj (other.symm.trans found)
        subst paths
        let step := net.bottleneck path
        let next := net.augment step path
        have carry : Conserved net next source sink := by
          have fits := (net.bottleneck_exact path good.nonempty step).mp (Nat.le_refl _)
          refine ⟨net.size_augment _ _,net.augment_pair square step good fits,fun i noSource noSink => ?_⟩
          have internal : ((net.augment step (typed.map rawArc)).rowTotal i : Int) = net.rowTotal i := by
            have row := Network.augment_row walk rfl square step
              (fun arc used => fits (rawArc arc) (exactArcs.symm ▸ List.mem_map_of_mem used)) i
            simpa [noSource,noSink] using row
          change (net.augment step path).rowTotal i = net.rowTotal i
          rw [exactArcs]
          exact Int.ofNat.inj internal
        split at success
        · contradiction
        · have rest := ih _ (net := next) (Network.square_augment square step path)
            (carry.size.symm ▸ fromBound) (carry.size.symm ▸ toBound) success
          exact carry.trans rest

/-- A successful series of augmentations preserves pair capacities and internal row totals. -/
theorem Network.saturate_conserved {net : Network} (square : net.Square) {source sink : Nat}
    (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    {result : Result} (success : net.saturate source sink = some result) :
    Conserved net result.residual source sink :=
  saturateFrom_conserved _ _ square fromBound toBound distinct success

private theorem saturateFrom_source_drop {net : Network} {source sink : Nat} (fuel round : Nat)
    (square : net.Square) (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    {result : Result} (found : saturateFrom source sink fuel round net = some result) :
    result.residual.rowTotal source + result.augmentations ≤ net.rowTotal source + round := by
  induction fuel generalizing net round with
  | zero => contradiction
  | succ fuel ih =>
    cases reached : (net.search source sink).reached sink with
    | false =>
      simp only [saturateFrom,reached,Bool.not_false,if_true] at found
      obtain rfl := Option.some.inj found
      exact Nat.le_refl _
    | true =>
      obtain ⟨arcs,chosen,walk⟩ := net.search_path_witness fromBound toBound reached
      obtain ⟨path,accepted,good⟩ := net.search_augmenting_path fromBound toBound distinct reached
      obtain rfl := Option.some.inj (accepted.symm.trans chosen)
      let amount := net.bottleneck (arcs.map rawArc)
      let next := net.augment amount (arcs.map rawArc)
      have positive : 0 < amount := good.bottleneck_pos
      have fits (arc : FiniteReachability.Arc net.size) (used : arc ∈ arcs) :
          amount ≤ net.capacity arc.1.val arc.2.val :=
        (net.bottleneck_exact _ good.nonempty amount).mp (Nat.le_refl _) (rawArc arc) (List.mem_map_of_mem used)
      have decreases : (next.rowTotal source : Int) = (net.rowTotal source : Int) - amount := by
        simpa [distinct] using Network.augment_row walk rfl square amount fits source
      have recurses : saturateFrom source sink fuel (round+1) next = some result := by
        simpa only [saturateFrom,reached,Bool.not_true,Bool.false_eq_true,if_false,chosen,
          beq_iff_eq,if_neg (Nat.ne_of_gt positive),next,amount] using found
      have size : next.size = net.size := net.size_augment _ _
      have rest := ih (round+1) (Network.square_augment square _ _)
        (size.symm ▸ fromBound) (size.symm ▸ toBound) recurses
      change result.residual.rowTotal source + result.augmentations ≤ next.rowTotal source + (round+1) at rest
      omega

/-- Every counted augmentation consumes at least one unit of the remaining source capacity. -/
theorem Network.saturate_source_drop {net : Network} (square : net.Square) {source sink : Nat}
    (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    {result : Result} (found : net.saturate source sink = some result) :
    result.residual.rowTotal source + result.augmentations ≤ net.rowTotal source := by
  simpa only [Nat.add_zero] using saturateFrom_source_drop _ 0 square fromBound toBound distinct found

/-- Each attempt is one residual search followed by an augmentation if the sink is found. -/
def Network.saturateBudget (net : Network) (source sink attempts : Nat) : Option Result :=
  saturateFrom source sink (min attempts (net.size^3+1)) 0 net

theorem Network.saturateBudget_rounds {net : Network} {source sink attempts : Nat} {result : Result}
    (found : net.saturateBudget source sink attempts = some result) :
    result.augmentations < attempts ∧ result.augmentations ≤ net.size^3 := by
  have used := saturateFrom_rounds _ 0 net found
  exact ⟨Nat.lt_of_lt_of_le (by simpa using used) (Nat.min_le_left ..),
    Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (by simpa using used) (Nat.min_le_right ..))⟩

theorem Network.saturateBudget_none {net : Network} {source sink attempts : Nat}
    (sourceBound : source < net.size) (sinkBound : sink < net.size) (distinct : source ≠ sink) :
    net.saturateBudget source sink attempts = none ↔ Exhausted source sink (min attempts (net.size^3+1)) net :=
  saturateFrom_none _ 0 sourceBound sinkBound distinct

theorem Network.saturateBudget_closed {net : Network} (square : net.Square) {source sink attempts : Nat}
    (sourceBound : source < net.size) {result : Result}
    (found : net.saturateBudget source sink attempts = some result) :
    result.cut.reached source = true ∧ result.cut.reached sink = false ∧
      ∀ {i j}, result.cut.reached i = true → 0 < result.residual.capacity i j → result.cut.reached j = true :=
  saturateFrom_closed square sourceBound found

theorem Network.saturateBudget_conserved {net : Network} (square : net.Square) {source sink attempts : Nat}
    (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink) {result : Result}
    (found : net.saturateBudget source sink attempts = some result) :
    Conserved net result.residual source sink :=
  saturateFrom_conserved _ _ square fromBound toBound distinct found


private def sumOn (xs : List Nat) (f : Nat → Nat) : Nat := (xs.map f).sum

private theorem sumOn_add (xs : List Nat) (f g : Nat → Nat) :
    sumOn xs (fun i => f i+g i) = sumOn xs f + sumOn xs g := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simp only [sumOn,List.map_cons,List.sum_cons] at ih ⊢; omega

private theorem sumOn_zero (xs : List Nat) : sumOn xs (fun _ => 0) = 0 := by
  induction xs with
  | nil => rfl
  | cons i rest ih => simpa [sumOn] using ih

private theorem sumOn_split (xs : List Nat) (keep : Nat → Bool) (f : Nat → Nat) :
    sumOn xs f = sumOn (xs.filter keep) f + sumOn (xs.filter (fun i => !keep i)) f := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases h : keep i <;> simp only [sumOn,List.filter_cons,h,Bool.not_false,Bool.not_true,if_true,
      if_false,Bool.false_eq_true,List.map_cons,List.sum_cons] at ih ⊢ <;> omega

private theorem sumOn_swap (xs ys : List Nat) (f : Nat → Nat → Nat) :
    sumOn xs (fun i => sumOn ys (f i)) = sumOn ys (fun j => sumOn xs (fun i => f i j)) := by
  induction xs with
  | nil => exact (sumOn_zero ys).symm
  | cons i rest ih =>
    change sumOn ys (f i) + sumOn rest (fun i => sumOn ys (f i)) =
      sumOn ys (fun j => f i j + sumOn rest (fun i => f i j))
    rw [ih,sumOn_add]

private theorem sumOn_grid_add (xs ys : List Nat) (f g : Nat → Nat → Nat) :
    sumOn xs (fun i => sumOn ys (fun j => f i j + g i j)) =
    sumOn xs (fun i => sumOn ys (f i)) + sumOn xs (fun i => sumOn ys (g i)) := by
  simp only [sumOn_add]

/-- The original capacity across the proposed source side. -/
def Network.cutCost (net : Network) (keep : Nat → Bool) : Nat :=
  let vertices := List.range net.size
  sumOn (vertices.filter keep) (fun i => sumOn (vertices.filter (fun j => !keep j)) (net.capacity i))

theorem Network.cutCost_mono {small large : Network} (size : small.size = large.size) (side : Nat → Bool)
    (le : ∀ i j, side i = true → side j = false → small.capacity i j ≤ large.capacity i j) :
    small.cutCost side ≤ large.cutCost side := by
  have sumLe (xs : List Nat) (f g : Nat → Nat) (point : ∀ x ∈ xs, f x ≤ g x) : sumOn xs f ≤ sumOn xs g := by
    induction xs with
    | nil => simp [sumOn]
    | cons x rest ih =>
      have tail := ih (fun j used => point j (List.mem_cons_of_mem _ used))
      exact Nat.add_le_add (point x List.mem_cons_self) tail
  unfold Network.cutCost
  rw [size]
  apply sumLe
  intro i inside
  apply sumLe
  intro j outside
  exact le i j (List.mem_filter.mp inside).2 (by simpa using (List.mem_filter.mp outside).2)

theorem Network.cutCost_zero {net : Network} {keep : Nat → Bool}
    (closed : ∀ i j, keep i = true → keep j = false → net.capacity i j = 0) : net.cutCost keep = 0 := by
  unfold Network.cutCost
  dsimp only
  have rows (i : Nat) (present : i ∈ (List.range net.size).filter keep) :
      sumOn ((List.range net.size).filter (fun j => !keep j)) (net.capacity i) = 0 := by
    rw [show sumOn ((List.range net.size).filter (fun j => !keep j)) (net.capacity i) =
        sumOn ((List.range net.size).filter (fun j => !keep j)) (fun _ => 0) from by
      unfold sumOn
      congr 1
      apply List.map_congr_left
      intro j inside
      exact closed i j (List.mem_filter.mp present).2 (by simpa using (List.mem_filter.mp inside).2)]
    apply sumOn_zero
  change (List.map (fun i => sumOn ((List.range net.size).filter (fun j => !keep j)) (net.capacity i))
    ((List.range net.size).filter keep)).sum = 0
  rw [List.map_congr_left rows]
  apply sumOn_zero

private theorem Conserved.cut_row_balance {net residual : Network} {source sink : Nat}
    (step : Conserved net residual source sink) (keep : Nat → Bool) :
    let left := (List.range net.size).filter keep
    net.cutCost keep + sumOn left residual.rowTotal =
      residual.cutCost keep + sumOn left net.rowTotal := by
  let vertices := List.range net.size
  let left := vertices.filter keep
  let right := vertices.filter (fun i => !keep i)
  let inside (net : Network) := sumOn left (fun i => sumOn left (net.capacity i))
  let across (net : Network) := sumOn left (fun i => sumOn right (net.capacity i))
  have sameInside : inside net = inside residual := by
    have symmetric (c : Network) :
        sumOn left (fun i => sumOn left (fun j => c.capacity i j + c.capacity j i)) = inside c + inside c := by
      rw [sumOn_grid_add,sumOn_swap left left (fun i j => c.capacity j i)]
    have same := congrArg (fun f : Nat → Nat → Nat => sumOn left (fun i => sumOn left (f i)))
      (funext fun i => funext fun j => step.pairs i j)
    dsimp only at same
    rw [symmetric residual,symmetric net] at same
    omega
  have rowPartition (c : Network) (size : c.size = net.size) :
      sumOn left c.rowTotal = inside c + across c := by
    unfold inside across
    rw [← sumOn_add]
    unfold sumOn
    congr 1
    apply List.map_congr_left
    intro i _
    unfold Network.rowTotal
    rw [size]
    exact sumOn_split vertices keep (c.capacity i)
  have terminal : residual.cutCost keep = across residual := by simp [Network.cutCost,across,left,right,vertices,step.size]
  change across net + sumOn left residual.rowTotal = residual.cutCost keep + sumOn left net.rowTotal
  rw [rowPartition residual step.size,rowPartition net rfl,sameInside,terminal]
  omega

/-- Across any source-side cut the decrease in forward residual capacity equals the decrease at
    the source. Internal arcs cancel in pairs, including arcs in both directions. -/
theorem Conserved.cut_balance {net residual : Network} {source sink : Nat}
    (step : Conserved net residual source sink) (sourceBound : source < net.size) {keep : Nat → Bool}
    (atSource : keep source = true) (atSink : keep sink = false) :
    net.cutCost keep + residual.rowTotal source = residual.cutCost keep + net.rowTotal source := by
  let left := (List.range net.size).filter keep
  have present : source ∈ left := List.mem_filter.mpr ⟨List.mem_range.mpr sourceBound,atSource⟩
  have excluded : sink ∉ left := by
    intro used
    have hit := (List.mem_filter.mp used).2
    simp [atSink] at hit
  have changes : sumOn left residual.rowTotal + net.rowTotal source =
      sumOn left net.rowTotal + residual.rowTotal source := by
    apply sum_change left net.rowTotal residual.rowTotal
      (List.nodup_range.filter keep) present
    intro i used other
    exact step.rows i other (fun hit => excluded (hit ▸ used))
  have balance := step.cut_row_balance keep
  change net.cutCost keep + sumOn left residual.rowTotal = residual.cutCost keep + sumOn left net.rowTotal at balance
  omega

private theorem Conserved.total_rows {before after : Network} {source sink : Nat}
    (step : Conserved before after source sink) :
    sumOn (List.range before.size) after.rowTotal = sumOn (List.range before.size) before.rowTotal := by
  let xs := List.range before.size
  have pairs := congrArg (fun f : Nat → Nat → Nat => sumOn xs (fun i => sumOn xs (f i)))
    (funext fun i => funext fun j => step.pairs i j)
  dsimp only at pairs
  rw [sumOn_grid_add,sumOn_grid_add,sumOn_swap xs xs (fun i j => after.capacity j i),
    sumOn_swap xs xs (fun i j => before.capacity j i)] at pairs
  change sumOn xs (fun i => sumOn xs (after.capacity i)) + sumOn xs (fun i => sumOn xs (after.capacity i)) =
    sumOn xs before.rowTotal+sumOn xs before.rowTotal at pairs
  have row : after.rowTotal = fun i => sumOn xs (after.capacity i) := by
    funext i
    simp [Network.rowTotal,step.size,sumOn,xs]
  rw [← row] at pairs
  change sumOn xs after.rowTotal = sumOn xs before.rowTotal
  omega

private theorem Conserved.sink_balance {before after : Network} {source sink : Nat}
    (step : Conserved before after source sink) (hs : source < before.size) (ht : sink < before.size)
    (distinct : source ≠ sink) :
    after.rowTotal source + after.rowTotal sink = before.rowTotal source + before.rowTotal sink := by
  let xs := List.range before.size
  let mixed := fun i => if i = source then before.rowTotal i else after.rowTotal i
  have onlySource := sum_change xs after.rowTotal mixed List.nodup_range (List.mem_range.mpr hs)
    (fun i _ other => if_neg other)
  have onlySink := sum_change xs before.rowTotal mixed List.nodup_range (List.mem_range.mpr ht)
    (fun i _ other => by
      by_cases src : i = source
      · simp [mixed,src]
      · simp [mixed,src,step.rows i src other])
  simp only [mixed,if_pos rfl] at onlySource
  simp only [mixed,if_neg (Ne.symm distinct)] at onlySink
  have totals := step.total_rows
  change sumOn xs after.rowTotal = sumOn xs before.rowTotal at totals
  change sumOn xs mixed + after.rowTotal source = sumOn xs after.rowTotal + before.rowTotal source at onlySource
  change sumOn xs mixed + before.rowTotal sink = sumOn xs before.rowTotal + after.rowTotal sink at onlySink
  omega

/-- With the same pair sums, preserving the source row and the internal rows also preserves the sink row. -/
theorem Conserved.rows_of_source {before after : Network} {source sink : Nat}
    (step : Conserved before after source sink) (sinkBound : sink < before.size)
    (sourceRow : after.rowTotal source = before.rowTotal source) (i : Nat) :
    after.rowTotal i = before.rowTotal i := by
  by_cases atSink : i = sink
  · subst i
    let xs := List.range before.size
    have difference := sum_change xs before.rowTotal after.rowTotal List.nodup_range (List.mem_range.mpr sinkBound)
      (fun j _ ne => by
        by_cases same : j = source
        · exact same.symm ▸ sourceRow
        · exact step.rows j same ne)
    change sumOn xs after.rowTotal + before.rowTotal sink = sumOn xs before.rowTotal + after.rowTotal sink at difference
    have same : sumOn xs after.rowTotal = sumOn xs before.rowTotal := step.total_rows
    omega
  · by_cases atSource : i = source
    · exact atSource.symm ▸ sourceRow
    · exact step.rows i atSource atSink

/-- For an arbitrary cut, the forward difference is the net flow across that cut. -/
theorem Conserved.cut_shift {before after : Network} {source sink value : Nat}
    (step : Conserved before after source sink) (hs : source < before.size) (ht : sink < before.size)
    (distinct : source ≠ sink) (sourceRow : before.rowTotal source = after.rowTotal source+value)
    (side : Nat → Bool) :
    before.cutCost side + (if side sink then value else 0) =
      after.cutCost side + (if side source then value else 0) := by
  have sumTerminal := step.sink_balance hs ht distinct
  have sinkRow : after.rowTotal sink = before.rowTotal sink+value := by omega
  have sumShift (xs : List Nat) (once : xs.Nodup) :
      sumOn xs before.rowTotal + (if sink ∈ xs then value else 0) =
        sumOn xs after.rowTotal + (if source ∈ xs then value else 0) := by
    induction xs with
    | nil => simp [sumOn]
    | cons i rest ih =>
      obtain ⟨fresh,unique⟩ := List.nodup_cons.mp once
      have restShift := ih unique
      by_cases src : i = source
      · subst i
        simp [sumOn,Ne.symm distinct,sourceRow,fresh] at restShift ⊢
        omega
      · by_cases dst : i = sink
        · subst i
          simp [sumOn,Ne.symm src,sinkRow,fresh] at restShift ⊢
          omega
        · simpa [sumOn,Ne.symm src,Ne.symm dst,step.rows i src dst,Nat.add_assoc] using
            congrArg (before.rowTotal i + ·) restShift
  let left := (List.range before.size).filter side
  have rows := sumShift left (List.nodup_range.filter side)
  have member (i : Nat) (hi : i < before.size) : i ∈ left ↔ side i = true := by
    simp [left,hi]
  simp only [member sink ht,member source hs] at rows
  have cross := step.cut_row_balance side
  change before.cutCost side + sumOn left after.rowTotal = after.cutCost side + sumOn left before.rowTotal at cross
  omega

theorem Network.cutCost_add_capacity {base delta joined : Network} (left : joined.size = base.size)
    (right : delta.size = base.size) (capacity : ∀ i j, joined.capacity i j = base.capacity i j + delta.capacity i j)
    (side : Nat → Bool) : joined.cutCost side = base.cutCost side+delta.cutCost side := by
  unfold Network.cutCost
  rw [left,right,show joined.capacity = (fun i j => base.capacity i j+delta.capacity i j) from funext fun i => funext (capacity i)]
  exact sumOn_grid_add ..

/-- The source side returned by saturation is a minimum cut of the starting network. -/
theorem Network.saturate_minCut {net : Network} (square : net.Square) {source sink : Nat}
    (sourceBound : source < net.size) (sinkBound : sink < net.size) (distinct : source ≠ sink)
    {result : Result} (found : net.saturate source sink = some result) :
    result.cut.reached source = true ∧ result.cut.reached sink = false ∧
    ∀ (keep : Nat → Bool), keep source = true → keep sink = false →
      net.cutCost result.cut.reached ≤ net.cutCost keep := by
  have step := net.saturate_conserved square sourceBound sinkBound distinct found
  obtain ⟨start,stop,closed⟩ := net.saturate_closed square sourceBound found
  have nonpositive := Network.cutCost_zero (net := result.residual) (keep := result.cut.reached) (fun i j left right => by
    by_cases h : 0 < result.residual.capacity i j
    · have hit := closed left h
      simp [right] at hit
    · omega)
  have minimum := step.cut_balance sourceBound start stop
  rw [nonpositive,Nat.zero_add] at minimum
  refine ⟨start,stop,fun keep atSource atSink => ?_⟩
  have compare := step.cut_balance sourceBound atSource atSink
  omega


structure WeightedArc where
  tail : Nat
  head : Nat
  capacity : Nat
  deriving Repr, DecidableEq

def WeightedArc.crossing (arc : WeightedArc) (keep : Nat → Bool) : Nat :=
  if keep arc.tail && !keep arc.head then arc.capacity else 0

def WeightedArc.bounded (n : Nat) (arc : WeightedArc) : Prop := arc.tail < n ∧ arc.head < n

private def Network.addArc (net : Network) (arc : WeightedArc) : Network :=
  net.write arc.tail arc.head (net.capacity arc.tail arc.head + arc.capacity)

private theorem Network.addArc_size (net : Network) (arc : WeightedArc) :
    (net.addArc arc).size = net.size := Network.size_write ..

private theorem sumOn_point (xs : List Nat) (unique : xs.Nodup) (index value : Nat) :
    sumOn xs (fun i => if i = index then value else 0) = if index ∈ xs then value else 0 := by
  induction xs with
  | nil => simp [sumOn]
  | cons i rest ih =>
    obtain ⟨fresh,restUnique⟩ := List.nodup_cons.mp unique
    have restSum := ih restUnique
    unfold sumOn at restSum
    by_cases same : i = index
    · subst i
      simp [sumOn,restSum,fresh]
    · simp [sumOn,restSum,same,Ne.symm same]

private theorem Network.cutCost_addArc (net : Network) (square : net.Square)
    (arc : WeightedArc) (inside : arc.bounded net.size) (keep : Nat → Bool) :
    (net.addArc arc).cutCost keep = net.cutCost keep + arc.crossing keep := by
  let left := (List.range net.size).filter keep
  let right := (List.range net.size).filter (fun j => !keep j)
  let patch (i j : Nat) := if i = arc.tail then if j = arc.head then arc.capacity else 0 else 0
  have entry : (net.addArc arc).capacity = fun i j => net.capacity i j + patch i j := by
    funext i j
    rw [Network.addArc,Network.write_capacity square (arc.tail,arc.head) inside _ (i,j)]
    by_cases a : i = arc.tail <;> by_cases b : j = arc.head <;>
      simp [patch,a,b,Ne.symm,Prod.mk.injEq]
  have patchSum : sumOn left (fun i => sumOn right (patch i)) = arc.crossing keep := by
    have independent (i : Nat) : sumOn right (patch i) =
        if i = arc.tail then (if arc.head ∈ right then arc.capacity else 0) else 0 := by
      unfold patch
      split
      · exact sumOn_point right (List.nodup_range.filter _) ..
      · exact sumOn_zero right
    simp only [independent]
    rw [sumOn_point left (List.nodup_range.filter _)]
    simp only [left,right,List.mem_filter,List.mem_range,inside.1,inside.2,true_and,WeightedArc.crossing]
    cases keep arc.tail <;> cases keep arc.head <;> rfl
  unfold Network.cutCost
  dsimp only
  rw [Network.addArc_size,entry,sumOn_grid_add,patchSum]

/-- Reference residual backend for a list of bounded arcs, summing parallel capacities. -/
def Network.ofArcs (n : Nat) (arcs : List WeightedArc) : Network :=
  arcs.foldr (fun arc net => net.addArc arc) (Network.ofFn n (fun _ _ => 0))

theorem Network.size_ofArcs (n : Nat) (arcs : List WeightedArc) : (ofArcs n arcs).size = n := by
  induction arcs with
  | nil => exact Network.size_ofFn n (fun _ _ => 0)
  | cons arc rest ih => exact (Network.addArc_size _ _).trans ih

theorem Network.square_ofArcs (n : Nat) (arcs : List WeightedArc) : (ofArcs n arcs).Square := by
  induction arcs with
  | nil => exact @Network.square_ofFn n (fun _ _ => 0)
  | cons arc rest ih => exact Network.square_write ih _ _ _

theorem Network.cutCost_ofArcs (n : Nat) (arcs : List WeightedArc)
    (inside : ∀ arc ∈ arcs, arc.bounded n) (keep : Nat → Bool) :
    (ofArcs n arcs).cutCost keep = (arcs.map (fun arc => arc.crossing keep)).sum := by
  induction arcs with
  | nil =>
    apply Network.cutCost_zero
    intro i j _ _
    by_cases a : i < n <;> by_cases b : j < n <;>
      simp [ofArcs,Network.ofFn,Network.capacity,getElem?_def,a,b]
  | cons arc rest ih =>
    have head := inside arc List.mem_cons_self
    have tail := ih (fun e used => inside e (List.mem_cons_of_mem _ used))
    change ((ofArcs n rest).addArc arc).cutCost keep = arc.crossing keep + _
    rw [Network.cutCost_addArc _ (@square_ofArcs n rest) _ ((size_ofArcs _ _).symm ▸ head),tail,Nat.add_comm]
    rfl


private def Network.pairActive (net : Network) (i j : Nat) : Bool :=
  decide (0 < net.capacity i j + net.capacity j i)

/-- Fixed adjacency order including every pair that can become residual during augmentation. -/
structure Neighbors (original : Network) where
  vertices : Nat → List Nat
  exact : ∀ i, i < original.size → vertices i =
    (((List.finRange original.size).filter (fun j => original.pairActive i j.val)).map Fin.val)

def Network.prepareNeighbors (original : Network) : Neighbors original :=
  let rows := Vector.ofFn (n := original.size) fun i =>
    ((List.finRange original.size).filter (fun j => original.pairActive i.val j.val)).map Fin.val
  ⟨fun i => if h : i < original.size then rows.get ⟨i,h⟩ else [],fun i h => by simp [rows,h,Vector.get]⟩

private def checkedNeighbors (n : Nat) (raw : List Nat) : List (Fin n) :=
  raw.filterMap (fun i => if h : i < n then some ⟨i,h⟩ else none)

private theorem checkedNeighbors_exact (vertices : List (Fin n)) :
    checkedNeighbors n (vertices.map Fin.val) = vertices := by
  induction vertices with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons,checkedNeighbors,List.filterMap_cons,dif_pos i.isLt]
    exact congrArg (i :: ·) ih

/-- Search ordered neighbor lists with a supplied capacity reader. -/
def searchWithCapacity (n : Nat) (capacity : Nat → Nat → Nat) (source sink : Nat)
    (vertices : Nat → List Nat) : Search :=
  ⟨n,if bounded : source < n then
    FiniteReachability.searchNeighbors (fun u v => decide (0 < capacity u.val v.val)) ⟨source,bounded⟩ sink
      (fun i => checkedNeighbors n (vertices i.val))
  else Vector.replicate n none⟩

theorem searchWithCapacity_congr (n : Nat) {a b : Nat → Nat → Nat} (source sink : Nat)
    (vertices : Nat → List Nat) (same : ∀ i j, i < n → j < n → a i j = b i j) :
    searchWithCapacity n a source sink vertices = searchWithCapacity n b source sink vertices := by
  have graphs : (fun (i j : Fin n) => decide (0 < a i.val j.val)) =
      (fun (i j : Fin n) => decide (0 < b i.val j.val)) := by
    funext i j
    rw [same i.val j.val i.isLt j.isLt]
  unfold searchWithCapacity
  rw [graphs]

private def Network.searchWith (net : Network) (source sink : Nat) (vertices : Nat → List Nat) : Search :=
  searchWithCapacity net.size net.capacity source sink vertices


/-- Ordered neighbors may come from a larger graph containing every positive residual arc. -/
theorem Network.searchWith_supported {original net : Network} (index : Neighbors original)
    (same : net.size = original.size)
    (support : ∀ i j, i < net.size → j < net.size → 0 < net.capacity i j →
      0 < original.capacity i j + original.capacity j i)
    (source sink : Nat) : searchWithCapacity net.size net.capacity source sink index.vertices = net.search source sink := by
  unfold searchWithCapacity Network.search
  split
  · apply congrArg (Search.mk net.size)
    apply FiniteReachability.searchNeighbors_exact (neighbors := fun i j => original.pairActive i.val j.val)
    · intro i
      rw [index.exact i.val (same ▸ i.isLt)]
      have len : (List.finRange original.size).map Fin.val = (List.finRange net.size).map Fin.val := by rw [same]
      have indices : (((List.finRange original.size).filter (fun j => original.pairActive i.val j.val)).map Fin.val) =
          ((List.finRange net.size).filter (fun j => original.pairActive i.val j.val)).map Fin.val := by
        have raw (n : Nat) : ((List.finRange n).filter (fun j => original.pairActive i.val j.val)).map Fin.val =
            ((List.finRange n).map Fin.val).filter (original.pairActive i.val) := by
          rw [List.filter_map]
          rfl
        rw [raw,raw,len]
      rw [indices]
      exact checkedNeighbors_exact _
    · intro i j on
      exact decide_eq_true (support i.val j.val i.isLt j.isLt (of_decide_eq_true on))
  · rfl

theorem Network.searchWith_exact {original net : Network} (index : Neighbors original)
    (same : net.size = original.size)
    (pairs : ∀ i j, net.capacity i j+net.capacity j i = original.capacity i j+original.capacity j i)
    (source sink : Nat) : net.searchWith source sink index.vertices = net.search source sink := by
  apply Network.searchWith_supported index same (source := source) (sink := sink)
  intro i j _ _ positive
  have pair := pairs i j
  omega

private def saturateWith (vertices : Nat → List Nat) (source sink : Nat) : Nat → Nat → Network → Option Result
  | 0, _, _ => none
  | fuel+1, round, net =>
    let search := net.searchWith source sink vertices
    if !search.reached sink then some ⟨net,search,round⟩ else
      match search.path source sink with
      | none => none
      | some path =>
        let amount := net.bottleneck path
        if amount == 0 then none
        else saturateWith vertices source sink fuel (round+1) (net.augment amount path)

private theorem saturateWith_exact {original : Network} (index : Neighbors original) {source sink : Nat}
    (distinct : source ≠ sink) (fuel round : Nat) (net : Network) (square : net.Square)
    (sameSize : net.size = original.size) (fromBound : source < net.size) (toBound : sink < net.size)
    (pairs : ∀ i j, net.capacity i j+net.capacity j i = original.capacity i j+original.capacity j i) :
    saturateWith index.vertices source sink fuel round net = saturateFrom source sink fuel round net := by
  induction fuel generalizing round net with
  | zero => rfl
  | succ fuel ih =>
    rw [saturateWith,saturateFrom]
    dsimp only
    rw [Network.searchWith_exact (net := net) index sameSize pairs]
    split
    · rfl
    · rename_i notOver
      have reached : (net.search source sink).reached sink = true := by simpa using notOver
      split
      · rfl
      · rename_i path found
        split
        · rfl
        · obtain ⟨other,walk,good⟩ := net.search_augmenting_path fromBound toBound distinct reached
          have same := Option.some.inj (walk.symm.trans found)
          subst other
          let amount := net.bottleneck path
          have fits := (net.bottleneck_exact path good.nonempty amount).mp (Nat.le_refl _)
          have size := net.size_augment amount path
          apply ih (round+1) (net.augment amount path) (Network.square_augment square _ _) (size.trans sameSize)
            (size.symm ▸ fromBound) (size.symm ▸ toBound)
          intro i j
          exact (net.augment_pair square amount good fits i j).trans (pairs i j)

/-- Reuse the same sorted neighbor lists in every residual search. -/
def Network.saturateNeighbors (net : Network) (source sink : Nat) (index : Neighbors net) : Option Result :=
  saturateWith index.vertices source sink (net.size^3+1) 0 net

theorem Network.saturateNeighbors_exact (net : Network) (square : net.Square) {source sink : Nat}
    (fromBound : source < net.size) (toBound : sink < net.size) (distinct : source ≠ sink)
    (index : Neighbors net) : net.saturateNeighbors source sink index = net.saturate source sink :=
  saturateWith_exact index distinct _ _ net square rfl fromBound toBound (fun _ _ => rfl)


private theorem Network.addArc_capacity_ref (net : Network) (square : net.Square)
    (arc : WeightedArc) (bounded : arc.bounded net.size) (i j : Nat) :
    (net.addArc arc).capacity i j = net.capacity i j +
      (if arc.tail = i ∧ arc.head = j then arc.capacity else 0) := by
  rw [Network.addArc,Network.write_capacity square (arc.tail,arc.head) bounded _ (i,j)]
  simp only [Prod.mk.injEq]
  split <;> simp_all

/-- Parallel arcs contribute additively to the dense reference. -/
theorem Network.capacity_ofArcs_cons (n : Nat) (a : WeightedArc) (rest : List WeightedArc)
    (inside : a.bounded n) (i j : Nat) :
    (Network.ofArcs n (a::rest)).capacity i j = (Network.ofArcs n rest).capacity i j +
      (if a.tail = i ∧ a.head = j then a.capacity else 0) :=
  Network.addArc_capacity_ref _ (@Network.square_ofArcs n rest) a ((Network.size_ofArcs n rest).symm ▸ inside) i j

/-- A directed pair has positive capacity exactly when it has a positive occurrence. -/
theorem Network.capacity_ofArcs_positive (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (i j : Nat) :
    0 < (Network.ofArcs n arcs).capacity i j ↔ ∃ a ∈ arcs, a.tail = i ∧ a.head = j ∧ 0 < a.capacity := by
  induction arcs with
  | nil =>
    by_cases a : i < n <;> by_cases b : j < n <;>
      simp [Network.ofArcs,Network.ofFn,Network.capacity,getElem?_def,a,b]
  | cons a rest ih =>
    have localBound : a.bounded (Network.ofArcs n rest).size :=
      (Network.size_ofArcs n rest).symm ▸ bounded a List.mem_cons_self
    change 0 < ((Network.ofArcs n rest).addArc a).capacity i j ↔ _
    rw [Network.addArc_capacity_ref _ (@Network.square_ofArcs n rest) a localBound]
    have exactNext := ih (fun e used => bounded e (List.mem_cons_of_mem _ used))
    have combined : 0 < (Network.ofArcs n rest).capacity i j +
        (if a.tail = i ∧ a.head = j then a.capacity else 0) ↔
        0 < (Network.ofArcs n rest).capacity i j ∨ (a.tail = i ∧ a.head = j ∧ 0 < a.capacity) := by
      by_cases h : a.tail = i ∧ a.head = j
      · simp [h]; omega
      · simp [h,← and_assoc]
    rw [combined,exactNext]
    constructor
    · rintro (⟨e,used,he⟩ | live)
      · exact ⟨e,List.mem_cons_of_mem _ used,he⟩
      · exact ⟨a,List.mem_cons_self,live⟩
    · rintro ⟨e,used,live⟩
      rcases List.mem_cons.mp used with rfl | later
      · exact .inr live
      · exact .inl ⟨e,later,live⟩

theorem Network.pairActive_ofArcs (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (i j : Nat) :
    (ofArcs n arcs).pairActive i j = true ↔
      ∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity := by
  unfold Network.pairActive
  rw [decide_eq_true_eq]
  have sums : 0 < (ofArcs n arcs).capacity i j + (ofArcs n arcs).capacity j i ↔
      0 < (ofArcs n arcs).capacity i j ∨ 0 < (ofArcs n arcs).capacity j i := by omega
  rw [sums,Network.capacity_ofArcs_positive n arcs bounded,Network.capacity_ofArcs_positive n arcs bounded]
  constructor
  · rintro (⟨a,ha,tail,head,pos⟩ | ⟨a,ha,tail,head,pos⟩)
    · exact ⟨a,ha,.inl ⟨tail,head⟩,pos⟩
    · exact ⟨a,ha,.inr ⟨tail,head⟩,pos⟩
  · rintro ⟨a,ha,⟨tail,head⟩ | ⟨tail,head⟩,pos⟩
    · exact .inl ⟨a,ha,tail,head,pos⟩
    · exact .inr ⟨a,ha,tail,head,pos⟩

private def collapseNeighbors : List Nat → List Nat
  | a::b::rest => if a = b then collapseNeighbors (b::rest) else a :: collapseNeighbors (b::rest)
  | xs => xs

private theorem collapseNeighbors_mem (xs : List Nat) (x : Nat) :
    x ∈ collapseNeighbors xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    cases tail with
    | nil => rfl
    | cons b rest =>
      by_cases same : a = b
      · subst a
        rw [collapseNeighbors,if_pos rfl,ih]
        simp [or_assoc]
      · rw [collapseNeighbors,if_neg same,List.mem_cons,List.mem_cons,ih]

private theorem collapseNeighbors_sorted (xs : List Nat) (sorted : xs.Pairwise (· ≤ ·)) :
    (collapseNeighbors xs).Pairwise (· < ·) := by
  induction xs with
  | nil => exact .nil
  | cons a tail ih =>
    cases tail with
    | nil => simp [collapseNeighbors]
    | cons b rest =>
      obtain ⟨small,ordered⟩ := List.pairwise_cons.mp sorted
      by_cases same : a = b
      · rw [collapseNeighbors,if_pos same]
        exact ih ordered
      · rw [collapseNeighbors,if_neg same]
        refine List.pairwise_cons.mpr ⟨fun x used => ?_,ih ordered⟩
        have first := small b List.mem_cons_self
        have used := (collapseNeighbors_mem _ _).mp used
        have second : b ≤ x := by
          rcases List.mem_cons.mp used with rfl | next
          · exact Nat.le_refl _
          · exact (List.pairwise_cons.mp ordered).1 x next
        omega

private def sortNeighbors (xs : List Nat) : List Nat :=
  collapseNeighbors (xs.mergeSort (fun a b => decide (a ≤ b)))

private theorem sortNeighbors_mem (xs : List Nat) (i : Nat) : i ∈ sortNeighbors xs ↔ i ∈ xs :=
  (collapseNeighbors_mem _ _).trans List.mem_mergeSort

private theorem sortNeighbors_sorted (xs : List Nat) : (sortNeighbors xs).Pairwise (· < ·) := by
  apply collapseNeighbors_sorted
  simpa using List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (fun _ _ _ ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
    (fun a b => by rcases Nat.le_total a b with ab | ba <;> simp_all) xs

private theorem sorted_unique (xs ys : List Nat) (first : xs.Pairwise (· < ·)) (second : ys.Pairwise (· < ·))
    (same : ∀ i, i ∈ xs ↔ i ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b rest =>
      have impossible := (same b).mpr List.mem_cons_self
      simp at impossible
  | cons a tail ih =>
    cases ys with
    | nil =>
      have impossible := (same a).mp List.mem_cons_self
      simp at impossible
    | cons b rest =>
      obtain ⟨lo,sortedTail⟩ := List.pairwise_cons.mp first
      obtain ⟨hi,sortedRest⟩ := List.pairwise_cons.mp second
      have equal : a = b := by
        rcases List.mem_cons.mp ((same a).mp List.mem_cons_self) with h | follows
        · exact h
        · rcases List.mem_cons.mp ((same b).mpr List.mem_cons_self) with h | past
          · exact h.symm
          · exact (Nat.lt_asymm (lo b past) (hi a follows)).elim
      subst b
      congr 1
      apply ih rest sortedTail sortedRest
      intro i
      constructor
      · intro used
        rcases List.mem_cons.mp ((same i).mp (List.mem_cons_of_mem _ used)) with rfl | h
        · exact (Nat.lt_irrefl _ (lo _ used)).elim
        · exact h
      · intro used
        rcases List.mem_cons.mp ((same i).mpr (List.mem_cons_of_mem _ used)) with rfl | h
        · exact (Nat.lt_irrefl _ (hi _ used)).elim
        · exact h

private def appendNeighbor (rows : Array (List Nat)) (i j : Nat) : Array (List Nat) :=
  rows.modify i (j :: ·)

private theorem appendNeighbor_size (rows : Array (List Nat)) (i j : Nat) :
    (appendNeighbor rows i j).size = rows.size := by simp [appendNeighbor]

private theorem appendNeighbor_get (rows : Array (List Nat)) (i j k : Nat) (hi : i < rows.size) :
    ((appendNeighbor rows i j)[k]?).getD [] =
      if i = k then j :: (rows[k]?).getD [] else (rows[k]?).getD [] := by
  unfold appendNeighbor
  rw [Array.getElem?_modify]
  by_cases hit : i = k
  · subst k
    simp [getElem?_def,hi]
  · simp [hit]

private def neighborRows (n : Nat) : List WeightedArc → Array (List Nat)
  | [] => Array.replicate n []
  | a::rest =>
    let rows := neighborRows n rest
    if a.capacity = 0 then rows else appendNeighbor (appendNeighbor rows a.tail a.head) a.head a.tail

private theorem neighborRows_size (n : Nat) (arcs : List WeightedArc) : (neighborRows n arcs).size = n := by
  induction arcs with
  | nil => simp [neighborRows]
  | cons a rest ih =>
    by_cases zero : a.capacity = 0 <;> simp [neighborRows,appendNeighbor_size,ih,zero]

private theorem neighborRows_mem (n : Nat) (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (i j : Nat) :
    j ∈ ((neighborRows n arcs)[i]?).getD [] ↔
      ∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity := by
  induction arcs with
  | nil => by_cases h : i < n <;> simp [neighborRows,getElem?_def,h]
  | cons a rest ih =>
    have inside := bounded a List.mem_cons_self
    have tail := ih (fun b used => bounded b (List.mem_cons_of_mem _ used))
    have reform : (∃ e ∈ a::rest, (e.tail = i ∧ e.head = j ∨ e.tail = j ∧ e.head = i) ∧ 0 < e.capacity) ↔
        ((a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity) ∨
          (∃ e ∈ rest, (e.tail = i ∧ e.head = j ∨ e.tail = j ∧ e.head = i) ∧ 0 < e.capacity) := by
      constructor
      · rintro ⟨e,used,h⟩
        rcases List.mem_cons.mp used with rfl | next
        · exact .inl h
        · exact .inr ⟨e,next,h⟩
      · rintro (h | ⟨e,used,h⟩)
        · exact ⟨a,List.mem_cons_self,h⟩
        · exact ⟨e,List.mem_cons_of_mem _ used,h⟩
    rw [reform,← tail]
    change a.tail < n ∧ a.head < n at inside
    by_cases zero : a.capacity = 0
    · simp [neighborRows,zero]
    · rw [neighborRows,if_neg zero,appendNeighbor_get _ a.head a.tail i (by rw [appendNeighbor_size,neighborRows_size]; exact inside.2),
        appendNeighbor_get _ a.tail a.head i (by rw [neighborRows_size]; exact inside.1)]
      have positive := Nat.pos_of_ne_zero zero
      by_cases atTail : a.tail = i <;> by_cases atHead : a.head = i <;>
        simp [atTail,atHead,positive,List.mem_cons,eq_comm,or_assoc,or_left_comm,or_comm]

private theorem mappedFin_sorted (xs : List (Fin n))
    (sorted : xs.Pairwise (fun a b => a.val < b.val)) : (xs.map Fin.val).Pairwise (· < ·) := by
  exact List.pairwise_map.mpr sorted

private theorem finRange_order (n : Nat) : (List.finRange n).Pairwise (fun a b => a.val < b.val) := by
  apply List.pairwise_iff_getElem.mpr
  intro a b ha hb lt
  simpa using lt

/-- Certify ordered rows from the support of the positive input arcs. -/
def Network.arcNeighborsOf (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n)
    (row : Nat → List Nat) (sorted : ∀ i, (row i).Pairwise (· < ·))
    (support : ∀ i j, j ∈ row i ↔
      ∃ a ∈ arcs, (a.tail = i ∧ a.head = j ∨ a.tail = j ∧ a.head = i) ∧ 0 < a.capacity) :
    Neighbors (Network.ofArcs n arcs) := by
  refine ⟨row,?_⟩
  intro i inRange
  apply sorted_unique _ _ (sorted i) (mappedFin_sorted _ ((finRange_order _).sublist List.filter_sublist))
  intro j
  rw [support,← Network.pairActive_ofArcs n arcs bounded]
  constructor
  · intro on
    have seen := (Network.pairActive_ofArcs n arcs bounded i j).mp on
    obtain ⟨a,used,ports,_⟩ := seen
    have size : j < (Network.ofArcs n arcs).size := by
      rw [Network.size_ofArcs]
      rcases ports with ⟨_,rfl⟩ | ⟨rfl,_⟩
      · exact (bounded a used).2
      · exact (bounded a used).1
    exact List.mem_map.mpr ⟨⟨j,size⟩,List.mem_filter.mpr ⟨by simp [List.finRange,List.mem_ofFn],on⟩,rfl⟩
  · intro mentioned
    obtain ⟨k,h,rfl⟩ := List.mem_map.mp mentioned
    exact (List.mem_filter.mp h).2

/-- Build the same ordered adjacency directly from the arc list, keeping both orientations. -/
def Network.prepareArcNeighbors (n : Nat) (arcs : List WeightedArc) (bounded : ∀ a ∈ arcs, a.bounded n) :
    Neighbors (Network.ofArcs n arcs) := by
  let rows := (neighborRows n arcs).map sortNeighbors
  have read (i : Nat) : rows[i]?.getD [] = sortNeighbors ((neighborRows n arcs)[i]?.getD []) := by
    by_cases hi : i < n <;> simp [rows,getElem?_def,neighborRows_size,hi,sortNeighbors,collapseNeighbors]
  apply arcNeighborsOf n arcs bounded (fun i => rows[i]?.getD [])
  · intro i
    rw [read]
    exact sortNeighbors_sorted _
  · intro i j
    rw [read,sortNeighbors_mem,neighborRows_mem n arcs bounded]


private theorem sumOn_le_of_mem (xs : List Nat) (f : Nat → Nat) (i : Nat) (used : i ∈ xs) : f i ≤ sumOn xs f := by
  induction xs with
  | nil => contradiction
  | cons j rest ih =>
    rcases List.mem_cons.mp used with rfl | tail
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

theorem Network.capacity_le_cutCost (net : Network) {side : Nat → Bool} {i j : Nat}
    (hi : i < net.size) (hj : j < net.size) (inside : side i = true) (outside : side j = false) :
    net.capacity i j ≤ net.cutCost side := by
  let vertices := List.range net.size
  have head : j ∈ vertices.filter (fun k => !side k) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [outside]⟩
  have tail : i ∈ vertices.filter side := List.mem_filter.mpr ⟨List.mem_range.mpr hi,inside⟩
  exact Nat.le_trans (sumOn_le_of_mem _ (net.capacity i) _ head)
    (sumOn_le_of_mem _ (fun k => sumOn (vertices.filter (fun l => !side l)) (net.capacity k)) _ tail)

/-- Zero cut capacity is equivalent to closure under all positive residual arcs. -/
theorem Network.cutCost_zero_iff {net : Network} (square : net.Square) (keep : Nat → Bool) :
    net.cutCost keep = 0 ↔ ∀ i j, keep i = true → 0 < net.capacity i j → keep j = true := by
  constructor
  · intro zero i j included live
    cases outside : keep j
    · obtain ⟨hi,hj⟩ := Network.capacity_bounds square live
      let left := (List.range net.size).filter keep
      let right := (List.range net.size).filter (fun j => !keep j)
      have row := sumOn_le_of_mem right (net.capacity i) j
        (List.mem_filter.mpr ⟨List.mem_range.mpr hj,by simp [outside]⟩)
      have cross := sumOn_le_of_mem left (fun k => sumOn right (net.capacity k)) i
        (List.mem_filter.mpr ⟨List.mem_range.mpr hi,included⟩)
      change sumOn left (fun k => sumOn right (net.capacity k)) = 0 at zero
      have nonpos := Nat.le_trans row cross
      rw [zero] at nonpos
      exact (Nat.not_lt_of_ge nonpos live).elim
    · rfl
  · intro closed
    apply Network.cutCost_zero
    intro i j left right
    by_cases live : 0 < net.capacity i j
    · have := closed i j left live
      simp [right] at this
    · omega

/-- With a conserved residual and a closed cut, another cut's excess is its residual capacity. -/
theorem Conserved.cut_excess {net residual : Network} {source sink : Nat}
    (trans : Conserved net residual source sink) (sourceBound : source < net.size)
    {terminal keep : Nat → Bool} (start : terminal source = true) (stop : terminal sink = false)
    (closed : residual.cutCost terminal = 0) (atSource : keep source = true) (atSink : keep sink = false) :
    net.cutCost keep = net.cutCost terminal + residual.cutCost keep := by
  have optimal := trans.cut_balance sourceBound start stop
  have other := trans.cut_balance sourceBound atSource atSink
  omega

/-- Every cut's excess above the optimum is its capacity in the terminal residual. -/
theorem Network.saturate_cut_excess {net : Network} (square : net.Square) {source sink : Nat}
    (sourceBound : source < net.size) (sinkBound : sink < net.size) (distinct : source ≠ sink)
    {result : Result} (found : net.saturate source sink = some result) {keep : Nat → Bool}
    (atSource : keep source = true) (atSink : keep sink = false) :
    net.cutCost keep = net.cutCost result.cut.reached + result.residual.cutCost keep := by
  have trans := net.saturate_conserved square sourceBound sinkBound distinct found
  obtain ⟨start,stop,closed⟩ := net.saturate_closed square sourceBound found
  have terminal : result.residual.cutCost result.cut.reached = 0 := by
    apply Network.cutCost_zero
    intro i j left right
    by_cases h : 0 < result.residual.capacity i j
    · have hit := closed left h
      simp [right] at hit
    · omega
  exact trans.cut_excess sourceBound start stop terminal atSource atSink

/-- The previously computed search reaches only vertices belonging to every closed source side. -/
theorem Network.search_preserves {net : Network} {source sink target : Nat} (fromBound : source < net.size)
    (toBound : target < net.size) {keep : Nat → Bool} (start : keep source = true)
    (closed : ∀ i j, keep i = true → 0 < net.capacity i j → keep j = true)
    (seen : (net.search source sink).reached target = true) : keep target = true := by
  let root : Fin net.size := ⟨source,fromBound⟩
  let dest : Fin net.size := ⟨target,toBound⟩
  have flags : (net.search source sink).labels.seenAt target = true := seen
  simp only [Network.search,dif_pos fromBound] at flags
  change (FiniteReachability.search net.positiveGraph root sink).seenAt dest.val = true at flags
  rw [FiniteReachability.Labels.seenAt_val] at flags
  have path := (FiniteReachability.search_spec net.positiveGraph root sink).1.seen_sound flags
  have keeps (i : Fin net.size) (walk : FiniteReachability.Reachable net.positiveGraph root i) : keep i.val = true := by
    induction walk with
    | root => exact start
    | step _ edge ih => exact closed _ _ ih (of_decide_eq_true edge)
  exact keeps dest path

theorem Network.cutCost_append (n : Nat) (base extra : List WeightedArc)
    (boundedBase : ∀ a ∈ base, a.bounded n) (boundedExtra : ∀ a ∈ extra, a.bounded n) (keep : Nat → Bool) :
    (ofArcs n (base++extra)).cutCost keep = (ofArcs n base).cutCost keep+(ofArcs n extra).cutCost keep := by
  have both a (used : a ∈ base++extra) : a.bounded n :=
    (List.mem_append.mp used).elim (boundedBase a) (boundedExtra a)
  rw [cutCost_ofArcs _ _ both,cutCost_ofArcs _ _ boundedBase,cutCost_ofArcs _ _ boundedExtra,List.map_append]
  generalize base.map (fun a => a.crossing keep) = xs
  generalize extra.map (fun a => a.crossing keep) = ys
  induction xs with
  | nil => simp
  | cons x tail ih => simp [List.sum_cons,ih,Nat.add_assoc]


private theorem Neighbors.mem_vertices {net : Network} (index : Neighbors net) {i : Nat} (hi : i < net.size) (j : Nat) :
    j ∈ index.vertices i ↔ j < net.size ∧ net.pairActive i j = true := by
  rw [index.exact i hi]
  constructor
  · intro used
    obtain ⟨k,present,rfl⟩ := List.mem_map.mp used
    exact ⟨k.isLt,(List.mem_filter.mp present).2⟩
  · rintro ⟨inside,active⟩
    exact List.mem_map.mpr ⟨⟨j,inside⟩,List.mem_filter.mpr ⟨by simp [List.finRange,List.mem_ofFn],active⟩,rfl⟩

private theorem Neighbors.sorted {net : Network} (index : Neighbors net) {i : Nat} (hi : i < net.size) :
    (index.vertices i).Pairwise (· < ·) := by
  rw [index.exact i hi]
  exact mappedFin_sorted _ ((finRange_order _).sublist List.filter_sublist)

def joinNeighborRows (left right : List Nat) : List Nat :=
  collapseNeighbors (List.merge left right (fun a b => decide (a ≤ b)))

/-- Join two prepared adjacency lists at each visited vertex, with no rescan of the old arc list. -/
def Network.appendArcNeighbors (n : Nat) (base added : List WeightedArc)
    (fitBase : ∀ a ∈ base, a.bounded n) (fitAdded : ∀ a ∈ added, a.bounded n)
    (left : Neighbors (ofArcs n base)) (right : Neighbors (ofArcs n added)) : Neighbors (ofArcs n (base++added)) := by
  let merge (i : Nat) := List.merge (left.vertices i) (right.vertices i) (fun a b => decide (a ≤ b))
  refine ⟨fun i => joinNeighborRows (left.vertices i) (right.vertices i),?_⟩
  intro i hi
  have atN : i < n := by simpa [Network.size_ofArcs] using hi
  have leftBound : i < (ofArcs n base).size := by simpa [Network.size_ofArcs] using atN
  have rightBound : i < (ofArcs n added).size := by simpa [Network.size_ofArcs] using atN
  have ordered : (merge i).Pairwise (· ≤ ·) := by
    simpa [merge] using List.sorted_merge (le := fun a b : Nat => decide (a ≤ b))
      (fun _ _ _ ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc)))
      (fun a b => by rcases Nat.le_total a b with ab | ba <;> simp_all)
      (left.vertices i) (right.vertices i)
      ((left.sorted leftBound).imp (fun h => decide_eq_true (Nat.le_of_lt h)))
      ((right.sorted rightBound).imp (fun h => decide_eq_true (Nat.le_of_lt h)))
  let canonical := (ofArcs n (base++added)).prepareNeighbors
  rw [← canonical.exact i hi]
  change collapseNeighbors (merge i) = canonical.vertices i
  apply sorted_unique _ _ (collapseNeighbors_sorted _ ordered) (canonical.sorted hi)
  intro j
  rw [collapseNeighbors_mem,show merge i = List.merge (left.vertices i) (right.vertices i) (fun a b => decide (a ≤ b)) from rfl,
    List.mem_merge,left.mem_vertices leftBound,right.mem_vertices rightBound,canonical.mem_vertices hi]
  have both a (used : a ∈ base++added) : a.bounded n := (List.mem_append.mp used).elim (fitBase a) (fitAdded a)
  simp only [Network.size_ofArcs,Network.pairActive_ofArcs n base fitBase i j,
    Network.pairActive_ofArcs n added fitAdded i j,Network.pairActive_ofArcs n (base++added) both i j]
  constructor
  · rintro (⟨inside,a,ha,rest⟩ | ⟨inside,a,ha,rest⟩)
    · exact ⟨inside,a,List.mem_append.mpr (.inl ha),rest⟩
    · exact ⟨inside,a,List.mem_append.mpr (.inr ha),rest⟩
  · rintro ⟨inside,a,ha,rest⟩
    exact (List.mem_append.mp ha).elim (fun h => .inl ⟨inside,a,h,rest⟩) (fun h => .inr ⟨inside,a,h,rest⟩)


theorem Network.rowTotal_add_capacity {base extra joined : Network} (left : joined.size = base.size)
    (right : extra.size = base.size) (capacity : ∀ i j, joined.capacity i j = base.capacity i j+extra.capacity i j)
    (i : Nat) : joined.rowTotal i = base.rowTotal i+extra.rowTotal i := by
  unfold Network.rowTotal
  rw [left,right]
  change sumOn (List.range base.size) (joined.capacity i) = _
  rw [show joined.capacity i = fun j => base.capacity i j+extra.capacity i j from funext (capacity i),sumOn_add]
  rfl

/-- Add the same capacities to both sides of a conservation certificate. -/
theorem Conserved.add_capacity {before after before' after' delta : Network} {source sink : Nat}
    (old : Conserved before after source sink) (left : before'.size = before.size) (right : after'.size = after.size)
    (deltaSize : delta.size = before.size)
    (raisesBefore : ∀ i j, before'.capacity i j = before.capacity i j + delta.capacity i j)
    (raisesAfter : ∀ i j, after'.capacity i j = after.capacity i j + delta.capacity i j) :
    Conserved before' after' source sink := by
  refine ⟨right.trans (old.size.trans left.symm),?_,?_⟩
  · intro i j
    have pair := old.pairs i j
    rw [raisesAfter,raisesAfter,raisesBefore,raisesBefore]
    omega
  · intro i first last
    rw [Network.rowTotal_add_capacity right (deltaSize.trans old.size.symm) raisesAfter,
      Network.rowTotal_add_capacity left deltaSize raisesBefore,old.rows i first last]

/-- Remove equal capacities from the original and residual networks of a feasible flow. -/
theorem Conserved.cancel_capacity {before after before' after' delta : Network} {source sink : Nat}
    (old : Conserved before after source sink) (left : before.size = before'.size) (right : after.size = after'.size)
    (deltaSize : delta.size = before'.size)
    (raisesBefore : ∀ i j, before.capacity i j = before'.capacity i j + delta.capacity i j)
    (raisesAfter : ∀ i j, after.capacity i j = after'.capacity i j + delta.capacity i j) :
    Conserved before' after' source sink := by
  have same := right.symm.trans (old.size.trans left)
  refine ⟨same,?_,?_⟩
  · intro i j
    have pair := old.pairs i j
    rw [raisesAfter,raisesAfter,raisesBefore,raisesBefore] at pair
    omega
  · intro i first last
    have row := old.rows i first last
    rw [Network.rowTotal_add_capacity right (deltaSize.trans same.symm) raisesAfter,
      Network.rowTotal_add_capacity left deltaSize raisesBefore] at row
    omega

/-- Capacity increments commute with concatenation of the input arc lists. -/
theorem Network.capacity_ofArcs_append (n : Nat) (base added : List WeightedArc)
    (bounded : ∀ a ∈ base, a.bounded n) (i j : Nat) :
    (ofArcs n (base++added)).capacity i j = (ofArcs n base).capacity i j+(ofArcs n added).capacity i j := by
  induction base with
  | nil =>
    change (ofArcs n added).capacity i j = (ofFn n (fun _ _ => 0)).capacity i j + (ofArcs n added).capacity i j
    by_cases insideI : i < n <;> by_cases insideJ : j < n <;>
      simp [Network.ofFn,Network.capacity,getElem?_def,insideI,insideJ]
  | cons a rest ih =>
    rw [List.cons_append,Network.capacity_ofArcs_cons n a (rest++added) (bounded a List.mem_cons_self),
      Network.capacity_ofArcs_cons n a rest (bounded a List.mem_cons_self),ih (fun e used => bounded e (List.mem_cons_of_mem _ used))]
    omega

theorem Network.capacity_outside {net : Network} (square : net.Square) {i j : Nat}
    (outside : ¬(i < net.size ∧ j < net.size)) : net.capacity i j = 0 := by
  exact Nat.eq_zero_of_not_pos (fun live => outside (Network.capacity_bounds square live))

@[simp] theorem Network.capacity_emptyArcs (n i j : Nat) : (ofArcs n []).capacity i j = 0 := by
  change (ofFn n (fun _ _ => 0)).capacity i j = 0
  by_cases hi : i < n <;> by_cases hj : j < n
  · exact Network.capacity_ofFn n _ hi hj
  · apply Network.capacity_outside (Network.square_ofFn n _); simp [Network.size_ofFn,hj]
  · apply Network.capacity_outside (Network.square_ofFn n _); simp [Network.size_ofFn,hi]
  · apply Network.capacity_outside (Network.square_ofFn n _); simp [Network.size_ofFn,hi]

theorem Network.capacity_singleArc (n : Nat) (a : WeightedArc) (bounded : a.bounded n) (i j : Nat) :
    (ofArcs n [a]).capacity i j = if a.tail = i ∧ a.head = j then a.capacity else 0 := by
  rw [Network.capacity_ofArcs_cons n a [] bounded,Network.capacity_emptyArcs,Nat.zero_add]

theorem Network.capacity_ofArcs_extend {n k : Nat} (arcs : List WeightedArc)
    (bounded : ∀ a ∈ arcs, a.bounded n) (i j : Nat) :
    (ofArcs (n+k) arcs).capacity i j = (ofArcs n arcs).capacity i j := by
  induction arcs with
  | nil => simp
  | cons a rest ih =>
    have head := bounded a List.mem_cons_self
    have wider : a.bounded (n+k) := ⟨Nat.lt_of_lt_of_le head.1 (Nat.le_add_right _ _),
      Nat.lt_of_lt_of_le head.2 (Nat.le_add_right _ _)⟩
    rw [capacity_ofArcs_cons _ _ _ wider,capacity_ofArcs_cons _ _ _ head,
      ih (fun a used => bounded a (List.mem_cons_of_mem _ used))]

theorem Network.rowTotal_extend {net expanded : Network} {k : Nat} (square : net.Square)
    (size : expanded.size = net.size+k) (capacity : ∀ i j, expanded.capacity i j = net.capacity i j) (i : Nat) :
    expanded.rowTotal i = net.rowTotal i := by
  unfold rowTotal
  rw [size,show expanded.capacity i = net.capacity i from funext (capacity i)]
  clear size
  induction k with
  | zero => rfl
  | succ k ih =>
    have out : net.capacity i (net.size+k) = 0 := capacity_outside square (fun h => by omega)
    have sumZero (xs : List Nat) : (xs++[0]).sum = xs.sum := by
      induction xs with
      | nil => rfl
      | cons a rest ih => simp [ih]
    rw [Nat.add_succ,List.range_succ,List.map_append,List.map_singleton,out,sumZero,ih]


/-- Saturation reports zero rounds exactly if the initial residual search misses the sink. -/
theorem Network.saturate_zero_iff {net : Network} {source sink : Nat}
    {result : Result} (found : net.saturate source sink = some result) :
    result.augmentations = 0 ↔ (net.search source sink).reached sink = false := by
  have seek (fuel round : Nat) (net : Network) (seen : saturateFrom source sink fuel round net = some result) :
      round ≤ result.augmentations := by
    induction fuel generalizing round net with
    | zero => contradiction
    | succ fuel ih =>
      unfold saturateFrom at seen
      dsimp only at seen
      split at seen
      · obtain rfl := Option.some.inj seen
        exact Nat.le_refl _
      · split at seen
        · contradiction
        · split at seen
          · contradiction
          · exact Nat.le_trans (Nat.le_succ _) (ih _ _ seen)
  unfold Network.saturate at found
  rw [saturateFrom] at found
  dsimp only at found
  by_cases missed : (net.search source sink).reached sink = false
  · simp [missed] at found
    rw [← found]
    simp [missed]
  · have hit : (net.search source sink).reached sink = true := by cases h : (net.search source sink).reached sink <;> simp_all
    simp only [hit,Bool.not_true,Bool.false_eq_true,if_false] at found
    split at found
    · contradiction
    · split at found
      · contradiction
      · have positive := seek _ _ _ found
        simp [hit,show result.augmentations ≠ 0 by omega]


/-- A residual row can be summed over its fixed adjacency, including zero residual slots. -/
theorem Network.rowTotal_neighbors {net original : Network} (index : Neighbors original)
    (same : net.size = original.size) {i : Nat} (hi : i < net.size)
    (pairs : ∀ j, net.capacity i j+net.capacity j i = original.capacity i j+original.capacity j i) :
    net.rowTotal i = sumOn (index.vertices i) (net.capacity i) := by
  rw [index.exact i (same ▸ hi)]
  unfold rowTotal
  rw [same]
  let vertices := List.finRange original.size
  have raw : vertices.map Fin.val = List.range original.size := by
    apply List.ext_getElem
    · simp [vertices]
    · intro j hj hk
      simp [vertices]
  rw [← raw]
  unfold sumOn
  simp only [List.map_map,Function.comp_def]
  change (vertices.map (fun j => net.capacity i j.val)).sum =
    ((vertices.filter (fun j => original.pairActive i j.val)).map (fun j => net.capacity i j.val)).sum
  induction vertices with
  | nil => rfl
  | cons v rest ih =>
    cases visible : original.pairActive i v.val
    · have no : ¬ 0 < original.capacity i v.val+original.capacity v.val i := fun pos => by
        have yes : original.pairActive i v.val = true := decide_eq_true pos
        simp [visible] at yes
      have pair := pairs v.val
      have zero : net.capacity i v.val = 0 := by omega
      simpa [List.filter_cons,visible,zero,List.sum_cons] using ih
    · simp [List.filter_cons,visible,ih]

end CVLab.FiniteCapacityFlow

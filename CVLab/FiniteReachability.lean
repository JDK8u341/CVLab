import CVLab.SlotInteraction

namespace CVLab.FiniteReachability

variable {n : Nat}

abbrev Graph (n : Nat) := Fin n → Fin n → Bool

inductive Reachable (edge : Graph n) (root : Fin n) : Fin n → Prop
  | root : Reachable edge root root
  | step {i j} : Reachable edge root i → edge i j = true → Reachable edge root j

structure Label (n : Nat) where
  parent : Fin n
  depth : Nat
  deriving DecidableEq

abbrev Labels (n : Nat) := Vector (Option (Label n)) n

def Labels.seen (labels : Labels n) (v : Fin n) : Bool := (labels.get v).isSome

def Labels.level (labels : Labels n) (v : Fin n) : Nat := ((labels.get v).map Label.depth).getD 0

private structure Queue (n : Nat) where
  front : List (Fin n)
  rear : List (Fin n)

private def Queue.items (queue : Queue n) : List (Fin n) := queue.front ++ queue.rear.reverse

private def Queue.push (queue : Queue n) (v : Fin n) : Queue n :=
  {queue with rear := v::queue.rear}

private theorem Queue.push_items (queue : Queue n) (v : Fin n) : (queue.push v).items = queue.items ++ [v] := by
  simp [Queue.push,Queue.items,List.reverse_cons,List.append_assoc]

private def Queue.pop (queue : Queue n) : Option (Fin n × Queue n) :=
  match queue.front with
  | v::rest => some (v,⟨rest,queue.rear⟩)
  | [] => match queue.rear.reverse with
    | [] => none
    | v::rest => some (v,⟨rest,[]⟩)

private theorem Queue.pop_some {queue rest : Queue n} {v : Fin n}
    (found : queue.pop = some (v,rest)) : queue.items = v::rest.items := by
  obtain ⟨front,rear⟩ := queue
  cases front <;> simp [Queue.pop] at found
  · split at found
    · contradiction
    · rename_i reversed w tail same
      obtain ⟨rfl,rfl⟩ := found
      simpa [Queue.items] using same
  · obtain ⟨rfl,rfl⟩ := found
    rfl

private theorem Queue.pop_none {queue : Queue n} (empty : queue.pop = none) : queue.items = [] := by
  obtain ⟨front,rear⟩ := queue
  cases front <;> simp [Queue.pop] at empty
  split at empty
  · rename_i same
    simpa [Queue.items] using same
  · contradiction

private def put (labels : Labels n) (v : Fin n) (value : Label n) : Labels n :=
  labels.set v.val (some value) v.isLt

@[simp] private theorem get_put (labels : Labels n) (v w : Fin n) (value : Label n) :
    (put labels v value).get w = if v = w then some value else labels.get w := by
  simp [put,Vector.get,Vector.getElem_set,Fin.ext_iff]
  split <;> simp_all

private def start (root : Fin n) : Labels n :=
  put (Vector.replicate n none) root ⟨root,0⟩

private structure State (n : Nat) where
  labels : Labels n
  pending : Queue n

private def State.discover (state : State n) (v parent : Fin n) (depth : Nat) : State n :=
  ⟨put state.labels v ⟨parent,depth⟩,state.pending.push v⟩

private def scan (edge : Graph n) (u : Fin n) (depth : Nat) : List (Fin n) → State n → State n
  | [], state => state
  | v::rest, state =>
    let next := if edge u v && !state.labels.seen v then state.discover v u (depth+1) else state
    scan edge u depth rest next

private def visit (edge : Graph n) (sink : Nat) (vertices : List (Fin n)) :
    Nat → State n → Labels n
  | 0, state => state.labels
  | fuel+1, state =>
    match state.pending.pop with
    | none => state.labels
    | some (u,rest) =>
      if u.val == sink then state.labels else
        visit edge sink vertices fuel (scan edge u (state.labels.level u) vertices ⟨state.labels,rest⟩)

/-- A FIFO traversal stores one parent and depth per discovery.
The optional stopping vertex is identified by its natural index. -/
def search (edge : Graph n) (root : Fin n) (sink : Nat) : Labels n :=
  visit edge sink (List.finRange n) n ⟨start root,⟨[root],[]⟩⟩

private def Extends (older newer : Labels n) : Prop :=
  ∀ {v label}, older.get v = some label → newer.get v = some label

private theorem Extends.refl (labels : Labels n) : Extends labels labels := fun same => same

private theorem Extends.seen {older newer : Labels n} (grows : Extends older newer)
    {v : Fin n} (known : older.seen v = true) : newer.seen v = true := by
  unfold Labels.seen at *
  cases mark : older.get v with
  | none => simp [mark] at known
  | some label => simp [grows mark]

private theorem Extends.level {older newer : Labels n} (grows : Extends older newer)
    {v : Fin n} (known : older.seen v = true) : newer.level v = older.level v := by
  cases mark : older.get v with
  | none => simp [Labels.seen,mark] at known
  | some label => simp [Labels.level,grows mark,mark]

private theorem put_extends {labels : Labels n} {v : Fin n} (empty : labels.get v = none)
    (label : Label n) : Extends labels (put labels v label) := by
  intro w value known
  by_cases same : v = w
  · subst w
    rw [empty] at known
    contradiction
  · simp [same,known]

/-- A discovery record either names the root, or names an earlier parent via a positive edge. -/
structure Tree (edge : Graph n) (root : Fin n) (labels : Labels n) : Prop where
  rootLabel : labels.get root = some ⟨root,0⟩
  parentLabel : ∀ {v label}, labels.get v = some label → v ≠ root →
    edge label.parent v = true ∧ ∃ mark, labels.get label.parent = some mark ∧ mark.depth+1 = label.depth

private theorem start_tree (edge : Graph n) (root : Fin n) : Tree edge root (start root) := by
  refine ⟨by simp [start],?_⟩
  intro v label found other
  rw [start,get_put,if_neg (Ne.symm other)] at found
  simp [Vector.get,Vector.getElem_replicate] at found

private theorem Tree.discover {edge : Graph n} {root : Fin n} {labels : Labels n} (tree : Tree edge root labels)
    {v u : Fin n} {mark : Label n} (blank : labels.get v = none) (parent : labels.get u = some mark)
    (adjacent : edge u v = true) : Tree edge root (put labels v ⟨u,mark.depth+1⟩) := by
  have preserves : Extends labels (put labels v ⟨u,mark.depth+1⟩) := put_extends blank _
  refine ⟨preserves tree.rootLabel,?_⟩
  intro w label seen other
  by_cases same : v = w
  · subst w
    simp only [get_put,if_true,Option.some.injEq] at seen
    subst label
    exact ⟨adjacent,mark,preserves parent,rfl⟩
  · have old := tree.parentLabel (by simpa only [get_put,if_neg same] using seen) other
    obtain ⟨edge,found,earlier,decreases⟩ := old
    exact ⟨edge,found,preserves earlier,decreases⟩

private structure Inventory (fixed : List (Fin n)) (state : State n) : Prop where
  unique : (fixed ++ state.pending.items).Nodup
  exactSeen : ∀ v, state.labels.seen v = true ↔ v ∈ fixed ++ state.pending.items

private theorem Inventory.discover {fixed : List (Fin n)} {state : State n} (live : Inventory fixed state)
    {v parent : Fin n} {depth : Nat} (blank : state.labels.get v = none) :
    Inventory fixed (state.discover v parent depth) := by
  have new : v ∉ fixed ++ state.pending.items := fun used => by
    have seen := (live.exactSeen v).mpr used
    simp [Labels.seen,blank] at seen
  have entries : fixed ++ (state.discover v parent depth).pending.items =
      (fixed ++ state.pending.items) ++ [v] := by
    simp [State.discover,Queue.push_items,List.append_assoc]
  constructor
  · rw [entries,List.Nodup,List.pairwise_append]
    refine ⟨live.unique,by simp,?_⟩
    intro a inFixed b fromNew
    have bIs : b = v := List.mem_singleton.mp fromNew
    exact fun same => new ((same.trans bIs) ▸ inFixed)
  · intro w
    rw [entries,List.mem_append,List.mem_singleton]
    change ((put state.labels v ⟨parent,depth⟩).get w).isSome = true ↔ _
    by_cases same : v = w
    · subst w
      simp
    · simp [get_put,same,Ne.symm same,← live.exactSeen,Labels.seen]

private theorem scan_extends (edge : Graph n) (u : Fin n) (depth : Nat)
    (vertices : List (Fin n)) (state : State n) :
    Extends state.labels (scan edge u depth vertices state).labels := by
  induction vertices generalizing state with
  | nil => exact Extends.refl _
  | cons v rest ih =>
    unfold scan
    split
    · rename_i found
      have blank : state.labels.get v = none := by
        simpa [Labels.seen] using (Bool.and_eq_true_iff.mp found).2
      have preserves : Extends state.labels (state.discover v u (depth+1)).labels := put_extends blank _
      intro w mark seen
      exact ih (state.discover v u (depth+1)) (preserves seen)
    · exact ih _

private theorem scan_inventory (edge : Graph n) (u : Fin n) (depth : Nat) (vertices : List (Fin n))
    {fixed : List (Fin n)} {state : State n} (live : Inventory fixed state) :
    Inventory fixed (scan edge u depth vertices state) := by
  induction vertices generalizing state with
  | nil => exact live
  | cons v rest ih =>
    unfold scan
    split
    · rename_i found
      have blank : state.labels.get v = none := by
        simpa [Labels.seen] using (Bool.and_eq_true_iff.mp found).2
      exact ih (live.discover blank)
    · exact ih live

private theorem scan_tree {edge : Graph n} {root u : Fin n} (vertices : List (Fin n))
    {state : State n} {mark : Label n} (parent : state.labels.get u = some mark)
    (tree : Tree edge root state.labels) : Tree edge root (scan edge u mark.depth vertices state).labels := by
  induction vertices generalizing state with
  | nil => exact tree
  | cons v rest ih =>
    unfold scan
    split
    · rename_i found
      obtain ⟨linked,new⟩ := Bool.and_eq_true_iff.mp found
      have blank : state.labels.get v = none := by simpa [Labels.seen] using new
      exact ih (put_extends blank _ parent) (tree.discover blank parent linked)
    · exact ih parent tree

private structure Layers (depth : Nat) (state : State n) : Prop where
  ordered : state.pending.items.Pairwise (fun a b => state.labels.level a ≤ state.labels.level b)
  lower : ∀ v ∈ state.pending.items, depth ≤ state.labels.level v
  upper : ∀ v, state.labels.seen v = true → state.labels.level v ≤ depth+1
  known : ∀ v ∈ state.pending.items, state.labels.seen v = true

private theorem Layers.discover {depth : Nat} {state : State n} (layer : Layers depth state)
    {v u : Fin n} (blank : state.labels.get v = none) : Layers depth (state.discover v u (depth+1)) := by
  let next := state.discover v u (depth+1)
  have preserves : Extends state.labels next.labels := put_extends blank _
  have queue : next.pending.items = state.pending.items++[v] := Queue.push_items _ _
  have seenV : next.labels.seen v = true := by simp [next,State.discover,Labels.seen]
  have levelV : next.labels.level v = depth+1 := by simp [next,State.discover,Labels.level]
  have levelOld (w : Fin n) (used : w ∈ state.pending.items) :
      next.labels.level w = state.labels.level w := Extends.level preserves (layer.known w used)
  refine ⟨?_,?_,?_,?_⟩
  · change next.pending.items.Pairwise (fun a b => next.labels.level a ≤ next.labels.level b)
    rw [queue,List.pairwise_append]
    refine ⟨layer.ordered.imp_of_mem (fun {a b} pa pb le => by rwa [levelOld a pa,levelOld b pb]),by simp,?_⟩
    intro a old b fresh
    obtain rfl := List.mem_singleton.mp fresh
    rw [levelOld a old,levelV]
    exact layer.upper a (layer.known a old)
  · intro w used
    change w ∈ next.pending.items at used
    rw [queue] at used
    rcases List.mem_append.mp used with old | fresh
    · rw [show next.labels.level w = _ from levelOld w old]
      exact layer.lower w old
    · obtain rfl := List.mem_singleton.mp fresh
      rw [show next.labels.level w = _ from levelV]
      exact Nat.le_succ _
  · intro w seen
    change next.labels.seen w = true at seen
    change next.labels.level w ≤ depth+1
    by_cases same : v = w
    · subst w
      simp [levelV]
    · have label : next.labels.get w = state.labels.get w := by simp [next,State.discover,same]
      have before : state.labels.seen w = true := by simpa [Labels.seen,label] using seen
      simpa [Labels.level,label] using layer.upper w before
  · intro w used
    change w ∈ next.pending.items at used
    rw [queue] at used
    rcases List.mem_append.mp used with old | fresh
    · exact Extends.seen preserves (layer.known w old)
    · obtain rfl := List.mem_singleton.mp fresh
      exact seenV

private theorem scan_layers (edge : Graph n) (u : Fin n) (depth : Nat) (vertices : List (Fin n))
    {state : State n} (layers : Layers depth state) : Layers depth (scan edge u depth vertices state) := by
  induction vertices generalizing state with
  | nil => exact layers
  | cons v rest ih =>
    unfold scan
    split
    · rename_i added
      have blank : state.labels.get v = none := by
        simpa [Labels.seen] using (Bool.and_eq_true_iff.mp added).2
      exact ih (layers.discover blank)
    · exact ih layers

private theorem scan_neighbors (edge : Graph n) (u : Fin n) (depth : Nat) (vertices : List (Fin n))
    (state : State n) {v : Fin n} (listed : v ∈ vertices) (linked : edge u v = true) :
    (scan edge u depth vertices state).labels.seen v = true := by
  induction vertices generalizing state with
  | nil => contradiction
  | cons w rest ih =>
    rcases List.mem_cons.mp listed with rfl | part
    · unfold scan
      split
      · exact Extends.seen (scan_extends edge u depth rest _) (by simp [State.discover,Labels.seen])
      · rename_i excluded
        apply Extends.seen (scan_extends edge u depth rest _)
        cases seen : state.labels.seen v <;> simp_all
    · unfold scan
      exact ih _ part

def Labels.seenAt (labels : Labels n) (v : Nat) : Bool := (labels.getD v none).isSome

@[simp] theorem Labels.seenAt_val (labels : Labels n) (v : Fin n) : labels.seenAt v.val = labels.seen v := by
  have within := v.isLt
  simp [seenAt,seen,Vector.getD,Vector.get,Array.getD,Array.getElem?_eq_getElem,within,labels.size_toArray]

private def Scanned (edge : Graph n) (done : List (Fin n)) (labels : Labels n) : Prop :=
  ∀ u ∈ done, ∀ {v}, edge u v = true → labels.seen v = true ∧ labels.level v ≤ labels.level u+1

private structure ScannedState (edge : Graph n) (done : List (Fin n)) (state : State n) : Prop where
  inventory : Inventory done state
  layers : ∃ depth, Layers depth state
  scanned : Scanned edge done state.labels

def Closed (edge : Graph n) (labels : Labels n) : Prop :=
  ∀ {u v}, labels.seen u = true → edge u v = true → labels.seen v = true

private theorem all_listed (v : Fin n) : v ∈ List.finRange n := by
  simp [List.finRange,List.mem_ofFn]

private theorem Scanned.closed {edge : Graph n} {done : List (Fin n)} {state : State n}
    (inventory : Inventory done state) (scanned : Scanned edge done state.labels)
    (exhausted : state.pending.items = []) : Closed edge state.labels := by
  intro u v seen link
  have listed := (inventory.exactSeen u).mp seen
  rw [exhausted,List.append_nil] at listed
  exact (scanned u listed link).1

/-- Give unseen vertices a common ceiling so every edge has length at most one in the labels. -/
structure LowerBounds (edge : Graph n) (labels : Labels n) : Prop where
  ceiling : ∃ cap : Nat,
    let score := fun v => if labels.seen v then labels.level v else cap
    ∀ u v, edge u v = true → score v ≤ score u+1

private theorem finished_bounds {edge : Graph n} {done : List (Fin n)} {state : State n} {cap : Nat}
    (inventory : Inventory done state) (scanned : Scanned edge done state.labels)
    (allBelow : ∀ v, state.labels.seen v = true → state.labels.level v ≤ cap)
    (queueBelow : ∀ v ∈ state.pending.items, cap ≤ state.labels.level v+1) :
    LowerBounds edge state.labels := by
  refine ⟨cap,fun u v linked => ?_⟩
  by_cases seen : state.labels.seen u = true
  · have asVertex := (inventory.exactSeen u).mp seen
    rcases List.mem_append.mp asVertex with scannedU | pendingU
    · obtain ⟨seenV,depthV⟩ := scanned u scannedU linked
      simpa only [if_pos seen,if_pos seenV] using depthV
    · have capLe := queueBelow u pendingU
      by_cases seenV : state.labels.seen v = true
      · simpa only [if_pos seen,if_pos seenV] using Nat.le_trans (allBelow v seenV) capLe
      · simpa only [if_pos seen,if_neg seenV] using capLe
  · by_cases seenV : state.labels.seen v = true
    · simpa only [if_neg seen,if_pos seenV] using Nat.le_succ_of_le (allBelow v seenV)
    · simp only [if_neg seen,if_neg seenV,Nat.le_add_right]

private theorem visit_spec (edge : Graph n) (root : Fin n) (sink : Nat) (fuel : Nat)
    {done : List (Fin n)} {state : State n} (measure : done.length + fuel = n)
    (stateTree : Tree edge root state.labels) (live : ScannedState edge done state) :
    let result := visit edge sink (List.finRange n) fuel state
    Tree edge root result ∧ (result.seenAt sink = false → Closed edge result) ∧ LowerBounds edge result := by
  induction fuel generalizing done state with
  | zero =>
    obtain ⟨inventory,⟨depth,layers⟩,scanned⟩ := live
    have bound : (done ++ state.pending.items).length ≤ n := by
      simpa only [List.length_finRange] using
        nodup_length_of_subset _ (List.finRange n) inventory.unique (fun v _ => all_listed v)
    have size : state.pending.items.length = 0 := by
      simp only [List.length_append] at bound
      omega
    have empty := List.length_eq_zero_iff.mp size
    exact ⟨stateTree,fun _ => scanned.closed inventory empty,
      finished_bounds inventory scanned layers.upper (by simp [empty])⟩
  | succ fuel ih =>
    obtain ⟨inventory,⟨depth,layers⟩,scanned⟩ := live
    unfold visit
    split
    · rename_i noPending
      have empty := Queue.pop_none noPending
      exact ⟨stateTree,fun _ => scanned.closed inventory empty,
        finished_bounds inventory scanned layers.upper (by simp [empty])⟩
    · rename_i next rest popped
      have items := Queue.pop_some popped
      have discovered : state.labels.seen next = true :=
        (inventory.exactSeen next).mpr (by simp [items])
      have pend : next ∈ state.pending.items := by simp [items]
      have increasing := layers.lower next pend
      have line := layers.ordered
      rw [items] at line
      obtain ⟨levelFromFirst,sortedTail⟩ := List.pairwise_cons.mp line
      split
      · rename_i sinkHere
        have sameSink := beq_iff_eq.mp sinkHere
        refine ⟨stateTree,fun no => False.elim ?_,finished_bounds (cap := state.labels.level next+1) inventory scanned
          (fun v seen => Nat.le_trans (layers.upper v seen) (by omega)) ?_⟩
        · rw [← sameSink,Labels.seenAt_val,discovered] at no
          contradiction
        · intro v used
          rw [items] at used
          rcases List.mem_cons.mp used with rfl | tail
          · exact Nat.le_refl _
          · exact Nat.succ_le_succ (levelFromFirst v tail)
      · let shorter : State n := ⟨state.labels,rest⟩
        have maintained : Inventory (done ++ [next]) shorter := by
          refine ⟨?_,fun v => ?_⟩
          · simpa [shorter,items,List.append_assoc] using inventory.unique
          · simpa [shorter,items,List.append_assoc] using inventory.exactSeen v
        cases found : state.labels.get next with
        | none => simp [Labels.seen,found] at discovered
        | some mark =>
          let following := scan edge next mark.depth (List.finRange n) shorter
          have atNext : state.labels.level next = mark.depth := by simp [Labels.level,found]
          have shorterLayers : Layers mark.depth shorter := by
            refine ⟨sortedTail,fun v used => ?_,fun v seen => ?_,fun v used => ?_⟩
            · rw [← atNext]
              exact levelFromFirst v used
            · have old := layers.upper v seen
              change state.labels.level v ≤ mark.depth+1
              omega
            · exact layers.known v (by rw [items]; exact List.mem_cons_of_mem _ used)
          have levels : Layers mark.depth following := scan_layers edge next mark.depth (List.finRange n) shorterLayers
          have preserves : Extends state.labels following.labels := scan_extends edge next mark.depth _ shorter
          have levelNext : following.labels.level next = mark.depth := (Extends.level preserves discovered).trans atNext
          have checked : Scanned edge (done ++ [next]) following.labels := by
            intro u used v link
            rcases List.mem_append.mp used with previous | here
            · obtain ⟨seen,near⟩ := scanned u previous link
              have sawU := (inventory.exactSeen u).mpr (List.mem_append_left _ previous)
              exact ⟨Extends.seen preserves seen,by rwa [Extends.level preserves seen,Extends.level preserves sawU]⟩
            · obtain rfl := List.mem_singleton.mp here
              have seen := scan_neighbors edge u mark.depth _ shorter (all_listed v) link
              exact ⟨seen,by rw [levelNext]; exact levels.upper v seen⟩
          have step := ih (done := done ++ [next]) (state := following) (by simp at *; omega)
            (scan_tree _ found stateTree) ⟨scan_inventory edge next mark.depth _ maintained,⟨_,levels⟩,checked⟩
          simpa only [atNext,following,shorter] using step

theorem search_full_spec (edge : Graph n) (root : Fin n) (sink : Nat) :
    Tree edge root (search edge root sink) ∧
      ((search edge root sink).seenAt sink = false → Closed edge (search edge root sink)) ∧
      LowerBounds edge (search edge root sink) := by
  apply visit_spec (done := [])
  · simp
  · exact start_tree edge root
  · have exactSeen (v : Fin n) : (start root).seen v = true ↔ v = root := by
      by_cases hit : root = v
      · simp [Labels.seen,start,hit]
      · simp only [Labels.seen,start,get_put,if_neg hit]
        simp [Ne.symm hit,Vector.get,Vector.getElem_replicate]
    refine ⟨⟨by simp [Queue.items],fun v => by simp [Queue.items,exactSeen]⟩,
      ⟨0,⟨by simp [Queue.items],by simp,?_,?_⟩⟩,fun _ absent => False.elim (by contradiction)⟩
    · intro v seen
      obtain rfl := (exactSeen v).mp seen
      simp [Labels.level,start]
    · intro v used
      exact (exactSeen v).mpr (by simpa [Queue.items] using used)

theorem search_spec (edge : Graph n) (root : Fin n) (sink : Nat) :
    Tree edge root (search edge root sink) ∧
      ((search edge root sink).seenAt sink = false → Closed edge (search edge root sink)) :=
  ⟨(search_full_spec edge root sink).1,(search_full_spec edge root sink).2.1⟩

theorem Tree.seen_sound {edge : Graph n} {root : Fin n} {labels : Labels n}
    (tree : Tree edge root labels) {v : Fin n} (seen : labels.seen v = true) : Reachable edge root v := by
  cases found : labels.get v with
  | none => simp [Labels.seen,found] at seen
  | some label =>
    clear seen
    induction depth : label.depth using Nat.strongRecOn generalizing v label with
    | ind depth ih =>
      by_cases hit : v = root
      · exact hit ▸ Reachable.root
      · obtain ⟨link,previous,parent,rank⟩ := tree.parentLabel found hit
        exact .step (ih previous.depth (by omega) previous parent rfl) link

theorem search_reached_exact (edge : Graph n) (root : Fin n) (sink : Nat)
    (missed : (search edge root sink).seenAt sink = false) (v : Fin n) :
    (search edge root sink).seen v = true ↔ Reachable edge root v := by
  obtain ⟨tree,closes⟩ := search_spec edge root sink
  refine ⟨tree.seen_sound,fun related => ?_⟩
  induction related with
  | root => simp [Labels.seen,tree.rootLabel]
  | step _ next ih => exact closes missed ih next

abbrev Arc (n : Nat) := Fin n × Fin n

inductive Walk (relation : Fin n → Fin n → Prop) : Fin n → List (Arc n) → Fin n → Prop
  | nil (v : Fin n) : Walk relation v [] v
  | cons {u v w : Fin n} {tail : List (Arc n)} :
    relation u v → Walk relation v tail w → Walk relation u ((u,v)::tail) w

theorem Walk.append {relation : Fin n → Fin n → Prop} {u v w : Fin n} {first rest : List (Arc n)}
    (a : Walk relation u first v) (b : Walk relation v rest w) : Walk relation u (first++rest) w := by
  induction a with
  | nil => exact b
  | cons link _ ih => exact .cons link (ih b)

theorem Walk.score_le {relation : Fin n → Fin n → Prop} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk relation u arcs v) (score : Fin n → Nat)
    (advance : ∀ i j, relation i j → score j ≤ score i+1) :
    score v ≤ score u+arcs.length := by
  induction walk with
  | nil => simp
  | cons step _ ih =>
    have near := advance _ _ step
    simp only [List.length_cons]
    omega

theorem Walk.edges {relation : Fin n → Fin n → Prop} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk relation u arcs v) (arc : Arc n) (used : arc ∈ arcs) : relation arc.1 arc.2 := by
  induction walk with
  | nil => contradiction
  | cons link _ ih =>
    rcases List.mem_cons.mp used with rfl | later
    · exact link
    · exact ih later

theorem Walk.empty_end {relation : Fin n → Fin n → Prop} {u v : Fin n}
    (walk : Walk relation u [] v) : u = v := by
  cases walk
  rfl

theorem Walk.crosses {relation : Fin n → Fin n → Prop} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk relation u arcs v) (side : Fin n → Bool)
    (starts : side u = false) (ends : side v = true) :
    ∃ arc ∈ arcs, side arc.1 = false ∧ side arc.2 = true := by
  induction walk with
  | nil => simp [starts] at ends
  | @cons i j k rest _ _ ih =>
    cases middle : side j with
    | true => exact ⟨(i,j),List.mem_cons_self,starts,middle⟩
    | false =>
      obtain ⟨arc,used,last⟩ := ih middle ends
      exact ⟨arc,List.mem_cons_of_mem _ used,last⟩

def PathStep (edge : Graph n) (labels : Labels n) (u v : Fin n) : Prop :=
  edge u v = true ∧ labels.level u + 1 = labels.level v

private def unwind (labels : Labels n) (root : Fin n) : Nat → Fin n → List (Arc n) → Option (List (Arc n))
  | 0, _, _ => none
  | fuel+1, v, tail =>
    if v = root then some tail else
      match labels.get v with
      | none => none
      | some label => unwind labels root fuel label.parent ((label.parent,v)::tail)

/-- Read the parent path using the recorded depth as fuel. -/
def Labels.path (labels : Labels n) (root target : Fin n) : Option (List (Arc n)) :=
  unwind labels root (labels.level target+1) target []

private theorem unwind_valid {edge : Graph n} {labels : Labels n} {root : Fin n}
    (tree : Tree edge root labels) (fuel : Nat) {v target : Fin n} {tail : List (Arc n)}
    {label : Label n} (marked : labels.get v = some label) (depth : label.depth < fuel)
    (walk : Walk (PathStep edge labels) v tail target) :
    ∃ path, unwind labels root fuel v tail = some path ∧ Walk (PathStep edge labels) root path target := by
  induction fuel generalizing v tail label with
  | zero => omega
  | succ fuel ih =>
    by_cases atRoot : v = root
    · subst v
      exact ⟨tail,by simp [unwind],walk⟩
    · obtain ⟨link,previous,back,step⟩ := tree.parentLabel marked atRoot
      have found : PathStep edge labels label.parent v := by simp [PathStep,Labels.level,marked,back,link,step]
      obtain ⟨path,hit,pathWalk⟩ := ih back (by omega) (Walk.cons found walk)
      exact ⟨path,by simpa only [unwind,if_neg atRoot,marked] using hit,pathWalk⟩

theorem Tree.path_of_seen {edge : Graph n} {labels : Labels n} {root target : Fin n}
    (tree : Tree edge root labels) (seen : labels.seen target = true) :
    ∃ path, labels.path root target = some path ∧ Walk (PathStep edge labels) root path target := by
  cases marked : labels.get target with
  | none => simp [Labels.seen,marked] at seen
  | some label =>
    unfold Labels.path Labels.level
    simp only [marked,Option.map_some,Option.getD_some]
    exact unwind_valid tree _ marked (Nat.lt_succ_self _) (.nil _)

private theorem Walk.level_edges {edge : Graph n} {labels : Labels n} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk (PathStep edge labels) u arcs v) {arc : Arc n} (used : arc ∈ arcs) :
    labels.level u ≤ labels.level arc.1 := by
  induction walk with
  | nil => contradiction
  | cons link _ ih =>
    rcases List.mem_cons.mp used with rfl | inner
    · exact Nat.le_refl _
    · have le := ih inner
      have step := link.2
      omega

theorem Walk.nodup {edge : Graph n} {labels : Labels n} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk (PathStep edge labels) u arcs v) : arcs.Nodup := by
  induction walk with
  | nil => exact List.nodup_nil
  | cons link tail ih =>
    refine List.nodup_cons.mpr ⟨fun used => ?_,ih⟩
    have le := tail.level_edges used
    have step := link.2
    simp at le
    omega

theorem Walk.no_reverse {edge : Graph n} {labels : Labels n} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk (PathStep edge labels) u arcs v) {i j : Fin n} (used : (i,j) ∈ arcs) :
    (j,i) ∉ arcs := by
  intro back
  have forward := (walk.edges (i,j) used).2
  have reverse := (walk.edges (j,i) back).2
  simp at forward reverse
  omega

theorem Walk.path_length {edge : Graph n} {labels : Labels n} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk (PathStep edge labels) u arcs v) : labels.level u + arcs.length = labels.level v := by
  induction walk with
  | nil => rfl
  | cons link _ ih =>
    have step := link.2
    simp only [List.length_cons]
    omega

theorem Walk.mapRelation {r s : Fin n → Fin n → Prop} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk r u arcs v) (implies : ∀ {i j}, r i j → s i j) : Walk s u arcs v := by
  induction walk with
  | nil => exact .nil _
  | cons step _ ih => exact .cons (implies step) ih

private theorem Walk.vertices_nodup {edge : Graph n} {labels : Labels n} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk (PathStep edge labels) u arcs v) : (u :: arcs.map Prod.snd).Nodup := by
  induction walk with
  | nil => simp
  | @cons first second last rest step tail ih =>
    refine List.nodup_cons.mpr ⟨?_,ih⟩
    intro used
    obtain ⟨arc,listed,same⟩ := List.mem_map.mp used
    have firstEdge := Walk.cons step tail
    have lower := firstEdge.level_edges listed
    have raises := (firstEdge.edges arc listed).2
    rw [same] at raises
    omega

theorem Walk.length_lt {edge : Graph n} {labels : Labels n} {u v : Fin n} {arcs : List (Arc n)}
    (walk : Walk (PathStep edge labels) u arcs v) : arcs.length < n := by
  have count := nodup_length_of_subset _ (List.finRange n) walk.vertices_nodup (fun i _ => all_listed i)
  exact Nat.lt_of_succ_le (by simpa using count)

theorem Tree.root_level {edge : Graph n} {root : Fin n} {labels : Labels n} (tree : Tree edge root labels) :
    labels.level root = 0 := by simp [Labels.level,tree.rootLabel]

/-- FIFO labels at discovered vertices are lower bounds on all walk lengths. -/
theorem search_level_le (edge : Graph n) (root : Fin n) (stop : Nat)
    {v : Fin n} (seen : (search edge root stop).seen v = true)
    {arcs : List (Arc n)} (walk : Walk (fun i j => edge i j = true) root arcs v) :
    (search edge root stop).level v ≤ arcs.length := by
  let labels := search edge root stop
  obtain ⟨tree,_,bound⟩ := search_full_spec edge root stop
  obtain ⟨cap,near⟩ := bound.ceiling
  have rootSeen : labels.seen root = true := by simp [labels,Labels.seen,tree.rootLabel]
  have estimate := walk.score_le (fun i => if labels.seen i then labels.level i else cap) near
  have seenV : labels.seen v = true := seen
  have levelZero : labels.level root = 0 := tree.root_level
  simpa only [if_pos seenV,if_pos rootSeen,levelZero,Nat.zero_add] using estimate

theorem search_path_shortest (edge : Graph n) (root target : Fin n) (stop : Nat)
    (seen : (search edge root stop).seen target = true) :
    ∃ path, (search edge root stop).path root target = some path ∧
      Walk (fun i j => edge i j = true) root path target ∧
      ∀ other, Walk (fun i j => edge i j = true) root other target → path.length ≤ other.length := by
  have tree := (search_spec edge root stop).1
  obtain ⟨path,valid,walk⟩ := tree.path_of_seen seen
  refine ⟨path,valid,walk.mapRelation (fun edge => edge.1),fun other competing => ?_⟩
  have eq := walk.path_length
  rw [tree.root_level,Nat.zero_add] at eq
  exact eq ▸ search_level_le edge root stop seen competing

/-- Unreachable vertices receive the ceiling n. A finite shortest path has length less than n. -/
def distance (edge : Graph n) (root target : Fin n) : Nat :=
  let labels := search edge root n
  if labels.seen target then labels.level target else n

private theorem search_all (edge : Graph n) (root : Fin n) : (search edge root n).seenAt n = false := by
  simp [Labels.seenAt,Vector.getD,Array.getD,getElem?_def,(search edge root n).size_toArray]

theorem distance_le_size (edge : Graph n) (root target : Fin n) : distance edge root target ≤ n := by
  unfold distance
  dsimp only
  split
  · rename_i seen
    have tree := (search_spec edge root n).1
    obtain ⟨path,_,walk⟩ := tree.path_of_seen seen
    have length := walk.path_length
    rw [tree.root_level,Nat.zero_add] at length
    exact Nat.le_of_lt (length ▸ walk.length_lt)
  · exact Nat.le_refl _

theorem distance_root (edge : Graph n) (root : Fin n) : distance edge root root = 0 := by
  have tree := (search_spec edge root n).1
  have seen : (search edge root n).seen root = true := by simp [Labels.seen,tree.rootLabel]
  simp [distance,seen,tree.root_level]

theorem distance_le_walk (edge : Graph n) {root target : Fin n} {arcs : List (Arc n)}
    (walk : Walk (fun i j => edge i j = true) root arcs target) :
    distance edge root target ≤ arcs.length := by
  have reachable {i j : Fin n} {p : List (Arc n)}
      (path : Walk (fun i j => edge i j = true) i p j) (reach : Reachable edge root i) :
      Reachable edge root j := by
    induction path with
    | nil => exact reach
    | cons edge _ ih => exact ih (.step reach edge)
  have seen := (search_reached_exact edge root n (search_all edge root) target).mpr (reachable walk .root)
  simpa only [distance,if_pos seen] using search_level_le edge root n seen walk

theorem distance_has_walk (edge : Graph n) {root target : Fin n} (finite : distance edge root target < n) :
    ∃ arcs, Walk (fun i j => edge i j = true) root arcs target ∧ arcs.length = distance edge root target := by
  have tree := (search_spec edge root n).1
  by_cases seen : (search edge root n).seen target = true
  · obtain ⟨path,_,walk⟩ := tree.path_of_seen seen
    have eq := walk.path_length
    rw [tree.root_level,Nat.zero_add] at eq
    exact ⟨path,walk.mapRelation (fun link => link.1),by simpa only [distance,if_pos seen] using eq⟩
  · simp [distance,seen] at finite

theorem distance_edge (edge : Graph n) (root : Fin n) {i j : Fin n} (adjacent : edge i j = true) :
    distance edge root j ≤ distance edge root i+1 := by
  by_cases reached : distance edge root i < n
  · obtain ⟨path,walk,length⟩ := distance_has_walk edge reached
    have near := distance_le_walk edge (walk.append (.cons adjacent (.nil j)))
    simpa [length] using near
  · have above := Nat.le_of_not_lt reached
    exact Nat.le_succ_of_le (Nat.le_trans (distance_le_size edge root j) above)

theorem search_level_eq_distance (edge : Graph n) (root : Fin n) (stop : Nat) {target : Fin n}
    (seen : (search edge root stop).seen target = true) :
    (search edge root stop).level target = distance edge root target := by
  have tree := (search_spec edge root stop).1
  obtain ⟨path,_,walk⟩ := tree.path_of_seen seen
  have eq := walk.path_length
  rw [tree.root_level,Nat.zero_add] at eq
  have bound := distance_le_walk edge (walk.mapRelation (fun link => link.1))
  have finite : distance edge root target < n := Nat.lt_of_le_of_lt bound walk.length_lt
  obtain ⟨other,competes,length⟩ := distance_has_walk edge finite
  exact Nat.le_antisymm (length ▸ search_level_le edge root stop seen competes) (eq ▸ bound)

theorem Tree.step_seen {edge : Graph n} {root : Fin n} {labels : Labels n} (tree : Tree edge root labels)
    {v : Fin n} {arcs : List (Arc n)} (walk : Walk (PathStep edge labels) root arcs v)
    {i j : Fin n} (used : (i,j) ∈ arcs) : labels.seen i = true ∧ labels.seen j = true := by
  have seenRoot : labels.seen root = true := by simp [Labels.seen,tree.rootLabel]
  have along {start finish : Fin n} {path : List (Arc n)}
      (walk : Walk (PathStep edge labels) start path finish) (seenStart : labels.seen start = true)
      (used : (i,j) ∈ path) : labels.seen i = true ∧ labels.seen j = true := by
    induction walk with
    | nil => contradiction
    | @cons a b c rest step tail ih =>
      have seenNext : labels.seen b = true := by
        cases hit : labels.get b with
        | none =>
          have level := step.2
          simp [Labels.level,hit] at level
        | some label => simp [Labels.seen,hit]
      rcases List.mem_cons.mp used with eq | later
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact ⟨seenStart,seenNext⟩
      · exact ih seenNext later
  exact along walk seenRoot used


private theorem scan_filter (edge : Graph n) (neighbors : Fin n → Fin n → Bool)
    (support : ∀ u v, edge u v = true → neighbors u v = true)
    (u : Fin n) (depth : Nat) (vertices : List (Fin n)) (state : State n) :
    scan edge u depth (vertices.filter (neighbors u)) state = scan edge u depth vertices state := by
  induction vertices generalizing state with
  | nil => rfl
  | cons v rest ih =>
    cases h : neighbors u v
    · have off : edge u v = false := Bool.eq_false_iff.mpr fun on => by
        have hit := support u v on
        simp [h] at hit
      simp [List.filter_cons,h,scan,off,ih]
    · simp [List.filter_cons,h,scan,ih]

private def visitNeighbors (edge : Graph n) (sink : Nat) (neighbors : Fin n → List (Fin n)) :
    Nat → State n → Labels n
  | 0, state => state.labels
  | fuel+1, state =>
    match state.pending.pop with
    | none => state.labels
    | some (u,rest) =>
      if u.val == sink then state.labels else
        visitNeighbors edge sink neighbors fuel
          (scan edge u (state.labels.level u) (neighbors u) ⟨state.labels,rest⟩)

private theorem visitNeighbors_exact (edge : Graph n) (sink : Nat)
    (adjacent : Fin n → List (Fin n)) (neighbors : Fin n → Fin n → Bool)
    (exactList : ∀ u, adjacent u = (List.finRange n).filter (neighbors u))
    (support : ∀ u v, edge u v = true → neighbors u v = true)
    (fuel : Nat) (state : State n) :
    visitNeighbors edge sink adjacent fuel state = visit edge sink (List.finRange n) fuel state := by
  induction fuel generalizing state with
  | zero => rfl
  | succ fuel ih =>
    simp only [visitNeighbors,visit]
    cases h : state.pending.pop with
    | none => rfl
    | some pair =>
      obtain ⟨u,rest⟩ := pair
      by_cases stop : (u.val == sink) = true
      · simp [stop]
      · simp only [if_neg stop,exactList,scan_filter edge neighbors support,ih]

/-- Traverse precomputed neighbors in the same vertex order as the full scan. -/
def searchNeighbors (edge : Graph n) (root : Fin n) (sink : Nat)
    (neighbors : Fin n → List (Fin n)) : Labels n :=
  visitNeighbors edge sink neighbors n ⟨start root,⟨[root],[]⟩⟩

theorem searchNeighbors_exact (edge : Graph n) (root : Fin n) (sink : Nat)
    (adjacent : Fin n → List (Fin n)) (neighbors : Fin n → Fin n → Bool)
    (exactList : ∀ u, adjacent u = (List.finRange n).filter (neighbors u))
    (support : ∀ u v, edge u v = true → neighbors u v = true) :
    searchNeighbors edge root sink adjacent = search edge root sink :=
  visitNeighbors_exact edge sink adjacent neighbors exactList support _ _

end CVLab.FiniteReachability

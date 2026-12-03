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
        let depth := ((state.labels.get u).map Label.depth).getD 0
        visit edge sink vertices fuel (scan edge u depth vertices ⟨state.labels,rest⟩)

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
  ∀ u ∈ done, ∀ {v}, edge u v = true → labels.seen v = true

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
  exact scanned u listed link

private theorem visit_spec (edge : Graph n) (root : Fin n) (sink : Nat) (fuel : Nat)
    {done : List (Fin n)} {state : State n} (measure : done.length + fuel = n)
    (stateTree : Tree edge root state.labels) (inventory : Inventory done state)
    (scanned : Scanned edge done state.labels) :
    let result := visit edge sink (List.finRange n) fuel state
    Tree edge root result ∧ (result.seenAt sink = false → Closed edge result) := by
  induction fuel generalizing done state with
  | zero =>
    refine ⟨stateTree,fun _ => scanned.closed inventory ?_⟩
    have bound : (done ++ state.pending.items).length ≤ n := by
      simpa only [List.length_finRange] using
        nodup_length_of_subset _ (List.finRange n) inventory.unique (fun v _ => all_listed v)
    have size : state.pending.items.length = 0 := by
      simp only [List.length_append] at bound
      omega
    exact List.length_eq_zero_iff.mp size
  | succ fuel ih =>
    unfold visit
    split
    · rename_i noPending
      exact ⟨stateTree,fun _ => scanned.closed inventory (Queue.pop_none noPending)⟩
    · rename_i next rest popped
      have items := Queue.pop_some popped
      have discovered : state.labels.seen next = true :=
        (inventory.exactSeen next).mpr (by simp [items])
      split
      · rename_i sinkHere
        have sameSink := beq_iff_eq.mp sinkHere
        refine ⟨stateTree,fun no => False.elim ?_⟩
        rw [← sameSink,Labels.seenAt_val,discovered] at no
        contradiction
      · let shorter : State n := ⟨state.labels,rest⟩
        have maintained : Inventory (done ++ [next]) shorter := by
          refine ⟨?_,fun v => ?_⟩
          · simpa [shorter,items,List.append_assoc] using inventory.unique
          · simpa [shorter,items,List.append_assoc] using inventory.exactSeen v
        cases found : state.labels.get next with
        | none => simp [Labels.seen,found] at discovered
        | some mark =>
          let following := scan edge next mark.depth (List.finRange n) shorter
          have checked : Scanned edge (done ++ [next]) following.labels := by
            intro u used v link
            rcases List.mem_append.mp used with previous | here
            · exact Extends.seen (scan_extends edge next mark.depth _ shorter) (scanned u previous link)
            · obtain rfl := List.mem_singleton.mp here
              exact scan_neighbors edge u mark.depth _ shorter (all_listed v) link
          have step := ih (done := done ++ [next]) (state := following) (by simp at *; omega)
            (scan_tree _ found stateTree) (scan_inventory edge next mark.depth _ maintained) checked
          simpa only [found,Option.map_some,Option.getD_some,following,shorter] using step

theorem search_spec (edge : Graph n) (root : Fin n) (sink : Nat) :
    Tree edge root (search edge root sink) ∧
      ((search edge root sink).seenAt sink = false → Closed edge (search edge root sink)) := by
  apply visit_spec (done := [])
  · simp
  · exact start_tree edge root
  · refine ⟨by simp [Queue.items],fun v => ?_⟩
    by_cases hit : root = v
    · simp [Labels.seen,start,Queue.items,hit]
    · simp only [Labels.seen,start,Queue.items,get_put,if_neg hit]
      simp [Ne.symm hit,Vector.get,Vector.getElem_replicate]
  · intro v absent
    contradiction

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

def Labels.level (labels : Labels n) (v : Fin n) : Nat := ((labels.get v).map Label.depth).getD 0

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

end CVLab.FiniteReachability

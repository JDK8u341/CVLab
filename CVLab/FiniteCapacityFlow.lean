import Init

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

private def Network.write (net : Network) (i j value : Nat) : Network :=
  ⟨net.rows.modify i (fun row => row.setIfInBounds j value)⟩

structure Search where
  parents : Array (Option Nat)

def Search.reached (search : Search) (vertex : Nat) : Bool :=
  (search.parents[vertex]?.getD none).isSome

/-- Discover each vertex once. If the sink is unreached, the search exhausts the reachable set. -/
def Network.search (net : Network) (source sink : Nat) : Search := Id.run do
  let mut parents := (Array.replicate net.size none).setIfInBounds source (some source)
  let mut queue := #[source]
  for front in [:net.size] do
    let some u := queue[front]? | break
    if u == sink then break
    for v in [:net.size] do
      if (parents[v]?.getD none).isNone && 0 < net.capacity u v then
        parents := parents.setIfInBounds v (some u)
        queue := queue.push v
  return ⟨parents⟩

private def pathBack (parents : Array (Option Nat)) (source : Nat) :
    Nat → Nat → List Arc → Option (List Arc)
  | 0, _, _ => none
  | fuel+1, vertex, path =>
    if vertex == source then some path else
      match parents[vertex]?.getD none with
      | none => none
      | some parent => pathBack parents source fuel parent ((parent,vertex)::path)

def Search.path (search : Search) (source sink : Nat) : Option (List Arc) :=
  pathBack search.parents source search.parents.size sink []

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

private def Network.augment (net : Network) (amount : Nat) (path : List Arc) : Network :=
  path.foldl (fun residual arc =>
    let forward := residual.debit amount arc
    forward.write arc.2 arc.1 (forward.capacity arc.2 arc.1 + amount)) net

structure Result where
  residual : Network
  cut : Search
  augmentations : Nat

/-- Shortest residual paths with a graph-size bound on augmentations. -/
def Network.saturate (initial : Network) (source sink : Nat) : Option Result := Id.run do
  let mut net := initial
  for round in [:initial.size^3+1] do
    let search := net.search source sink
    if !search.reached sink then return some ⟨net,search,round⟩
    let some path := search.path source sink | return none
    let amount := net.bottleneck path
    if amount == 0 then return none
    net := net.augment amount path
  return none

end CVLab.FiniteCapacityFlow

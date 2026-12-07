import CVLab.HighLifeBridgeEndpoints

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

open CVLab.FiniteReachability

variable {k n m b : Nat}

/-- A complete relation from each listed source to each listed target. -/
structure BridgeProduct (n m : Nat) where
  sources : List (Fin n)
  targets : List (Fin m)

def BridgeProduct.edges (r : BridgeProduct n m) : List (Fin n × Fin m) :=
  r.sources.flatMap fun x => r.targets.map fun y => (x,y)

@[simp] theorem BridgeProduct.mem_edges (r : BridgeProduct n m) (x : Fin n) (y : Fin m) :
    (x,y) ∈ r.edges ↔ x ∈ r.sources ∧ y ∈ r.targets := by
  constructor
  · intro present
    obtain ⟨s,source,rest⟩ := List.mem_flatMap.mp present
    obtain ⟨t,target,same⟩ := List.mem_map.mp rest
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
    exact ⟨source,target⟩
  · rintro ⟨source,target⟩
    exact List.mem_flatMap.mpr ⟨x,source,List.mem_map.mpr ⟨y,target,rfl⟩⟩

private def BridgeProduct.enter (r : BridgeProduct k k) (base : ClosedView k) (x : Fin k) : Bool :=
  r.sources.any (base.reaches x)

private def BridgeProduct.leave (r : BridgeProduct k k) (base : ClosedView k) (y : Fin k) : Bool :=
  r.targets.any fun x => base.reaches x y

private def BridgeProduct.step (r s : BridgeProduct k k) (base : ClosedView k) : Bool :=
  r.targets.any fun x => s.enter base x

private def productSteps (base : ClosedView k) (groups : Vector (BridgeProduct k k) b) : List (Clause (Fin b)) :=
  (List.finRange b).flatMap fun i => (List.finRange b).filterMap fun j =>
    if (groups.get i).step (groups.get j) base then some (.arrow i j) else none

private theorem productSteps_exact (base : ClosedView k) (groups : Vector (BridgeProduct k k) b)
    (i j : Fin b) :
    .arrow i j ∈ productSteps base groups ↔
      ∃ x ∈ (groups.get i).targets, ∃ y ∈ (groups.get j).sources, base.reaches x y = true := by
  have stepExact (a c : Fin b) : (groups.get a).step (groups.get c) base = true ↔
      ∃ x ∈ (groups.get a).targets, ∃ y ∈ (groups.get c).sources, base.reaches x y = true := by
    simp [BridgeProduct.step,BridgeProduct.enter,List.any_eq_true]
  constructor
  · intro present
    obtain ⟨a,_,row⟩ := List.mem_flatMap.mp present
    obtain ⟨c,_,hit⟩ := List.mem_filterMap.mp row
    split at hit
    · rename_i connects
      obtain ⟨rfl,rfl⟩ := Clause.arrow.inj (Option.some.inj hit)
      exact (stepExact a c).mp connects
    · contradiction
  · intro witnesses
    exact List.mem_flatMap.mpr ⟨i,mem_finRange i,List.mem_filterMap.mpr
      ⟨j,mem_finRange j,if_pos ((stepExact i j).mpr witnesses)⟩⟩

/-- Each complete product has one auxiliary vertex, even when its expansion is large. -/
structure ProductIndex (k b : Nat) where
  base : ClosedView k
  groups : Vector (BridgeProduct k k) b
  private links : View b
  private exactLinks : ∀ i j, links.read i j = true ↔ Between (productSteps base groups) i j

def ProductIndex.build (base : ClosedView k) (groups : List (BridgeProduct k k)) :
    ProductIndex k groups.length :=
  let entries : Vector (BridgeProduct k k) groups.length := ⟨groups.toArray,by simp⟩
  let steps := productSteps base entries
  ⟨base,entries,.dense (summarize steps id).paths,summarize_reaches steps id⟩

def ProductIndex.linkBits (p : ProductIndex k b) : Nat := p.links.bits

theorem ProductIndex.build_linkBits (base : ClosedView k) (groups : List (BridgeProduct k k)) :
    (ProductIndex.build base groups).linkBits = groups.length*groups.length := rfl

private def ProductIndex.link (p : ProductIndex k b) (i j : Fin b) : Bool := p.links.read i j

private theorem ProductIndex.link_refl (p : ProductIndex k b) (i : Fin b) : p.link i i = true :=
  (p.exactLinks i i).mpr .refl

private theorem ProductIndex.link_trans (p : ProductIndex k b) {i j l : Fin b}
    (first : p.link i j = true) (second : p.link j l = true) : p.link i l = true :=
  (p.exactLinks i l).mpr (((p.exactLinks i j).mp first).trans ((p.exactLinks j l).mp second))

private theorem ProductIndex.link_step (p : ProductIndex k b) (i j : Fin b) {x y : Fin k}
    (out : x ∈ (p.groups.get i).targets) (entry : y ∈ (p.groups.get j).sources)
    (path : p.base.reaches x y = true) : p.link i j = true :=
  (p.exactLinks i j).mpr (.step .refl ((productSteps_exact p.base p.groups i j).mpr ⟨x,out,y,entry,path⟩))

/-- The entry lists are read once for a source. An exit is checked only if its group is reachable. -/
def ProductIndex.reaches (p : ProductIndex k b) (x y : Fin k) : Bool :=
  if p.base.reaches x y then true
  else
    let entries := Vector.ofFn fun i => (p.groups.get i).enter p.base x
    if (List.finRange b).any entries.get then
      let exits := p.links.act true entries
      (List.finRange b).any fun j => exits.get j && (p.groups.get j).leave p.base y
    else false

theorem ProductIndex.reaches_true (p : ProductIndex k b) (x y : Fin k) :
    p.reaches x y = true ↔ p.base.reaches x y = true ∨ ∃ i j,
      (∃ s ∈ (p.groups.get i).sources, p.base.reaches x s = true) ∧
      p.links.read i j = true ∧
      (∃ t ∈ (p.groups.get j).targets, p.base.reaches t y = true) := by
  let entries := Vector.ofFn fun i => (p.groups.get i).enter p.base x
  have entryExact (i : Fin b) : entries.get i = true ↔
      ∃ s ∈ (p.groups.get i).sources, p.base.reaches x s = true := by
    simp [entries,Vector.get,BridgeProduct.enter,List.any_eq_true]
  have gateExact : (List.finRange b).any entries.get = true ↔ ∃ i, entries.get i = true := by
    simp [List.any_eq_true,mem_finRange]
  by_cases direct : p.base.reaches x y = true
  · simp [ProductIndex.reaches,direct]
  change (if p.base.reaches x y then true else if (List.finRange b).any entries.get then
    (List.finRange b).any (fun j => (p.links.act true entries).get j && (p.groups.get j).leave p.base y)
    else false) = true ↔ _
  rw [if_neg direct]
  simp only [direct,Bool.false_eq_true,false_or,← entryExact]
  by_cases on : (List.finRange b).any entries.get = true
  · simp only [if_pos on,List.any_eq_true,mem_finRange,true_and,Bool.and_eq_true_iff,
      View.act_reverse,BridgeProduct.leave]
    constructor
    · rintro ⟨j,⟨i,path,entry⟩,exit⟩
      exact ⟨i,j,entry,path,exit⟩
    · rintro ⟨i,j,entry,path,exit⟩
      exact ⟨j,⟨i,path,entry⟩,exit⟩
  · simp only [if_neg on,Bool.false_eq_true,false_iff]
    rintro ⟨i,_,entry,_,_⟩
    exact on (gateExact.mpr ⟨i,entry⟩)

theorem ProductIndex.contains (p : ProductIndex k b) {x y : Fin k}
    (path : p.base.reaches x y = true) : p.reaches x y = true :=
  (p.reaches_true x y).mpr (.inl path)

theorem ProductIndex.contains_product (p : ProductIndex k b) (i : Fin b) {x y : Fin k}
    (source : x ∈ (p.groups.get i).sources) (target : y ∈ (p.groups.get i).targets) :
    p.reaches x y = true :=
  (p.reaches_true x y).mpr (.inr ⟨i,i,⟨x,source,p.base.refl x⟩,p.link_refl i,⟨y,target,p.base.refl y⟩⟩)

theorem ProductIndex.trans (p : ProductIndex k b) {x y z : Fin k}
    (first : p.reaches x y = true) (second : p.reaches y z = true) : p.reaches x z = true := by
  apply (p.reaches_true x z).mpr
  rcases (p.reaches_true x y).mp first with xy | ⟨i,j,enter,ij,⟨t,target,ty⟩⟩ <;>
    rcases (p.reaches_true y z).mp second with yz | ⟨a,c,⟨s,source,ys⟩,ac,leave⟩
  · exact .inl (p.base.trans xy yz)
  · exact .inr ⟨a,c,⟨s,source,p.base.trans xy ys⟩,ac,leave⟩
  · exact .inr ⟨i,j,enter,ij,⟨t,target,p.base.trans ty yz⟩⟩
  · exact .inr ⟨i,c,enter,p.link_trans (p.link_trans ij (p.link_step j a target source
      (p.base.trans ty ys))) ac,leave⟩

/-- Inside a complete product, choices of source and target are independent.
This permits a connector witness between two products to be reused by any incident path. -/
theorem ProductIndex.least (p : ProductIndex k b) (read : Fin k → Fin k → Bool)
    (trans : ∀ {x y z}, read x y = true → read y z = true → read x z = true)
    (old : ∀ {x y}, p.base.reaches x y = true → read x y = true)
    (added : ∀ i x y, x ∈ (p.groups.get i).sources → y ∈ (p.groups.get i).targets → read x y = true)
    {x y : Fin k} (path : p.reaches x y = true) : read x y = true := by
  have through {i j : Fin b} (walk : Between (productSteps p.base p.groups) i j) :
      ∀ s ∈ (p.groups.get i).sources, ∀ t ∈ (p.groups.get j).targets, read s t = true := by
    induction walk with
    | refl => exact fun s hs t ht => added _ s t hs ht
    | @step a c before link ih =>
      intro s source t target
      obtain ⟨u,out,v,entry,connect⟩ := (productSteps_exact p.base p.groups a c).mp link
      exact trans (ih s source u out) (trans (old connect) (added c v t entry target))
  rcases (p.reaches_true x y).mp path with previous | ⟨i,j,⟨s,source,xs⟩,walk,⟨t,target,ty⟩⟩
  · exact old previous
  · exact trans (trans (old xs) (through ((p.exactLinks i j).mp walk) s source t target)) (old ty)

@[simp] theorem ProductIndex.build_group (base : ClosedView k) (groups : List (BridgeProduct k k))
    (i : Fin groups.length) : (ProductIndex.build base groups).groups.get i = groups[i.val] := by
  simp [ProductIndex.build,Vector.get]

theorem ProductIndex.build_contains (base : ClosedView k) (groups : List (BridgeProduct k k))
    {group : BridgeProduct k k} (present : group ∈ groups) {x y : Fin k}
    (source : x ∈ group.sources) (target : y ∈ group.targets) :
    (ProductIndex.build base groups).reaches x y = true := by
  obtain ⟨j,bound,same⟩ := List.mem_iff_getElem.mp present
  apply (ProductIndex.build base groups).contains_product ⟨j,bound⟩
  · simpa only [ProductIndex.build_group,same] using source
  · simpa only [ProductIndex.build_group,same] using target

theorem ProductIndex.build_least (base : ClosedView k) (groups : List (BridgeProduct k k))
    (read : Fin k → Fin k → Bool)
    (trans : ∀ {x y z}, read x y = true → read y z = true → read x z = true)
    (old : ∀ {x y}, base.reaches x y = true → read x y = true)
    (added : ∀ r ∈ groups, ∀ x y, x ∈ r.sources → y ∈ r.targets → read x y = true)
    {x y : Fin k} (path : (ProductIndex.build base groups).reaches x y = true) : read x y = true := by
  apply (ProductIndex.build base groups).least read trans old _ path
  intro i
  rw [ProductIndex.build_group]
  exact added _ (List.getElem_mem _)

/-- Reuse a compiled occurrence relation as the base of another step. Occurrence closure
has no pins of its own. -/
def ProductIndex.pathBoundary (p : ProductIndex k b) : ClosedView k where
  conflict := false
  positive := fun _ => false
  negative := fun _ => false
  reaches := p.reaches
  refl := fun i => p.contains (p.base.refl i)
  trans := p.trans
  propagateOn := by simp
  propagateOff := by simp

/-- Staging product compilation preserves all reads at the original ordinal positions. -/
theorem ProductIndex.build_append (base : ClosedView k) (first added : List (BridgeProduct k k)) :
    (ProductIndex.build (ProductIndex.build base first).pathBoundary added).reaches =
      (ProductIndex.build base (first ++ added)).reaches := by
  let before := ProductIndex.build base first
  let next := ProductIndex.build before.pathBoundary added
  let together := ProductIndex.build base (first ++ added)
  funext x y
  apply Bool.eq_iff_iff.mpr
  change next.reaches x y = true ↔ together.reaches x y = true
  constructor
  · apply ProductIndex.build_least before.pathBoundary added together.reaches together.trans
    · intro i j link
      exact ProductIndex.build_least base first together.reaches together.trans together.contains
        (fun _ listed _ _ => ProductIndex.build_contains base (first ++ added) (List.mem_append.mpr (.inl listed))) link
    · intro r listed i j
      exact ProductIndex.build_contains base (first ++ added) (List.mem_append.mpr (.inr listed))
  · apply ProductIndex.build_least base (first ++ added) next.reaches next.trans
      (fun old => next.contains (before.contains old))
    intro r present i j source target
    rcases List.mem_append.mp present with inFirst | inAdded
    · exact next.contains (ProductIndex.build_contains base first inFirst source target)
    · exact ProductIndex.build_contains before.pathBoundary added inAdded source target

/-- The product implementation has the same readout as the fully expanded arrow list. -/
theorem ProductIndex.expanded_exact (base : ClosedView k) (groups : List (BridgeProduct k k)) :
    (ProductIndex.build base groups).reaches = (compile base (groups.flatMap BridgeProduct.edges)).reaches := by
  let p := ProductIndex.build base groups
  let arrows := groups.flatMap BridgeProduct.edges
  let q := compile base arrows
  have edgeAt (i : Fin arrows.length) : q.edges.get i = arrows[i.val] := by
    simp [q,compile,Vector.get]
  funext x y
  apply Bool.eq_iff_iff.mpr
  change p.reaches x y = true ↔ q.reaches x y = true
  constructor
  · apply p.least q.reaches q.trans q.contains
    intro i s t source target
    have inGroup : p.groups.get i ∈ groups := by
      rw [ProductIndex.build_group]
      exact List.getElem_mem _
    have member : (s,t) ∈ arrows :=
      List.mem_flatMap.mpr ⟨p.groups.get i,inGroup,((p.groups.get i).mem_edges s t).mpr ⟨source,target⟩⟩
    obtain ⟨j,bound,same⟩ := List.mem_iff_getElem.mp member
    have included := q.inserted ⟨j,bound⟩
    simpa only [edgeAt,same] using included
  · apply q.least p.reaches p.trans p.contains
    intro i
    have member : q.edges.get i ∈ arrows := by
      rw [edgeAt]
      exact List.getElem_mem _
    obtain ⟨group,hgroup,edge⟩ := List.mem_flatMap.mp member
    obtain ⟨j,bound,same⟩ := List.mem_iff_getElem.mp hgroup
    have sits : p.groups.get ⟨j,bound⟩ = group := by simpa [p] using same
    have both := (group.mem_edges (q.edges.get i).1 (q.edges.get i).2).mp edge
    exact p.contains_product ⟨j,bound⟩ (by simpa [sits] using both.1) (by simpa [sits] using both.2)

/-- The two directions keep their source and target ordinal types. -/
structure BridgeProducts (n m : Nat) where
  forward : List (BridgeProduct n m)
  backward : List (BridgeProduct m n)

def BridgeProducts.expanded (p : BridgeProducts n m) : BridgeList n m :=
  ⟨p.forward.flatMap BridgeProduct.edges,p.backward.flatMap BridgeProduct.edges⟩

private def BridgeProduct.map (r : BridgeProduct n m) (source : Fin n → Fin k) (target : Fin m → Fin k) :
    BridgeProduct k k :=
  ⟨r.sources.map source,r.targets.map target⟩

private theorem BridgeProduct.edges_map (r : BridgeProduct n m) (source : Fin n → Fin k) (target : Fin m → Fin k) :
    (r.map source target).edges = r.edges.map (fun (x,y) => (source x,target y)) := by
  simp [BridgeProduct.edges,BridgeProduct.map,List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

def BridgeProducts.groups (p : BridgeProducts n m) : List (BridgeProduct (n+m) (n+m)) :=
  p.forward.map (fun r => r.map (Fin.castAdd m) (Fin.natAdd n)) ++
    p.backward.map (fun r => r.map (Fin.natAdd n) (Fin.castAdd m))

theorem BridgeProducts.groups_length (p : BridgeProducts n m) :
    p.groups.length = p.forward.length+p.backward.length := by simp [groups]

theorem BridgeProducts.groups_edges (p : BridgeProducts n m) :
    p.groups.flatMap BridgeProduct.edges = p.expanded.edges := by
  simp [groups,expanded,BridgeList.edges,List.flatMap_append,List.flatMap_map,List.map_flatMap,
    BridgeProduct.edges_map,Function.comp_def]

/-- Compile only the groups. The explicit occurrence expansion is needed only in the proof. -/
def BridgeProducts.compile (p : BridgeProducts n m) (left : ClosedView n) (right : ClosedView m) :
    ProductIndex (n+m) p.groups.length :=
  ProductIndex.build (left.separate right) p.groups

theorem BridgeProducts.compile_exact (p : BridgeProducts n m) (left : ClosedView n) (right : ClosedView m) :
    (p.compile left right).reaches = (p.expanded.compile left right).reaches := by
  unfold compile BridgeList.compile
  rw [ProductIndex.expanded_exact,p.groups_edges]

theorem BridgeProducts.least (p : BridgeProducts n m) (left : ClosedView n) (right : ClosedView m)
    (read : Fin (n+m) → Fin (n+m) → Bool)
    (trans : ∀ {x y z}, read x y = true → read y z = true → read x z = true)
    (onLeft : ∀ i j : Fin n, left.reaches i j = true → read (i.castAdd m) (j.castAdd m) = true)
    (onRight : ∀ i j : Fin m, right.reaches i j = true → read (i.natAdd n) (j.natAdd n) = true)
    (forward : ∀ i j, (i,j) ∈ p.expanded.forward → read (i.castAdd m) (j.natAdd n) = true)
    (backward : ∀ i j, (i,j) ∈ p.expanded.backward → read (i.natAdd n) (j.castAdd m) = true)
    {x y : Fin (n+m)} (path : (p.compile left right).reaches x y = true) : read x y = true := by
  rw [p.compile_exact] at path
  apply (p.expanded.compile left right).least read trans _ _ path
  · intro a b old
    change readSeparated left.reaches right.reaches a b = true at old
    induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp at old
    · exact onLeft _ _ old
    · exact onRight _ _ old
  · intro i
    have edgeAt : (p.expanded.compile left right).edges.get i = p.expanded.edges[i.val] := by
      simp [BridgeList.compile,BoundaryRectangles.compile,Vector.get]
    rw [edgeAt]
    have member : p.expanded.edges[i.val] ∈ p.expanded.edges := List.getElem_mem _
    change p.expanded.edges[i.val] ∈
      p.expanded.forward.map (fun (a,b) => (a.castAdd m,b.natAdd n)) ++
        p.expanded.backward.map (fun (a,b) => (a.natAdd n,b.castAdd m)) at member
    rcases List.mem_append.mp member with first | last
    · obtain ⟨⟨a,b⟩,listed,edge⟩ := List.mem_map.mp first
      rw [← edge]
      exact forward a b listed
    · obtain ⟨⟨a,b⟩,listed,edge⟩ := List.mem_map.mp last
      rw [← edge]
      exact backward a b listed

end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

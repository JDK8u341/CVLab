import CVLab.SeparatorBoundaryOrder

namespace CVLab.SeparatorTree

open Std

/-- Keep the ordered scope alongside the way it was extended during
preparation. Hand-built witnesses can specify just the scope. -/
inductive WitnessScope where
  | plain (sites : List Point)
  | grown (before added sites : List Point) (exact : sites = before ++ added)

def WitnessScope.sites : WitnessScope → List Point
  | .plain sites => sites
  | .grown _ _ sites _ => sites

def WitnessScope.leaf (sites : List Point) : WitnessScope :=
  .grown [] sites sites rfl

def WitnessScope.extend (left right : WitnessScope) : WitnessScope :=
  let added := right.sites.filter fun point => !left.sites.contains point
  .grown left.sites added (left.sites ++ added) rfl

theorem WitnessScope.extend_sites (left right : WitnessScope) :
    (left.extend right).sites = regionUnion left.sites right.sites := rfl

structure AddressIndex (sites : List Point) where
  private mk ::
  private members : TreeSet Point
  private exact : ∀ point, members.contains point = true ↔ point ∈ sites

def AddressIndex.ofList (sites : List Point) : AddressIndex sites :=
  ⟨TreeSet.ofList sites,fun _ => by simp only [TreeSet.contains_ofList,List.contains_iff_mem]⟩

private def AddressIndex.append (index : AddressIndex sites) (added : List Point) : AddressIndex (sites ++ added) :=
  ⟨index.members.insertMany added,fun point => by
    simp only [TreeSet.contains_insertMany_list,Bool.or_eq_true,index.exact,List.contains_iff_mem,List.mem_append,or_comm]⟩

private def AddressIndex.inside (index : AddressIndex sites) (items : List Point) : List Point :=
  items.filter index.members.contains

private def AddressIndex.outside (index : AddressIndex sites) (items : List Point) : List Point :=
  items.filter fun point => !index.members.contains point

private theorem AddressIndex.inside_exact (index : AddressIndex sites) (items : List Point) :
    index.inside items = SeparatorTree.restrict items sites := by
  apply List.filter_congr
  intro point _
  apply Bool.eq_iff_iff.mpr
  simp only [index.exact,List.contains_iff_mem]

private theorem AddressIndex.outside_exact (index : AddressIndex sites) (items : List Point) :
    index.outside items = items.filter (fun point => !sites.contains point) := by
  apply List.filter_congr
  intro point _
  change (!index.members.contains point) = (!sites.contains point)
  have eq : index.members.contains point = sites.contains point := by
    apply Bool.eq_iff_iff.mpr
    simp only [index.exact,List.contains_iff_mem]
  rw [eq]

private theorem AddressIndex.union_exact (index : AddressIndex sites) (items : List Point) :
    sites ++ index.outside items = regionUnion sites items :=
  congrArg (sites ++ ·) (index.outside_exact items)

private theorem union_eq {α : Type} (left right : List α) (first second : BEq α)
    [@LawfulBEq α first] [@LawfulBEq α second] :
    @regionUnion α first left right = @regionUnion α second left right := by
  unfold regionUnion
  congr 1
  apply List.filter_congr
  intro point _
  have eq : @List.contains α first left point = @List.contains α second left point := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
  rw [eq]

private structure IndexedScope (tree : SeparatorTree Point) where
  route : WitnessScope
  scope_eq : route.sites = tree.scope
  addresses : AddressIndex route.sites

private def IndexedScope.leaf (clause : LocalClause Point) : IndexedScope (.leaf clause) :=
  ⟨WitnessScope.leaf clause.sites,rfl,AddressIndex.ofList clause.sites⟩

private def IndexedScope.join (left : IndexedScope a) (right : IndexedScope b) : IndexedScope (.join a b) :=
  let added := left.addresses.outside right.route.sites
  let scope := left.route.sites ++ added
  ⟨.grown left.route.sites added scope rfl,by
    change scope = (SeparatorTree.join a b).scope
    rw [show scope = regionUnion left.route.sites right.route.sites from left.addresses.union_exact _,
      left.scope_eq,right.scope_eq]
    rw [SeparatorTree.scope]
    exact union_eq _ _ _ _,left.addresses.append added⟩

/-- A bottom-up preparation of the ordered scope and its membership
index at every node. Child scopes stay available when preparing ports. -/
inductive ScopePlan : (tree : SeparatorTree Point) → Type
  | leaf (clause : LocalClause Point) (index : IndexedScope (.leaf clause)) : ScopePlan (.leaf clause)
  | join (lo : ScopePlan left) (hi : ScopePlan right) (index : IndexedScope (.join left right)) :
      ScopePlan (.join left right)

private def ScopePlan.data : ScopePlan tree → IndexedScope tree
  | .leaf _ index | .join _ _ index => index

@[nospecialize] def ScopePlan.prepare : (tree : SeparatorTree Point) → ScopePlan tree
  | .leaf clause => .leaf clause (.leaf clause)
  | .join left right =>
    let lo := prepare left
    let hi := prepare right
    .join lo hi (lo.data.join hi.data)

def ScopePlan.geometry (plan : ScopePlan tree) : WitnessScope := plan.data.route

theorem ScopePlan.geometry_exact (plan : ScopePlan tree) : plan.geometry.sites = tree.scope :=
  plan.data.scope_eq

theorem ScopePlan.prepare_join_geometry (left right : SeparatorTree Point) :
    (prepare (.join left right)).geometry = (prepare left).geometry.extend (prepare right).geometry := by
  simp only [prepare,geometry,data,IndexedScope.join,WitnessScope.extend,AddressIndex.outside_exact]

def ScopePlan.restrict (plan : ScopePlan tree) (items : List Point) : List Point :=
  plan.data.addresses.inside items

theorem ScopePlan.restrict_exact (plan : ScopePlan tree) (items : List Point) :
    plan.restrict items = SeparatorTree.restrict items tree.scope := by
  unfold restrict
  rw [plan.data.addresses.inside_exact,plan.data.scope_eq]

private theorem eraseAddresses_mem (removed : List Point) (members : TreeSet Point) (point : Point) :
    point ∈ removed.foldl TreeSet.erase members ↔ point ∈ members ∧ point ∉ removed := by
  induction removed generalizing members with
  | nil => simp
  | cons first rest ih =>
    rw [List.foldl_cons,ih,TreeSet.mem_erase]
    simp only [compare_eq_iff_eq,List.mem_cons,not_or]
    have different : compare first point ≠ .eq ↔ point ≠ first :=
      ⟨fun apart same => apart (compare_eq_iff_eq.mpr same.symm),
        fun apart same => apart (compare_eq_iff_eq.mp same).symm⟩
    exact ⟨fun ⟨⟨apart,inSet⟩,later⟩ => ⟨inSet,different.mp apart,later⟩,
      fun ⟨inSet,apart,later⟩ => ⟨⟨different.mpr apart,inSet⟩,later⟩⟩

private structure LeftBoundary (boundary : List Point) (left : SeparatorTree Point) where
  keys : List Point
  exact : keys = SeparatorTree.restrict boundary left.scope
  index : AddressIndex keys
  order : BoundaryOrder keys
  dropped : Nat
  unchanged : dropped = 0 → keys = boundary

private def AddressIndex.projectLeft (index : AddressIndex boundary)
    (order : BoundaryOrder boundary)
    (left : ScopePlan a) (right : ScopePlan b)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a b).scope) :
    LeftBoundary boundary a :=
  let removed := index.inside (left.data.addresses.outside right.geometry.sites)
  have removal (point : Point) : point ∈ removed ↔ point ∈ boundary ∧ point ∈ b.scope ∧ point ∉ a.scope := by
    simp only [removed,AddressIndex.inside,AddressIndex.outside,List.mem_filter,Bool.not_eq_true',
      ← Bool.not_eq_true,index.exact,left.data.addresses.exact,
      ← show left.data.route.sites = a.scope from left.geometry_exact,right.geometry_exact]
    exact ⟨fun ⟨⟨r,n⟩,ext⟩ => ⟨ext,r,n⟩,fun ⟨ext,r,n⟩ => ⟨⟨r,n⟩,ext⟩⟩
  have survives (point : Point) : point ∈ boundary ∧ point ∉ removed ↔ point ∈ boundary ∧ point ∈ a.scope := by
    rw [removal point]
    constructor
    · rintro ⟨onBoundary,kept⟩
      rcases (mem_join_scope a b point).mp (within point onBoundary) with onLeft | onRight
      · exact ⟨onBoundary,onLeft⟩
      · exact ⟨onBoundary,Decidable.byContradiction fun missing => kept ⟨onBoundary,onRight,missing⟩⟩
    · exact fun ⟨onBoundary,onLeft⟩ => ⟨onBoundary,fun removed => removed.2.2 onLeft⟩
  if empty : removed.isEmpty then
    ⟨boundary,by
      symm
      apply List.filter_eq_self.mpr
      intro point listed
      have contained := ((survives point).mp ⟨listed,by simp [List.isEmpty_iff.mp empty]⟩).2
      exact (@List.contains_iff_mem Point instBEqOfDecidableEq _ _ _).mpr contained,index,order,0,fun _ => rfl⟩
  else
    have keysEq : boundary.filter (fun point => !removed.contains point) = left.restrict boundary := by
      rw [left.restrict_exact]
      apply List.filter_congr
      intro point listed
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem]
      exact ⟨fun stays => ((survives point).mp ⟨listed,stays⟩).2,
        fun used => ((survives point).mpr ⟨listed,used⟩).2⟩
    ⟨left.restrict boundary,left.restrict_exact _,
      ⟨removed.foldl TreeSet.erase index.members,fun point => by
        rw [← TreeSet.mem_iff_contains,eraseAddresses_mem,TreeSet.mem_iff_contains,index.exact,
          left.restrict_exact,mem_restrict]
        exact survives point⟩,keysEq ▸ order.remove removed,removed.length,by
        intro lengthZero
        exact (empty (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp lengthZero))).elim⟩

private def appendPorts (external added : List Point) : List Point :=
  if added.isEmpty then external else external ++ added

private theorem appendPorts_eq (external added : List Point) :
    appendPorts external added = external ++ added := by
  unfold appendPorts
  split
  · rename_i empty
    simp [List.isEmpty_iff.mp empty]
  · rfl

/-- Two ordered child interfaces and the shared bits still to choose. -/
structure ScopePlan.Ports (left right : SeparatorTree Point) (boundary : List Point) where
  lo : List Point
  hi : List Point
  free : List Point
  lo_eq : lo = childBoundary boundary left.scope right.scope
  hi_eq : hi = childBoundary boundary right.scope left.scope
  free_eq : free = (SeparatorTree.restrict left.scope right.scope).filter (fun point => !boundary.contains point)

def ScopePlan.ports (left : ScopePlan a) (right : ScopePlan b) (boundary : List Point) :
    Ports a b boundary :=
  let externalLeft := left.restrict boundary
  let externalRight := right.restrict boundary
  let sharedLeft := right.restrict left.geometry.sites
  let sharedRight := left.restrict right.geometry.sites
  ⟨externalLeft ++ (AddressIndex.ofList externalLeft).outside sharedLeft,
    externalRight ++ (AddressIndex.ofList externalRight).outside sharedRight,
    (AddressIndex.ofList boundary).outside sharedLeft,by
      rw [AddressIndex.union_exact]
      simp only [externalLeft,sharedLeft,restrict_exact,geometry_exact,childBoundary]
      exact union_eq _ _ _ _,by
      rw [AddressIndex.union_exact]
      simp only [externalRight,sharedRight,restrict_exact,geometry_exact,childBoundary]
      exact union_eq _ _ _ _,by
      rw [AddressIndex.outside_exact]
      simp only [sharedLeft,restrict_exact,geometry_exact]⟩

private theorem appendChild_eq (boundary child sibling : List Point) :
    SeparatorTree.restrict boundary child ++
      (SeparatorTree.restrict child sibling).filter (fun point => !boundary.contains point) =
      childBoundary boundary child sibling := by
  unfold childBoundary
  congr 1
  apply List.filter_congr
  intro point common
  have inChild := ((mem_restrict ..).mp common).1
  have eq : boundary.contains point =
      @List.contains Point (instBEqOfDecidableEq) (SeparatorTree.restrict boundary child) point := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem,mem_restrict,inChild,and_true]
  exact congrArg Bool.not eq

private theorem hiddenLeft_of_empty (boundary left right : List Point)
    (empty : ((SeparatorTree.restrict right left).filter (fun point => !boundary.contains point)).isEmpty = true) :
    (SeparatorTree.restrict left right).filter (fun point => !boundary.contains point) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro point listed
  obtain ⟨shared,notFixed⟩ := List.mem_filter.mp listed
  obtain ⟨onLeft,onRight⟩ := (mem_restrict ..).mp shared
  have other : point ∈ (SeparatorTree.restrict right left).filter (fun point => !boundary.contains point) :=
    List.mem_filter.mpr ⟨(mem_restrict ..).mpr ⟨onRight,onLeft⟩,notFixed⟩
  rw [List.isEmpty_iff.mp empty] at other
  exact List.not_mem_nil other

private def ScopePlan.leftPortOrderFrom (left : ScopePlan a) (right : ScopePlan b)
    (keys : Unit → List Point) (order : BoundaryOrder (keys ()))
    (within : ∀ point ∈ keys (), point ∈ (SeparatorTree.join a b).scope) :
    BoundaryOrder (childBoundary (keys ()) a.scope b.scope) :=
  let boundary := keys ()
  let removed := (left.data.addresses.outside right.geometry.sites).filter order.contains
  have removal (point : Point) :
      point ∈ removed ↔ (point ∈ b.scope ∧ point ∉ a.scope) ∧ point ∈ boundary := by
    simp only [removed,AddressIndex.outside,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
      left.data.addresses.exact,← show left.data.route.sites = a.scope from left.geometry_exact,
      right.geometry_exact,order.contains_eq,boundary]
  have restrictEq : boundary.filter (fun point => !removed.contains point) = SeparatorTree.restrict boundary a.scope := by
    apply List.filter_congr
    intro point listed
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem,removal]
    constructor
    · intro kept
      rcases (mem_join_scope a b point).mp (within point listed) with onLeft | onRight
      · exact onLeft
      · exact Decidable.byContradiction fun absent => kept ⟨⟨onRight,absent⟩,listed⟩
    · exact fun onLeft dropped => dropped.1.2 onLeft
  let unpinned (sites : List Point) := sites.filter (fun point => !order.contains point)
  have unpinnedEq (sites : List Point) : unpinned sites = sites.filter (fun point => !boundary.contains point) := by
    apply List.filter_congr
    intro point _
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true',← Bool.not_eq_true,order.contains_eq,List.contains_iff_mem,boundary]
  let newRight := unpinned (left.restrict right.geometry.sites)
  let added := if newRight.isEmpty then [] else unpinned (right.restrict left.geometry.sites)
  have addedEq : added = (SeparatorTree.restrict a.scope b.scope).filter (fun point => !boundary.contains point) := by
    unfold added
    split
    · rename_i empty
      have newRightEq : newRight = (SeparatorTree.restrict b.scope a.scope).filter (fun point => !boundary.contains point) := by
        simp only [newRight,unpinnedEq,left.restrict_exact,right.geometry_exact]
      rw [newRightEq] at empty
      exact (hiddenLeft_of_empty boundary a.scope b.scope empty).symm
    · simp only [unpinnedEq,right.restrict_exact,left.geometry_exact]
  have layouts : boundary.filter (fun point => !removed.contains point) ++ added =
      childBoundary boundary a.scope b.scope := by
    rw [restrictEq,addedEq]
    exact appendChild_eq boundary a.scope b.scope
  layouts ▸ (order.remove removed).append added

/-- Project the left port using only the live positions and the scope plan.
The resulting ordered boundary needs no copied list of its surviving slots. -/
@[macro_inline] def ScopePlan.leftPortOrder (left : ScopePlan a) (right : ScopePlan b) (order : BoundaryOrder boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a b).scope) :
    BoundaryOrder (childBoundary boundary a.scope b.scope) :=
  left.leftPortOrderFrom right (fun _ => boundary) order within

/-- Reference boundary reached by repeatedly selecting the left child.
If the depth exceeds the height of this branch, keep the last boundary. -/
def leftBoundaryAt : (tree : SeparatorTree Point) → List Point → Nat → List Point
  | .leaf _, boundary, _ => boundary
  | .join _ _, boundary, 0 => boundary
  | .join left right, boundary, depth+1 =>
    leftBoundaryAt left (childBoundary boundary left.scope right.scope) depth

@[nospecialize] private def ScopePlan.leftOrderAtFrom : (plan : ScopePlan tree) →
    (keys : Unit → List Point) → BoundaryOrder (keys ()) →
    (∀ point ∈ keys (), point ∈ tree.scope) → (depth : Nat) → BoundaryOrder (tree.leftBoundaryAt (keys ()) depth)
  | .leaf _ _, _, order, _, _ => order
  | .join _ _ _, _, order, _, 0 => order
  | .join (left := left) (right := right) lo hi _, keys, order, within, depth+1 =>
    lo.leftOrderAtFrom (fun _ => childBoundary (keys ()) left.scope right.scope)
      (lo.leftPortOrderFrom hi keys order within) (childBoundary_subset (keys ()) left.scope right.scope) depth

/-- Walk a prepared left branch using persistent edits at each interface.
The list-valued reference stays suspended during the walk. -/
@[macro_inline] def ScopePlan.leftOrderAt (plan : ScopePlan tree) (order : BoundaryOrder boundary)
    (within : ∀ point ∈ boundary, point ∈ tree.scope) (depth : Nat) :
    BoundaryOrder (tree.leftBoundaryAt boundary depth) :=
  plan.leftOrderAtFrom (fun _ => boundary) order within depth

/-- Ordered child interfaces and persistent membership indices for the
next two preparation steps. -/
structure ScopePlan.IndexedPorts (left right : SeparatorTree Point) (boundary : List Point) where
  ordered : ScopePlan.Ports left right boundary
  loIndex : AddressIndex ordered.lo
  hiIndex : AddressIndex ordered.hi
  loOrder : BoundaryOrder ordered.lo
  hiOrder : BoundaryOrder ordered.hi
  usedRightOrder : Bool
  scannedLeftScope : Bool
  leftErases : Nat
  reusedLeftBoundary : Bool
  skipped_exact : scannedLeftScope = false → ordered.free = []
  reuse_exact : reusedLeftBoundary = true → ordered.lo = boundary

/-- A right-side overlap already covered by the parent boundary means
there are no unpinned shared cells to find in the left-side order. -/
def ScopePlan.indexedPortsFromOrder (left : ScopePlan a) (right : ScopePlan b) (boundary : List Point)
    (incoming : AddressIndex boundary) (order : BoundaryOrder boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a b).scope) : IndexedPorts a b boundary :=
  let externalLeft := incoming.projectLeft order left right within
  let rightIndex := right.data.addresses
  let useOrder := rightIndex.members.size ≤ 16
  let externalRight := if useOrder then order.select rightIndex.members.toList else right.restrict boundary
  have externalRightEq : externalRight = SeparatorTree.restrict boundary b.scope := by
    unfold externalRight
    split
    · rw [order.select_exact]
      apply List.filter_congr
      intro point _
      apply Bool.eq_iff_iff.mpr
      simp only [List.contains_iff_mem,TreeSet.mem_toList,TreeSet.mem_iff_contains,rightIndex.exact,
        ← show right.data.route.sites = b.scope from right.geometry_exact]
    · exact right.restrict_exact _
  let newRight := incoming.outside (left.restrict right.geometry.sites)
  let newLeft := if newRight.isEmpty then [] else incoming.outside (right.restrict left.geometry.sites)
  have newRightEq : newRight =
      (SeparatorTree.restrict b.scope a.scope).filter (fun point => !boundary.contains point) := by
    simp only [newRight,incoming.outside_exact,left.restrict_exact,right.geometry_exact]
  have newLeftEq : newLeft =
      (SeparatorTree.restrict a.scope b.scope).filter (fun point => !boundary.contains point) := by
    unfold newLeft
    split
    · rename_i empty
      rw [newRightEq] at empty
      exact (hiddenLeft_of_empty boundary a.scope b.scope empty).symm
    · simp only [incoming.outside_exact,right.restrict_exact,left.geometry_exact]
  let ordered : ScopePlan.Ports a b boundary :=
    ⟨appendPorts externalLeft.keys newLeft,appendPorts externalRight newRight,newLeft,by
      rw [appendPorts_eq,externalLeft.exact,newLeftEq]
      exact appendChild_eq boundary a.scope b.scope,by
      rw [appendPorts_eq,externalRightEq,newRightEq]
      exact appendChild_eq boundary b.scope a.scope,newLeftEq⟩
  let loIndex : AddressIndex ordered.lo := Eq.mp (congrArg AddressIndex (appendPorts_eq externalLeft.keys newLeft).symm)
    (externalLeft.index.append newLeft)
  let loOrder : BoundaryOrder ordered.lo := Eq.mp (congrArg BoundaryOrder (appendPorts_eq externalLeft.keys newLeft).symm)
    (externalLeft.order.append newLeft)
  ⟨ordered,loIndex,AddressIndex.ofList ordered.hi,loOrder,BoundaryOrder.ofList ordered.hi,decide useOrder,
    !newRight.isEmpty,externalLeft.dropped,externalLeft.dropped == 0 && newLeft.isEmpty,by
      intro skipped
      have empty : newRight.isEmpty = true := by simpa using skipped
      change newLeft = []
      simp only [newLeft,if_pos empty],by
      intro reused
      simp only [Bool.and_eq_true,beq_iff_eq,List.isEmpty_iff] at reused
      change appendPorts externalLeft.keys newLeft = boundary
      rw [appendPorts_eq,reused.2,List.append_nil,externalLeft.unchanged reused.1]⟩

theorem ScopePlan.indexedPortsFromOrder_ordered (left : ScopePlan a) (right : ScopePlan b) (boundary : List Point)
    (incoming : AddressIndex boundary) (order : BoundaryOrder boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a b).scope) :
    (left.indexedPortsFromOrder right boundary incoming order within).ordered = left.ports right boundary := by
  have entirelyOrdered (fresh old : ScopePlan.Ports a b boundary) : fresh = old := by
    cases fresh with
    | mk lo hi free loEq hiEq freeEq =>
      cases old with
      | mk lo' hi' free' loEq' hiEq' freeEq' =>
        subst lo
        subst hi
        subst free
        subst lo'
        subst hi'
        subst free'
        rfl
  exact entirelyOrdered _ _

/-- Prepare one pair of indexed ports from a standalone parent boundary. -/
def ScopePlan.indexedPorts (left : ScopePlan a) (right : ScopePlan b) (boundary : List Point)
    (incoming : AddressIndex boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a b).scope) : IndexedPorts a b boundary :=
  left.indexedPortsFromOrder right boundary incoming (.ofList boundary) within

theorem ScopePlan.indexedPorts_ordered (left : ScopePlan a) (right : ScopePlan b) (boundary : List Point)
    (incoming : AddressIndex boundary)
    (within : ∀ point ∈ boundary, point ∈ (SeparatorTree.join a b).scope) :
    (left.indexedPorts right boundary incoming within).ordered = left.ports right boundary :=
  left.indexedPortsFromOrder_ordered right boundary incoming _ within

end CVLab.SeparatorTree

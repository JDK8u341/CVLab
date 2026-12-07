import CVLab.SeparatorTree
import Std.Data.TreeSet.Lemmas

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

private structure AddressIndex (sites : List Point) where
  members : TreeSet Point
  exact : ∀ point, members.contains point = true ↔ point ∈ sites

private def AddressIndex.ofList (sites : List Point) : AddressIndex sites :=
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

end CVLab.SeparatorTree

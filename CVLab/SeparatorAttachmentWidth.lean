import CVLab.ColumnSweep

namespace CVLab.SeparatorTree

variable {α : Type} [DecidableEq α]

def distinctScopes : SeparatorTree α → Prop
  | .leaf clause => clause.sites.Nodup
  | .join left right => left.distinctScopes ∧ right.distinctScopes

theorem scope_nodup (tree : SeparatorTree α) (distinct : tree.distinctScopes) : tree.scope.Nodup := by
  induction tree with
  | leaf c => exact distinct
  | join left right ihL ihR =>
    exact regionUnion_distinct _ _ (ihL distinct.1) (ihR distinct.2)

private theorem projected_nodup (boundary child sibling : List α) (outer : boundary.Nodup) (inner : child.Nodup) :
    (childBoundary boundary child sibling).Nodup :=
  regionUnion_distinct _ _ (outer.filter _) (inner.filter _)

private theorem projected_extension (small wide added child sibling : List α)
    (covered : ∀ p ∈ wide, p ∈ small ∨ p ∈ added) :
    ∀ p ∈ childBoundary wide child sibling, p ∈ childBoundary small child sibling ∨ p ∈ added := by
  intro p h
  obtain ⟨inside,old | shared⟩ := (ColumnSweep.child_port_iff wide child sibling p).mp h
  · rcases covered p old with wasSmall | extra
    · exact Or.inl ((ColumnSweep.child_port_iff ..).mpr ⟨inside,Or.inl wasSmall⟩)
    · exact Or.inr extra
  · exact Or.inl ((ColumnSweep.child_port_iff ..).mpr ⟨inside,Or.inr shared⟩)

/-- Adding exposed coordinates can increase each separator by at most
    their number, regardless of how many local checks observe them. -/
theorem width_extend (tree : SeparatorTree α) (distinct : tree.distinctScopes) (small wide added : List α)
    (noRepeats : wide.Nodup) (covered : ∀ p ∈ wide, p ∈ small ∨ p ∈ added) :
    tree.width wide ≤ tree.width small + added.length := by
  induction tree generalizing small wide with
  | leaf clause =>
    have h := nodup_length_of_subset wide (small++added) noRepeats (fun p h => List.mem_append.mpr (covered p h))
    simp only [List.length_append] at h
    simp only [width]
    omega
  | join left right ihL ihR =>
    have h := nodup_length_of_subset wide (small++added) noRepeats (fun p h => List.mem_append.mpr (covered p h))
    simp only [List.length_append] at h
    have a := ihL distinct.1 (childBoundary small left.scope right.scope) (childBoundary wide left.scope right.scope)
      (projected_nodup _ _ _ noRepeats (left.scope_nodup distinct.1))
      (projected_extension small wide added left.scope right.scope covered)
    have b := ihR distinct.2 (childBoundary small right.scope left.scope) (childBoundary wide right.scope left.scope)
      (projected_nodup _ _ _ noRepeats (right.scope_nodup distinct.2))
      (projected_extension small wide added right.scope left.scope covered)
    simp only [width]
    omega

/-- Joining two independently decomposed regions costs at most the size of
    their actual shared support, in addition to the wider component. -/
theorem width_join_contact (left right : SeparatorTree α)
    (leftDistinct : left.distinctScopes) (rightDistinct : right.distinctScopes) :
    (join left right).width [] ≤ max (left.width []) (right.width []) +
      (restrict left.scope right.scope).length := by
  let shared := restrict left.scope right.scope
  have a := left.width_extend leftDistinct [] (childBoundary [] left.scope right.scope) shared
    (projected_nodup _ _ _ List.nodup_nil (left.scope_nodup leftDistinct)) (fun p h => by
      have ⟨inL,inR⟩ := (ColumnSweep.child_port_iff ..).mp h
      exact Or.inr ((mem_restrict ..).mpr ⟨inL,inR.resolve_left (by simp)⟩))
  have b := right.width_extend rightDistinct [] (childBoundary [] right.scope left.scope) shared
    (projected_nodup _ _ _ List.nodup_nil (right.scope_nodup rightDistinct)) (fun p h => by
      have ⟨inR,inL⟩ := (ColumnSweep.child_port_iff ..).mp h
      exact Or.inr ((mem_restrict ..).mpr ⟨inL.resolve_left (by simp),inR⟩))
  change max 0 (max (left.width _) (right.width _)) ≤ max (left.width []) (right.width []) + shared.length
  omega

@[nospecialize] def joinPieces : List (SeparatorTree α) → SeparatorTree α
  | [] => .leaf ⟨[],fun _ => true,fun _ _ _ => rfl⟩
  | first::rest => join first (joinPieces rest)

private theorem joinPieces_scope (pieces : List (SeparatorTree α)) (p : α) :
    p ∈ (joinPieces pieces).scope ↔ ∃ piece ∈ pieces, p ∈ piece.scope := by
  induction pieces with
  | nil => simp [joinPieces,scope]
  | cons first rest ih =>
    rw [joinPieces,mem_join_scope,ih]
    constructor
    · rintro (onFirst | ⟨piece,listed,inside⟩)
      · exact ⟨first,List.mem_cons_self,onFirst⟩
      · exact ⟨piece,List.mem_cons_of_mem _ listed,inside⟩
    · rintro ⟨piece,listed,inside⟩
      rcases List.mem_cons.mp listed with rfl | inRest
      · exact Or.inl inside
      · exact Or.inr ⟨piece,inRest,inside⟩

omit [DecidableEq α] in
private theorem joinPieces_distinct (pieces : List (SeparatorTree α))
    (localDistinct : ∀ part ∈ pieces, part.distinctScopes) : (joinPieces pieces).distinctScopes := by
  induction pieces with
  | nil => exact List.nodup_nil
  | cons first rest ih =>
    exact ⟨localDistinct first List.mem_cons_self,ih (fun part included => localDistinct part (List.mem_cons_of_mem _ included))⟩

/-- A shared finite port can support any number of pieces. All interactions
    must use that port, while piece interiors and sizes are unrestricted. -/
theorem width_common_port (pieces : List (SeparatorTree α)) (port boundary : List α) (localWidth : Nat)
    (localDistinct : ∀ part ∈ pieces, part.distinctScopes)
    (localBound : ∀ part ∈ pieces, part.width [] ≤ localWidth)
    (intersections : pieces.Pairwise (fun a b => ∀ p ∈ a.scope, p ∈ b.scope → p ∈ port))
    (present : ∀ p ∈ boundary, p ∈ port) (readOnce : boundary.Nodup) :
    (joinPieces pieces).width boundary ≤ localWidth+port.length := by
  induction pieces generalizing boundary with
  | nil =>
    have outerSize := nodup_length_of_subset boundary port readOnce present
    change max boundary.length 0 ≤ localWidth+port.length
    omega
  | cons first rest ih =>
    have outerSize := nodup_length_of_subset boundary port readOnce present
    obtain ⟨fits,innerInterfaces⟩ := List.pairwise_cons.mp intersections
    let others := joinPieces rest
    let leftPort := childBoundary boundary first.scope others.scope
    let rightPort := childBoundary boundary others.scope first.scope
    have distinctFirst := localDistinct first List.mem_cons_self
    have distinctRest (part : SeparatorTree α) (inside : part ∈ rest) :=
      localDistinct part (List.mem_cons_of_mem _ inside)
    have bothInside (p : α) (here : p ∈ first.scope) (there : p ∈ others.scope) : p ∈ port := by
      obtain ⟨part,listed,used⟩ := (joinPieces_scope rest p).mp there
      exact fits part listed p here used
    have l (p : α) (h : p ∈ leftPort) : p ∈ port := by
      obtain ⟨x,y|y⟩ := (ColumnSweep.child_port_iff ..).mp h
      · exact present p y
      · exact bothInside p x y
    have r (p : α) (h : p ∈ rightPort) : p ∈ port := by
      obtain ⟨x,y|y⟩ := (ColumnSweep.child_port_iff ..).mp h
      · exact present p y
      · exact bothInside p y x
    have lBound := first.width_extend distinctFirst [] leftPort port
      (projected_nodup _ _ _ readOnce (first.scope_nodup distinctFirst)) (fun p h => Or.inr (l p h))
    have rBound := ih rightPort distinctRest (fun part here => localBound part (List.mem_cons_of_mem _ here))
      innerInterfaces r (projected_nodup _ _ _ readOnce (others.scope_nodup (joinPieces_distinct rest distinctRest)))
    change others.width rightPort ≤ localWidth+port.length at rBound
    have firstBound := localBound first List.mem_cons_self
    change max boundary.length (max (first.width leftPort) (others.width rightPort)) ≤ localWidth+port.length
    omega

end CVLab.SeparatorTree

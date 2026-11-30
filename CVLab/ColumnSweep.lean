import CVLab.SeparatorTree

namespace CVLab.ColumnSweep

variable {α β : Type} [DecidableEq α]

@[nospecialize] def orderBy (rank : β → Int) (items : List β) : List β :=
  items.mergeSort (fun a b => decide (rank a ≤ rank b))

theorem orderBy_perm (rank : β → Int) (items : List β) : (orderBy rank items).Perm items :=
  List.mergeSort_perm ..

theorem orderBy_sorted (rank : β → Int) (items : List β) :
    (orderBy rank items).Pairwise (fun a b => rank a ≤ rank b) := by
  apply (List.sorted_mergeSort (le := fun a b : β => decide (rank a ≤ rank b)) ?_ ?_ items).imp
  · intro a b
    exact of_decide_eq_true
  · intro a b c ab bc
    exact decide_eq_true (Int.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  · intro a b
    by_cases order : rank a ≤ rank b
    · simp [order]
    · have swapped : rank b ≤ rank a := by omega
      simp [swapped]

/-- The suffix table of a column-ordered list of local clauses. -/
@[nospecialize] def tree (clause : β → LocalClause α) : List β → SeparatorTree α
  | [] => .leaf ⟨[],fun _ => true,fun _ _ _ => rfl⟩
  | action::tail => .join (.leaf (clause action)) (tree clause tail)

omit [DecidableEq α] in
theorem accepts_iff (clause : β → LocalClause α) (actions : List β) (state : α → Bool) :
    (tree clause actions).accepts state = true ↔ ∀ a ∈ actions, (clause a).accepts state = true := by
  induction actions with
  | nil => simp [tree,SeparatorTree.accepts]
  | cons a tail ih =>
    simp only [tree,SeparatorTree.accepts,Bool.and_eq_true,ih,List.forall_mem_cons]

theorem mem_scope (clause : β → LocalClause α) (actions : List β) (p : α) :
    p ∈ (tree clause actions).scope ↔ ∃ action ∈ actions, p ∈ (clause action).sites := by
  induction actions with
  | nil => simp [tree,SeparatorTree.scope]
  | cons action tail ih =>
    change p ∈ (SeparatorTree.join (.leaf (clause action)) (tree clause tail)).scope ↔ _
    rw [SeparatorTree.mem_join_scope,ih]
    constructor
    · rintro (fresh | ⟨old,listed,inside⟩)
      · exact ⟨action,List.mem_cons_self,fresh⟩
      · exact ⟨old,List.mem_cons_of_mem _ listed,inside⟩
    · rintro ⟨witness,listed,inside⟩
      rcases List.mem_cons.mp listed with rfl | inTail
      · exact Or.inl inside
      · exact Or.inr ⟨witness,inTail,inside⟩

theorem scope_nodup (clause : β → LocalClause α) (actions : List β)
    (distinct : ∀ a ∈ actions, (clause a).sites.Nodup) : (tree clause actions).scope.Nodup := by
  induction actions with
  | nil => exact List.nodup_nil
  | cons action tail ih =>
    exact regionUnion_distinct _ _ (distinct action List.mem_cons_self)
      (ih fun a h => distinct a (List.mem_cons_of_mem _ h))

omit [DecidableEq α] in
theorem nodes (clause : β → LocalClause α) (actions : List β) :
    (tree clause actions).nodeCount = 2*actions.length+1 := by
  induction actions with
  | nil => rfl
  | cons a tail ih =>
    simp only [tree,SeparatorTree.nodeCount,List.length_cons,ih]
    omega

open SeparatorTree (childBoundary restrict)

theorem child_port_iff (boundary child sibling : List α) (p : α) :
    p ∈ childBoundary boundary child sibling ↔ p ∈ child ∧ (p ∈ boundary ∨ p ∈ sibling) := by
  simp only [childBoundary,mem_regionUnion,SeparatorTree.mem_restrict]
  constructor
  · rintro (⟨a,b⟩ | ⟨b,c⟩)
    · exact ⟨b,Or.inl a⟩
    · exact ⟨b,Or.inr c⟩
  · rintro ⟨b,a | c⟩
    · exact Or.inl ⟨a,b⟩
    · exact Or.inr ⟨b,c⟩

theorem scope_append (clause : β → LocalClause α) (first second : List β) :
    (tree clause (first++second)).scope = regionUnion (tree clause first).scope (tree clause second).scope := by
  induction first with
  | nil =>
    simp only [List.nil_append,tree,SeparatorTree.scope,regionUnion,List.contains_nil,Bool.not_false]
    exact (List.filter_eq_self.mpr (fun _ _ => rfl)).symm
  | cons a tail ih =>
    simp only [List.cons_append,tree,SeparatorTree.scope,ih,regionUnion_assoc]

/-- Follow the right children of the sweep tree down to the specified cut. -/
@[nospecialize] def suffixBoundary (clause : β → LocalClause α) :
    List β → List β → List α → List α
  | [], _, external => external
  | a::head, tail, external =>
    suffixBoundary clause head tail
      (childBoundary external (tree clause (head++tail)).scope (clause a).sites)

theorem suffixBoundary_iff (clause : β → LocalClause α) (first second : List β) (external : List α)
    (exposed : ∀ p ∈ external, p ∈ (tree clause (first++second)).scope) (p : α) :
    p ∈ suffixBoundary clause first second external ↔
      p ∈ (tree clause second).scope ∧ (p ∈ external ∨ p ∈ (tree clause first).scope) := by
  induction first generalizing external with
  | nil =>
    simp only [suffixBoundary,tree,SeparatorTree.scope,List.not_mem_nil,or_false]
    exact ⟨fun h => ⟨exposed p h,h⟩,And.right⟩
  | cons a head ih =>
    let port := childBoundary external (tree clause (head++second)).scope (clause a).sites
    rw [suffixBoundary,ih port (SeparatorTree.childBoundary_subset _ _ _),child_port_iff,scope_append clause head second]
    simp only [tree,SeparatorTree.scope,mem_regionUnion]
    constructor
    · rintro ⟨inTail,⟨_,atPort | onHead⟩ | prior⟩
      · exact ⟨inTail,Or.inl atPort⟩
      · exact ⟨inTail,Or.inr (Or.inl onHead)⟩
      · exact ⟨inTail,Or.inr (Or.inr prior)⟩
    · rintro ⟨inTail,prior | onHead | before⟩
      · exact ⟨inTail,Or.inl ⟨Or.inr inTail,Or.inl prior⟩⟩
      · exact ⟨inTail,Or.inl ⟨Or.inr inTail,Or.inr onHead⟩⟩
      · exact ⟨inTail,Or.inr before⟩

theorem closedCut_iff (clause : β → LocalClause α) (first second : List β) (p : α) :
    p ∈ suffixBoundary clause first second [] ↔
      p ∈ (tree clause first).scope ∧ p ∈ (tree clause second).scope := by
  rw [suffixBoundary_iff clause first second [] (by simp)]
  simp [and_comm]

private theorem child_port_nodup (boundary child sibling : List α)
    (external : boundary.Nodup) (inside : child.Nodup) :
    (childBoundary boundary child sibling).Nodup :=
  regionUnion_distinct _ _ (external.filter _) (inside.filter _)

private theorem narrowThree {rank : α → Int} (slices : Int → List α) (cap : Nat)
    (sizes : ∀ col, (slices col).length ≤ cap) (center : Int) (cells : List α) (distinct : cells.Nodup)
    (located : ∀ p ∈ cells, p ∈ slices (rank p) ∧ center-1 ≤ rank p ∧ rank p ≤ center+1) :
    cells.length ≤ 3*cap := by
  let bag := slices (center-1) ++ slices center ++ slices (center+1)
  have includes (p : α) (listed : p ∈ cells) : p ∈ bag := by
    obtain ⟨h,low,high⟩ := located p listed
    have columns : rank p = center-1 ∨ rank p = center ∨ rank p = center+1 := by omega
    rcases columns with atLeft | atCenter | atRight
    · rw [atLeft] at h
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl h)))
    · rw [atCenter] at h
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr h)))
    · rw [atRight] at h
      exact List.mem_append.mpr (Or.inr h)
  have a := CVLab.nodup_length_of_subset cells bag distinct includes
  have b := sizes (center-1)
  have c := sizes center
  have d := sizes (center+1)
  simp only [bag,List.length_append] at a
  omega

section Width

variable (clause : β → LocalClause α) (rank : α → Int) (owner : β → Int)
variable (slices : Int → List α) (cap : Nat)

private theorem scope_bounds (actions : List β) (column : Int)
    (bounded : ∀ a ∈ actions, column ≤ owner a)
    (locality : ∀ a ∈ actions, ∀ p ∈ (clause a).sites, p ∈ slices (rank p) ∧
      owner a-1 ≤ rank p ∧ rank p ≤ owner a+1) :
    ∀ p ∈ (tree clause actions).scope, p ∈ slices (rank p) ∧ column-1 ≤ rank p := by
  intro p h
  obtain ⟨a,listed,inside⟩ := (mem_scope clause actions p).mp h
  obtain ⟨included,lo,_⟩ := locality a listed p inside
  exact ⟨included,by have h := bounded a listed; omega⟩

private theorem width_from (sizes : ∀ col, (slices col).length ≤ cap) (actions : List β)
    (sorted : actions.Pairwise (fun a b => owner a ≤ owner b))
    (locality : ∀ a ∈ actions, ∀ p ∈ (clause a).sites, p ∈ slices (rank p) ∧
      owner a-1 ≤ rank p ∧ rank p ≤ owner a+1)
    (distinct : ∀ a ∈ actions, (clause a).sites.Nodup)
    (floor : Int) (older : ∀ a ∈ actions, floor ≤ owner a)
    (boundary : List α) (boundaryDistinct : boundary.Nodup)
    (inScope : ∀ p ∈ boundary, p ∈ (tree clause actions).scope)
    (upper : ∀ p ∈ boundary, rank p ≤ floor+1) :
    (tree clause actions).width boundary ≤ 3*cap := by
  induction actions generalizing floor boundary with
  | nil =>
    cases boundary with
    | nil => exact Nat.zero_le _
    | cons p rest => exact (by simpa [tree,SeparatorTree.scope] using inScope p List.mem_cons_self : False).elim
  | cons a tail ih =>
    obtain ⟨ascending,tailSorted⟩ := List.pairwise_cons.mp sorted
    let left := (clause a).sites
    let right := (tree clause tail).scope
    let portL := childBoundary boundary left right
    let portR := childBoundary boundary right left
    have atHead := locality a List.mem_cons_self
    have leaves := distinct a List.mem_cons_self
    have tailLocal b h := locality b (List.mem_cons_of_mem _ h)
    have tailDistinct b h := distinct b (List.mem_cons_of_mem _ h)
    have boundarySize := narrowThree slices cap sizes floor boundary boundaryDistinct (fun p h => by
      have found := scope_bounds clause rank owner slices (a::tail) floor older locality p (inScope p h)
      exact ⟨found.1,found.2,upper p h⟩)
    have leafSize := narrowThree slices cap sizes (owner a) left leaves atHead
    have leftSize := narrowThree slices cap sizes (owner a) portL (child_port_nodup _ _ _ boundaryDistinct leaves)
      (fun p h => atHead p (SeparatorTree.childBoundary_subset _ _ _ p h))
    have rightDistinct := child_port_nodup boundary right left boundaryDistinct (scope_nodup clause tail tailDistinct)
    have rightUpper (p : α) (h : p ∈ portR) : rank p ≤ owner a+1 := by
      rcases ((child_port_iff boundary right left p).mp h).2 with prior | near
      · have ord := older a List.mem_cons_self
        have up := upper p prior
        omega
      · exact (atHead p near).2.2
    have rightWidth := ih tailSorted tailLocal tailDistinct (owner a) ascending portR rightDistinct
      (SeparatorTree.childBoundary_subset boundary right left) rightUpper
    change max boundary.length (max (max portL.length left.length) ((tree clause tail).width portR)) ≤ 3*cap
    omega

/-- Every suffix separator lies in three consecutive columns. The scanned
    clause count and the span of the occupied columns are unrestricted. -/
theorem width_le (sizes : ∀ col, (slices col).length ≤ cap) (actions : List β)
    (sorted : actions.Pairwise (fun a b => owner a ≤ owner b))
    (locality : ∀ a ∈ actions, ∀ p ∈ (clause a).sites, p ∈ slices (rank p) ∧
      owner a-1 ≤ rank p ∧ rank p ≤ owner a+1)
    (distinct : ∀ a ∈ actions, (clause a).sites.Nodup) :
    (tree clause actions).width [] ≤ 3*cap := by
  cases actions with
  | nil => exact Nat.zero_le _
  | cons a tail =>
    apply width_from clause rank owner slices cap sizes (a::tail) sorted locality distinct (owner a)
    · intro b which
      rcases List.mem_cons.mp which with rfl | next
      · exact Int.le_refl _
      · exact (List.pairwise_cons.mp sorted).1 b next
    · exact List.nodup_nil
    · simp
    · simp

end Width
end CVLab.ColumnSweep

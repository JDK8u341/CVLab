import CVLab.SeparatorTreePrune

namespace CVLab.SeparatorTree

variable {α : Type} [DecidableEq α]

/-- Remove every occurrence of each fixed address, retaining order. -/
def unfixed (pins sites : List α) : List α :=
  sites.filter fun p => !pins.contains p

@[simp] theorem mem_unfixed (p : α) (pins sites : List α) :
    p ∈ unfixed pins sites ↔ p ∈ sites ∧ p ∉ pins := by
  simp [unfixed]

@[simp] theorem unfixed_self (pins : List α) : unfixed pins pins = [] := by
  simp [List.eq_nil_iff_forall_not_mem]

theorem unfixed_length (pins sites : List α) :
    (unfixed pins sites).length ≤ sites.length :=
  List.length_filter_le ..

theorem unfixed_union [BEq α] [LawfulBEq α] (pins xs ys : List α) :
    unfixed pins (regionUnion xs ys) = regionUnion (unfixed pins xs) (unfixed pins ys) := by
  simp only [unfixed,regionUnion,List.filter_append,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  by_cases h : p ∈ pins <;> simp [h]

theorem unfixed_restrict (pins xs ys : List α) :
    unfixed pins (restrict xs ys) = restrict (unfixed pins xs) (unfixed pins ys) := by
  simp only [unfixed,restrict,List.filter_filter]
  apply List.filter_congr
  intro p _
  apply Bool.eq_iff_iff.mpr
  by_cases h : p ∈ pins <;> simp [h]

theorem unfixed_child (pins boundary l r : List α) :
    unfixed pins (childBoundary boundary l r) =
      childBoundary (unfixed pins boundary) (unfixed pins l) (unfixed pins r) := by
  rw [childBoundary,unfixed_union,unfixed_restrict,unfixed_restrict,childBoundary]

private def fixedClause (c : LocalClause α) (pins : List α) (b : α → Bool) : LocalClause α where
  sites := unfixed pins c.sites
  accepts := fun seed => c.accepts (pasteRegion pins b seed)
  localCongr := by
    intro x y same
    apply c.localCongr
    intro p hp
    by_cases h : p ∈ pins
    · simp [pasteRegion,h]
    · simp [pasteRegion,h,same p ((mem_unfixed ..).mpr ⟨hp,h⟩)]

/-- Specialize every occurrence of an identity to the same bit.
    Each clause keeps its original predicate on the completed seed. -/
@[nospecialize] def fixBits : SeparatorTree α → List α → (α → Bool) → SeparatorTree α
  | .leaf c,pins,b => .leaf (fixedClause c pins b)
  | .join l r,pins,b => .join (l.fixBits pins b) (r.fixBits pins b)

variable (tree : SeparatorTree α) (pins : List α) (b : α → Bool)

theorem fixBits_pruned : Pruned (tree.fixBits pins b) tree := by
  induction tree with
  | leaf c => exact .leaf (fun _ h => ((mem_unfixed ..).mp h).1)
  | join _ _ l r => exact .join l r

theorem fixBits_distinct (distinct : tree.distinctScopes) : (tree.fixBits pins b).distinctScopes := by
  induction tree with
  | leaf c => exact (show c.sites.Nodup from distinct).filter _
  | join _ _ l r => exact ⟨l distinct.1,r distinct.2⟩

theorem fixBits_nodes : (tree.fixBits pins b).nodeCount = tree.nodeCount := by
  induction tree with
  | leaf _ => rfl
  | join _ _ l r => rw [fixBits,nodeCount,nodeCount,l,r]

theorem fixBits_scope : (tree.fixBits pins b).scope = unfixed pins tree.scope := by
  induction tree with
  | leaf _ => rfl
  | join _ _ l r => rw [fixBits,scope,scope,l,r,unfixed_union]

@[simp] theorem mem_fixBits_scope (p : α) :
    p ∈ (tree.fixBits pins b).scope ↔ p ∈ tree.scope ∧ p ∉ pins := by
  rw [fixBits_scope,mem_unfixed]

theorem fixBits_accepts (seed : α → Bool) :
    (tree.fixBits pins b).accepts seed = tree.accepts (pasteRegion pins b seed) := by
  induction tree with
  | leaf _ => rfl
  | join _ _ l r => rw [fixBits,accepts,accepts,l,r]

/-- If a later boundary also names an already fixed identity, its value
    on the residual seed has no effect on the first specialization. -/
theorem fixBits_realizes_at (boundary : List α) (pin : α → Bool) :
    (tree.fixBits pins b).realizes boundary pin ↔
      tree.realizes (pins ++ boundary) (pasteRegion pins b pin) := by
  constructor
  · rintro ⟨seed,good,same⟩
    refine ⟨pasteRegion pins b seed,(tree.fixBits_accepts pins b seed).symm.trans good,?_⟩
    intro p mem
    by_cases fixed : p ∈ pins
    · simp [pasteRegion,fixed]
    · simp [pasteRegion,fixed,same p ((List.mem_append.mp mem).resolve_left fixed)]
  · rintro ⟨seed,good,same⟩
    refine ⟨pasteRegion pins pin seed,?_,?_⟩
    · have eq : pasteRegion pins b (pasteRegion pins pin seed) = seed := by
        funext p
        by_cases h : p ∈ pins
        · exact (pasteRegion_left _ _ _ _ h).trans
            ((same p (List.mem_append.mpr (.inl h))).trans (pasteRegion_left _ _ _ _ h)).symm
        · simp [pasteRegion,h]
      rw [fixBits_accepts,eq,good]
    · intro p hp
      by_cases h : p ∈ pins
      · exact pasteRegion_left _ _ _ _ h
      · simpa [pasteRegion,h] using same p (List.mem_append.mpr (.inr hp))

theorem fixBits_realizes (pin : α → Bool) :
    (tree.fixBits pins b).realizes [] pin ↔ tree.realizes pins b := by
  rw [fixBits_realizes_at,List.append_nil]
  simp (config := { contextual := true }) [realizes,pasteRegion]

/-- The first batch retains priority on overlaps, including conflicting assignments. -/
theorem fixBits_append (more : List α) (c : α → Bool) :
    (tree.fixBits pins b).fixBits more c = tree.fixBits (pins ++ more) (pasteRegion pins b c) := by
  induction tree with
  | leaf a =>
    have sites : unfixed more (unfixed pins a.sites) = unfixed (pins ++ more) a.sites := by
      simp only [unfixed,List.filter_filter]
      apply List.filter_congr
      intro p _
      apply Bool.eq_iff_iff.mpr
      simp [and_comm]
    have pred : (fun seed => a.accepts (pasteRegion pins b (pasteRegion more c seed))) =
        (fun seed => a.accepts (pasteRegion (pins ++ more) (pasteRegion pins b c) seed)) := by
      funext seed
      congr 1
      funext p
      by_cases h : p ∈ pins <;> simp [pasteRegion,h]
    simp only [fixBits,fixedClause,sites,pred]
  | join _ _ l r => rw [fixBits,fixBits,fixBits,l,r]

private theorem max_mono {a b c d : Nat} (l : a ≤ c) (r : b ≤ d) :
    max a b ≤ max c d := by omega

/-- Filtering the entire tree commutes with forming its child boundaries.
    Consequently this bound also covers repeated sites. -/
theorem fixBits_width_at (boundary : List α) :
    (tree.fixBits pins b).width (unfixed pins boundary) ≤ tree.width boundary := by
  induction tree generalizing boundary with
  | leaf c =>
    change max _ (unfixed pins c.sites).length ≤ max _ c.sites.length
    exact max_mono (unfixed_length ..) (unfixed_length ..)
  | join l r lo hi =>
    rw [fixBits,width,width,fixBits_scope,fixBits_scope,← unfixed_child,← unfixed_child]
    exact max_mono (unfixed_length ..) (max_mono (lo _) (hi _))

theorem fixBits_width : (tree.fixBits pins b).width [] ≤ tree.width [] :=
  tree.fixBits_width_at pins b []

theorem fixBits_width_eq (c : α → Bool) (boundary : List α) :
    (tree.fixBits pins b).width boundary = (tree.fixBits pins c).width boundary := by
  induction tree generalizing boundary with
  | leaf _ => rfl
  | join l r lo hi =>
    simp only [fixBits,width,fixBits_scope,lo,hi]

theorem width_zero_iff (boundary : List α) :
    tree.width boundary = 0 ↔ boundary = [] ∧ tree.scope = [] := by
  induction tree generalizing boundary with
  | leaf c =>
    simp only [width,scope,← List.length_eq_zero_iff]
    omega
  | join l r lo hi =>
    have eq : (join l r).scope = [] ↔ l.scope = [] ∧ r.scope = [] := by
      simp only [List.eq_nil_iff_forall_not_mem,mem_join_scope,not_or,forall_and]
    rw [eq,width]
    constructor
    · intro zero
      exact ⟨List.eq_nil_of_length_eq_zero (by omega),
        ((lo (childBoundary boundary l.scope r.scope)).mp (by omega)).2,
        ((hi (childBoundary boundary r.scope l.scope)).mp (by omega)).2⟩
    · rintro ⟨rfl,a,d⟩
      rw [a,d,childBoundary_disjoint _ _ (by simp),
        (lo []).mpr ⟨rfl,a⟩,(hi []).mpr ⟨rfl,d⟩]
      rfl

theorem width_empty_iff : tree.width [] = 0 ↔ tree.scope = [] := by
  simp [width_zero_iff]

theorem fixBits_zero : (tree.fixBits pins b).width [] = 0 ↔ tree.scope ⊆ pins := by
  rw [width_empty_iff,List.eq_nil_iff_forall_not_mem]
  simp only [mem_fixBits_scope]
  exact ⟨fun h p hp => Decidable.byContradiction fun np => h p ⟨hp,np⟩,
    fun sub p h => h.2 (sub h.1)⟩

end CVLab.SeparatorTree

import CVLab.RegionAffineReadout

namespace CVLab

/-- The variables may be spatial cells, space-time cells or typed terminal data. -/
structure LocalClause (α : Type) where
  sites : List α
  accepts : (α → Bool) → Bool
  localCongr : regionDepends sites accepts

inductive SeparatorTree (α : Type) where
  | leaf (clause : LocalClause α)
  | join (left right : SeparatorTree α)

namespace SeparatorTree

variable {α : Type} [DecidableEq α]

@[nospecialize] def scope : SeparatorTree α → List α
  | .leaf clause => clause.sites
  | .join left right => regionUnion left.scope right.scope

@[simp] theorem mem_join_scope (left right : SeparatorTree α) (p : α) :
    p ∈ (join left right).scope ↔ p ∈ left.scope ∨ p ∈ right.scope :=
  mem_regionUnion _ _ p

def accepts : SeparatorTree α → (α → Bool) → Bool
  | .leaf clause, seed => clause.accepts seed
  | .join left right, seed => left.accepts seed && right.accepts seed

theorem localCongr (tree : SeparatorTree α) : regionDepends tree.scope tree.accepts := by
  induction tree with
  | leaf clause => exact clause.localCongr
  | join left right hl hr => exact regionDepends_and hl hr

@[nospecialize] def restrict (sites available : List α) : List α :=
  sites.filter available.contains

@[simp] theorem mem_restrict (p : α) (sites available : List α) :
    p ∈ restrict sites available ↔ p ∈ sites ∧ p ∈ available := by
  simp only [restrict,List.mem_filter,List.contains_iff_mem]

@[nospecialize] def childBoundary (boundary child sibling : List α) : List α :=
  regionUnion (restrict boundary child) (restrict child sibling)

theorem mem_childBoundary {point : α} {boundary child sibling : List α} :
    point ∈ childBoundary boundary child sibling ↔ point ∈ child ∧ (point ∈ boundary ∨ point ∈ sibling) := by
  rw [childBoundary,mem_regionUnion,mem_restrict,mem_restrict]
  exact ⟨fun h => h.elim (fun ⟨a,b⟩ => ⟨b,.inl a⟩) (fun ⟨a,b⟩ => ⟨a,.inr b⟩),
    fun ⟨a,h⟩ => h.elim (fun b => .inl ⟨b,a⟩) (fun b => .inr ⟨a,b⟩)⟩

theorem childBoundary_disjoint (a b : List α) (different : ∀ p ∈ a, p ∉ b) :
    childBoundary [] a b = [] := by
  have empty : restrict a b = [] := by
    cases shape : restrict a b with
    | nil => rfl
    | cons p rest =>
      have member : p ∈ restrict a b := shape ▸ List.mem_cons_self
      obtain ⟨onA,onB⟩ := (mem_restrict ..).mp member
      exact (different p onA onB).elim
  simp only [childBoundary,restrict,List.filter_nil]
  change regionUnion [] (restrict a b) = []
  rw [empty]
  rfl

theorem childBoundary_subset (boundary child sibling : List α) :
    ∀ p ∈ childBoundary boundary child sibling, p ∈ child := by
  intro p included
  rcases (mem_regionUnion ..).mp included with a | b
  · exact ((mem_restrict ..).mp a).2
  · exact ((mem_restrict ..).mp b).1

def agrees (sites : List α) (first second : α → Bool) : Bool :=
  sites.all fun p => first p == second p

omit [DecidableEq α] in
theorem agrees_iff (sites : List α) (first second : α → Bool) :
    agrees sites first second = true ↔ ∀ p ∈ sites, first p = second p := by
  simp only [agrees,List.all_eq_true,beq_iff_eq]

private def setBit (a : α → Bool) (p : α) (bit : Bool) : α → Bool :=
  fun q => if q = p then bit else a q

/-- The table domain consists of Boolean assignments on the indicated sites.
    The zero values outside this list have no role in a join. -/
@[nospecialize] def assignments : List α → List (α → Bool)
  | [] => [fun _ => false]
  | p::rest =>
    let tail := assignments rest
    (tail.map fun a => setBit a p false) ++ (tail.map fun a => setBit a p true)

theorem assignments_length (sites : List α) : (assignments sites).length = 2^sites.length := by
  induction sites with
  | nil => rfl
  | cons p rest ih => simp only [assignments,List.length_append,List.length_map,List.length_cons,ih,Nat.pow_succ]; omega

theorem assignments_cover (sites : List α) (pin : α → Bool) :
    ∃ row ∈ assignments sites, ∀ p ∈ sites, row p = pin p := by
  induction sites with
  | nil => exact ⟨fun _ => false,by simp [assignments],by simp⟩
  | cons p rest ih =>
    obtain ⟨prior,member,old⟩ := ih
    refine ⟨setBit prior p (pin p),?_,?_⟩
    · rw [assignments,List.mem_append]
      cases h : pin p
      · exact Or.inl (List.mem_map.mpr ⟨prior,member,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨prior,member,rfl⟩)
    · intro site known
      by_cases here : site = p
      · simp [setBit,here]
      · exact (if_neg here).trans (old site ((List.mem_cons.mp known).resolve_left here))

def realizes (tree : SeparatorTree α) (boundary : List α) (pin : α → Bool) : Prop :=
  ∃ seed, tree.accepts seed = true ∧ ∀ p ∈ boundary, seed p = pin p

private theorem combine {left right : SeparatorTree α} {boundary : List α} {pin a b : α → Bool}
    (within : ∀ p ∈ boundary, p ∈ (join left right).scope)
    (leftGood : left.accepts a = true) (rightGood : right.accepts b = true)
    (leftPins : ∀ p ∈ restrict boundary left.scope, a p = pin p)
    (rightPins : ∀ p ∈ restrict boundary right.scope, b p = pin p)
    (shared : ∀ p ∈ restrict left.scope right.scope, a p = b p) :
    (join left right).realizes boundary pin := by
  have same : compatibleRegions left.scope right.scope a b :=
    fun p hl hr => shared p ((mem_restrict ..).mpr ⟨hl,hr⟩)
  refine ⟨pasteRegion left.scope a b, pasteRegion_accepts left.localCongr right.localCongr leftGood rightGood same,?_⟩
  intro p pinned
  rcases (mem_regionUnion ..).mp (within p pinned) with hl | hr
  · exact (pasteRegion_left _ _ _ _ hl).trans (leftPins p ((mem_restrict ..).mpr ⟨pinned,hl⟩))
  · exact (pasteRegion_right same p hr).trans (rightPins p ((mem_restrict ..).mpr ⟨pinned,hr⟩))

theorem realizes_join (left right : SeparatorTree α) (boundary : List α) (pin : α → Bool)
    (within : ∀ p ∈ boundary, p ∈ (join left right).scope) :
    (join left right).realizes boundary pin ↔
      ∃ a b,
        left.realizes (childBoundary boundary left.scope right.scope) a ∧
        right.realizes (childBoundary boundary right.scope left.scope) b ∧
        (∀ p ∈ restrict boundary left.scope, a p = pin p) ∧
        (∀ p ∈ restrict boundary right.scope, b p = pin p) ∧
        (∀ p ∈ restrict left.scope right.scope, a p = b p) := by
  constructor
  · rintro ⟨seed,good,reads⟩
    have both := Bool.and_eq_true_iff.mp good
    exact ⟨seed,seed,⟨seed,both.1,fun _ _ => rfl⟩,⟨seed,both.2,fun _ _ => rfl⟩,
      fun p h => reads p ((mem_restrict ..).mp h).1, fun p h => reads p ((mem_restrict ..).mp h).1,fun _ _ => rfl⟩
  · rintro ⟨leftPort,rightPort,⟨a,hA,bitsA⟩,⟨b,hB,bitsB⟩,givenA,givenB,contact⟩
    refine combine within hA hB ?_ ?_ ?_
    · intro p found
      exact (bitsA p ((mem_regionUnion ..).mpr (Or.inl found))).trans (givenA p found)
    · intro p found
      exact (bitsB p ((mem_regionUnion ..).mpr (Or.inl found))).trans (givenB p found)
    · intro p shared
      have pA := (mem_regionUnion (restrict boundary left.scope) (restrict left.scope right.scope) p).mpr (Or.inr shared)
      obtain ⟨hA,hB⟩ := (mem_restrict ..).mp shared
      have pB := (mem_regionUnion (restrict boundary right.scope) (restrict right.scope left.scope) p).mpr
        (Or.inr ((mem_restrict ..).mpr ⟨hB,hA⟩))
      exact (bitsA p pA).trans ((contact p shared).trans (bitsB p pB).symm)

private theorem replace_in_context {source replacement context : SeparatorTree α} {exposed port : List α}
    {pin : α → Bool} (outside : ∀ p ∈ exposed, p ∈ context.scope ∨ p ∈ port)
    (contact : ∀ p ∈ replacement.scope, p ∈ context.scope → p ∈ port)
    (transfer : ∀ seed, source.realizes port seed → replacement.realizes port seed) :
    (join source context).realizes exposed pin → (join replacement context).realizes exposed pin := by
  rintro ⟨seed,good,reads⟩
  have original := Bool.and_eq_true_iff.mp good
  obtain ⟨piece,valid,matching⟩ := transfer seed ⟨seed,original.1,fun _ _ => rfl⟩
  have agrees : compatibleRegions context.scope replacement.scope seed piece :=
    fun p ctx localMember => (matching p (contact p localMember ctx)).symm
  let combined := pasteRegion context.scope seed piece
  have glued := pasteRegion_accepts context.localCongr replacement.localCongr original.2 valid agrees
  refine ⟨combined,(by simpa only [accepts,Bool.and_comm] using glued),?_⟩
  intro p known
  by_cases owned : p ∈ context.scope
  · exact (pasteRegion_left _ _ _ _ owned).trans (reads p known)
  · have inPort := (outside p known).resolve_left owned
    change (if p ∈ context.scope then seed p else piece p) = pin p
    rw [if_neg owned,matching p inPort,reads p known]

/-- Two alternatives with the same visible relation can be substituted in
    a larger expression, even if their interior coordinates differ. -/
theorem substitute_left (original replacement context : SeparatorTree α) (exposed port : List α)
    (exposedCovered : ∀ p ∈ exposed, p ∈ context.scope ∨ p ∈ port)
    (contactOriginal : ∀ p ∈ original.scope, p ∈ context.scope → p ∈ port)
    (contactReplacement : ∀ p ∈ replacement.scope, p ∈ context.scope → p ∈ port)
    (sameBehavior : ∀ seed, original.realizes port seed ↔ replacement.realizes port seed) (pin : α → Bool) :
    (join original context).realizes exposed pin ↔ (join replacement context).realizes exposed pin :=
  ⟨replace_in_context exposedCovered contactReplacement (fun a => (sameBehavior a).mp),
    replace_in_context exposedCovered contactOriginal (fun a => (sameBehavior a).mpr)⟩

theorem scope_assoc (a b c : SeparatorTree α) : (join (join a b) c).scope = (join a (join b c)).scope :=
  regionUnion_assoc ..

omit [DecidableEq α] in
theorem realizes_assoc (a b c : SeparatorTree α) (exposed : List α) (seed : α → Bool) :
    (join (join a b) c).realizes exposed seed ↔ (join a (join b c)).realizes exposed seed := by
  simp only [realizes,accepts,Bool.and_assoc]

private def freeCells (sites boundary : List α) : List α :=
  sites.filter fun p => !boundary.contains p

private def leafKeeps (clause : LocalClause α) (boundary : List α) (pin : α → Bool) : Bool :=
  (assignments (freeCells clause.sites boundary)).any fun row =>
    clause.accepts (pasteRegion boundary pin row)

private theorem leafKeeps_exact (clause : LocalClause α) (boundary : List α) (pin : α → Bool) :
    leafKeeps clause boundary pin = true ↔ (leaf clause).realizes boundary pin := by
  simp only [leafKeeps,List.any_eq_true,realizes,accepts]
  constructor
  · rintro ⟨row,_,good⟩
    exact ⟨pasteRegion boundary pin row,good,pasteRegion_left boundary pin row⟩
  · rintro ⟨seed,good,ends⟩
    obtain ⟨row,mem,reads⟩ := assignments_cover (freeCells clause.sites boundary) seed
    refine ⟨row,mem,(clause.localCongr _ _ ?_).trans good⟩
    intro p here
    by_cases fixed : p ∈ boundary
    · exact (pasteRegion_left _ _ _ _ fixed).trans (ends p fixed).symm
    · apply (if_neg fixed).trans
      have bit : boundary.contains p = false :=
        Bool.eq_false_iff.mpr (fun present => fixed (List.contains_iff_mem.mp present))
      exact reads p (List.mem_filter.mpr ⟨here,by simp only [bit,Bool.not_false]⟩)

private def joinKeeps (boundary left right : List α)
    (leftRows rightRows : List (α → Bool)) (pin : α → Bool) : Bool :=
  leftRows.any fun a =>
    agrees (restrict boundary left) a pin && (rightRows.any fun b =>
      agrees (restrict boundary right) b pin && agrees (restrict left right) a b)

/-- The two child tables are built once and joined by the complete shared-cell assignment. -/
@[nospecialize] def table : SeparatorTree α → List α → List (α → Bool)
  | .leaf clause, boundary => (assignments boundary).filter (leafKeeps clause boundary)
  | .join left right, boundary =>
    let leftRows := left.table (childBoundary boundary left.scope right.scope)
    let rightRows := right.table (childBoundary boundary right.scope left.scope)
    (assignments boundary).filter (joinKeeps boundary left.scope right.scope leftRows rightRows)

theorem table_length (tree : SeparatorTree α) (boundary : List α) :
    (tree.table boundary).length ≤ 2^boundary.length := by
  cases tree <;> simp only [table,← assignments_length boundary] <;> exact List.length_filter_le ..

private theorem joinKeeps_exact {left right : SeparatorTree α} {boundary : List α} {pin : α → Bool}
    {rows cols : List (α → Bool)}
    (within : ∀ p ∈ boundary, p ∈ (join left right).scope)
    (lo : ∀ a, (∃ v ∈ rows, ∀ p ∈ childBoundary boundary left.scope right.scope, v p = a p) ↔
      left.realizes (childBoundary boundary left.scope right.scope) a)
    (hi : ∀ b, (∃ v ∈ cols, ∀ p ∈ childBoundary boundary right.scope left.scope, v p = b p) ↔
      right.realizes (childBoundary boundary right.scope left.scope) b) :
    joinKeeps boundary left.scope right.scope rows cols pin = true ↔ (join left right).realizes boundary pin := by
  rw [realizes_join left right boundary pin within]
  simp only [joinKeeps,List.any_eq_true,Bool.and_eq_true,agrees_iff]
  constructor
  · rintro ⟨a,member,pinsA,b,isIn,pinsB,meet⟩
    exact ⟨a,b,(lo a).mp ⟨a,member,fun _ _ => rfl⟩,(hi b).mp ⟨b,isIn,fun _ _ => rfl⟩,pinsA,pinsB,meet⟩
  · rintro ⟨a,b,okA,okB,readA,readB,agree⟩
    obtain ⟨u,memU,uFits⟩ := (lo a).mpr okA
    obtain ⟨v,memV,vFits⟩ := (hi b).mpr okB
    refine ⟨u,memU,?_,v,memV,?_,?_⟩
    · intro p here
      exact (uFits p ((mem_regionUnion ..).mpr (Or.inl here))).trans (readA p here)
    · intro p here
      exact (vFits p ((mem_regionUnion ..).mpr (Or.inl here))).trans (readB p here)
    · intro p here
      obtain ⟨ha,hb⟩ := (mem_restrict ..).mp here
      exact (uFits p ((mem_regionUnion ..).mpr (Or.inr here))).trans ((agree p here).trans
        (vFits p ((mem_regionUnion ..).mpr (Or.inr ((mem_restrict ..).mpr ⟨hb,ha⟩)))).symm)

omit [DecidableEq α] in
private theorem replace_pins (tree : SeparatorTree α) (boundary : List α) {a b : α → Bool}
    (same : ∀ p ∈ boundary, a p = b p) : tree.realizes boundary a → tree.realizes boundary b := by
  rintro ⟨seed,good,read⟩
  exact ⟨seed,good,fun p member => (read p member).trans (same p member)⟩

private theorem filter_exact (tree : SeparatorTree α) (boundary : List α) (f : (α → Bool) → Bool)
    (precise : ∀ a, f a = true ↔ tree.realizes boundary a) (pin : α → Bool) :
    (∃ a ∈ (assignments boundary).filter f, ∀ p ∈ boundary, a p = pin p) ↔ tree.realizes boundary pin := by
  constructor
  · rintro ⟨a,member,same⟩
    exact replace_pins tree boundary same ((precise a).mp (List.mem_filter.mp member).2)
  · intro found
    obtain ⟨a,member,same⟩ := assignments_cover boundary pin
    exact ⟨a,List.mem_filter.mpr ⟨member,(precise a).mpr
      (replace_pins tree boundary (fun p h => (same p h).symm) found)⟩,same⟩

theorem table_exact (tree : SeparatorTree α) (boundary : List α)
    (within : ∀ p ∈ boundary, p ∈ tree.scope) (pin : α → Bool) :
    (∃ row ∈ tree.table boundary, ∀ p ∈ boundary, row p = pin p) ↔ tree.realizes boundary pin := by
  induction tree generalizing boundary pin with
  | leaf clause =>
    exact filter_exact (leaf clause) boundary _ (leafKeeps_exact clause boundary) pin
  | join left right lo hi =>
    apply filter_exact (join left right) boundary _ _ pin
    intro a
    exact joinKeeps_exact within
      (lo _ (childBoundary_subset boundary left.scope right.scope))
      (hi _ (childBoundary_subset boundary right.scope left.scope))

@[nospecialize] def feasible (tree : SeparatorTree α) (boundary : List α) (pin : α → Bool) : Bool :=
  (tree.table boundary).any fun row => agrees boundary row pin

theorem feasible_exact (tree : SeparatorTree α) (boundary : List α)
    (within : ∀ p ∈ boundary, p ∈ tree.scope) (pin : α → Bool) :
    tree.feasible boundary pin = true ↔ tree.realizes boundary pin := by
  simp only [feasible,List.any_eq_true,agrees_iff,table_exact tree boundary within]

/-- Maximum of the induced separator sizes and the input scopes scanned at leaves. -/
@[nospecialize] def width : SeparatorTree α → List α → Nat
  | .leaf clause, boundary => max boundary.length clause.sites.length
  | .join left right, boundary =>
    max boundary.length (max
      (left.width (childBoundary boundary left.scope right.scope))
      (right.width (childBoundary boundary right.scope left.scope)))

theorem width_disjoint (left right : SeparatorTree α) (separate : ∀ p ∈ left.scope, p ∉ right.scope) :
    (join left right).width [] = max (left.width []) (right.width []) := by
  have reverse : ∀ p ∈ right.scope, p ∉ left.scope := fun p hr hl => separate p hl hr
  simp only [width,childBoundary_disjoint left.scope right.scope separate,
    childBoundary_disjoint right.scope left.scope reverse,List.length_nil,Nat.zero_max]

theorem boundary_le_width (tree : SeparatorTree α) (boundary : List α) :
    boundary.length ≤ tree.width boundary := by
  cases tree <;> exact Nat.le_max_left ..

def nodeCount : SeparatorTree α → Nat
  | .leaf _ => 1
  | .join left right => 1+left.nodeCount+right.nodeCount

/-- Counts candidate tuples by overestimating the number of successful rows
    in each projected child table. Comparison costs within a tuple are separate. -/
def candidateBound : SeparatorTree α → List α → Nat
  | .leaf clause, boundary => 2^(boundary.length+clause.sites.length)
  | .join left right, boundary =>
    let leftPort := childBoundary boundary left.scope right.scope
    let rightPort := childBoundary boundary right.scope left.scope
    2^(boundary.length+leftPort.length+rightPort.length) +
      left.candidateBound leftPort + right.candidateBound rightPort

theorem joinCandidates_bound (left right : SeparatorTree α) (boundary : List α) :
    (assignments boundary).length *
      (left.table (childBoundary boundary left.scope right.scope)).length *
      (right.table (childBoundary boundary right.scope left.scope)).length ≤
      2^(boundary.length+(childBoundary boundary left.scope right.scope).length+
        (childBoundary boundary right.scope left.scope).length) := by
  simp only [assignments_length,Nat.pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_refl _) (table_length ..)) (table_length ..)

theorem candidateBound_le (tree : SeparatorTree α) (boundary : List α) (maxWidth : Nat)
    (narrow : tree.width boundary ≤ maxWidth) :
    tree.candidateBound boundary ≤ tree.nodeCount * 2^(3*maxWidth) := by
  induction tree generalizing boundary with
  | leaf clause =>
    have a : boundary.length ≤ maxWidth := Nat.le_trans (Nat.le_max_left ..) narrow
    have b : clause.sites.length ≤ maxWidth := Nat.le_trans (Nat.le_max_right ..) narrow
    simp only [candidateBound,nodeCount,Nat.one_mul]
    exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
  | join left right lo hi =>
    let a := childBoundary boundary left.scope right.scope
    let b := childBoundary boundary right.scope left.scope
    have d : boundary.length ≤ maxWidth := Nat.le_trans (Nat.le_max_left ..) narrow
    have l : left.width a ≤ maxWidth := Nat.le_trans (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..)) narrow
    have r : right.width b ≤ maxWidth := Nat.le_trans (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)) narrow
    have sa := Nat.le_trans (left.boundary_le_width a) l
    have sb := Nat.le_trans (right.boundary_le_width b) r
    have here : 2^(boundary.length+a.length+b.length) ≤ 2^(3*maxWidth) :=
      Nat.pow_le_pow_right (n := 2) (by decide) (by omega)
    change 2^(boundary.length+a.length+b.length)+left.candidateBound a+right.candidateBound b ≤
      (1+left.nodeCount+right.nodeCount)*2^(3*maxWidth)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add here (lo a l)) (hi b r)

end SeparatorTree
end CVLab

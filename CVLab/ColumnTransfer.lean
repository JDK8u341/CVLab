import CVLab.ColumnSweep

namespace CVLab.ColumnSweep

open SeparatorTree (agrees assignments restrict)

variable {α β : Type} [DecidableEq α]

def bag (slices : Int → List α) (center : Int) : List α :=
  slices (center-1) ++ slices center ++ slices (center+1)

omit [DecidableEq α] in
theorem bag_length (slices : Int → List α) (cap : Nat) (sizes : ∀ col, (slices col).length ≤ cap)
    (center : Int) : (bag slices center).length ≤ 3*cap := by
  have a := sizes (center-1)
  have b := sizes center
  have c := sizes (center+1)
  simp only [bag,List.length_append]
  omega

omit [DecidableEq α] in
theorem bag_contains {rank : α → Int} {slices : Int → List α} {center : Int} {p : α}
    (listed : p ∈ slices (rank p)) (lower : center-1 ≤ rank p) (upper : rank p ≤ center+1) :
    p ∈ bag slices center := by
  have h : rank p = center-1 ∨ rank p = center ∨ rank p = center+1 := by omega
  rcases h with l | m | r
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (l ▸ listed))))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (m ▸ listed))))
  · exact List.mem_append.mpr (Or.inr (r ▸ listed))

omit [DecidableEq α] in
theorem bag_bounds {rank : α → Int} {slices : Int → List α}
    (sound : ∀ col p, p ∈ slices col → rank p = col)
    {center : Int} {p : α} (listed : p ∈ bag slices center) :
    center-1 ≤ rank p ∧ rank p ≤ center+1 := by
  simp only [bag,List.mem_append] at listed
  rcases listed with (left | middle) | right
  · rw [sound _ _ left]
    omega
  · rw [sound _ _ middle]
    omega
  · rw [sound _ _ right]
    omega

private theorem restrict_column {rank : α → Int} (slices : Int → List α)
    (sound : ∀ col p, p ∈ slices col → rank p = col) (col center : Int) :
    (slices col).filter (bag slices center).contains =
      if center-1 ≤ col ∧ col ≤ center+1 then slices col else [] := by
  by_cases near : center-1 ≤ col ∧ col ≤ center+1
  · rw [if_pos near,List.filter_eq_self]
    intro p present
    apply List.contains_iff_mem.mpr
    have x := sound col p present
    exact bag_contains (rank := rank) (by rwa [x]) (by rw [x]; exact near.1) (by rw [x]; exact near.2)
  · rw [if_neg near,List.filter_eq_nil_iff]
    intro p existsInCol isInBag
    have bounds := bag_bounds sound (List.contains_iff_mem.mp isInBag)
    rw [sound col p existsInCol] at bounds
    exact near bounds

theorem contact_columns {rank : α → Int} (slices : Int → List α)
    (sound : ∀ col p, p ∈ slices col → rank p = col) (a b : Int) :
    restrict (bag slices a) (bag slices b) =
      (if b-1 ≤ a-1 ∧ a-1 ≤ b+1 then slices (a-1) else []) ++
      (if b-1 ≤ a ∧ a ≤ b+1 then slices a else []) ++
      (if b-1 ≤ a+1 ∧ a+1 ≤ b+1 then slices (a+1) else []) := by
  change ((slices (a-1) ++ slices a ++ slices (a+1)).filter (bag slices b).contains) = _
  rw [List.filter_append,List.filter_append,restrict_column slices sound,restrict_column slices sound,
    restrict_column slices sound]

theorem adjacent_contact {rank : α → Int} (slices : Int → List α)
    (sound : ∀ col p, p ∈ slices col → rank p = col) (left : Int) :
    restrict (bag slices left) (bag slices (left+1)) = slices left ++ slices (left+1) := by
  rw [contact_columns slices sound,if_neg (by omega),if_pos (by omega),if_pos (by omega),List.nil_append]

theorem separated_contact {rank : α → Int} (slices : Int → List α)
    (sound : ∀ col p, p ∈ slices col → rank p = col) (a b : Int) (far : a+3 ≤ b) :
    restrict (bag slices a) (bag slices b) = [] := by
  rw [contact_columns slices sound,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  rfl

def scanPort (slices : Int → List α) (owner : β → Int) : List β → List α
  | [] => []
  | a::_ => bag slices (owner a)

/-- Transfer the entire Boolean relation on the next port to the current
    one. The only communication is the physical overlap of the two ports. -/
@[nospecialize] def transfer (accept : (α → Bool) → Bool) (here next : List α) (states : List (α → Bool)) :
    List (α → Bool) :=
  let shared := restrict here next
  (assignments here).filter fun pin => accept pin && states.any (agrees shared pin)

/-- This right-to-left scan reads just one clause and two bounded bags
    at each step. The suffix scopes are used only in its correctness proof. -/
@[nospecialize] def rows (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int) :
    List β → List (α → Bool)
  | [] => [fun _ => false]
  | a::tail =>
    transfer (clause a).accepts (bag slices (owner a)) (scanPort slices owner tail) (rows clause slices owner tail)

theorem rows_length (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int) (actions : List β) :
    (rows clause slices owner actions).length ≤ 2^(scanPort slices owner actions).length := by
  cases actions with
  | nil => exact Nat.le_refl _
  | cons a tail =>
    simp only [rows,scanPort,transfer,← SeparatorTree.assignments_length]
    exact List.length_filter_le ..

omit [DecidableEq α] in
private theorem key_eq_iff (sites : List α) (a b : α → Bool) :
    sites.map a = sites.map b ↔ agrees sites a b = true := by
  rw [SeparatorTree.agrees_iff]
  constructor
  · intro equal p present
    induction sites with
    | nil => simp at present
    | cons first later ih =>
      obtain ⟨head,tail⟩ := List.cons.inj equal
      rcases List.mem_cons.mp present with rfl | after
      · exact head
      · exact ih tail after
  · exact List.map_congr_left

/-- Index the possible assignments on the common sites once for the step. -/
@[nospecialize] def transferIndexed (accept : (α → Bool) → Bool) (here next : List α)
    (states : List (α → Bool)) : List (α → Bool) :=
  let shared := restrict here next
  let keys : Std.TreeSet (List Bool) := Std.TreeSet.ofList (states.map (fun row => shared.map row))
  (assignments here).filter fun pin => accept pin && decide (shared.map pin ∈ keys)

theorem transferIndexed_eq (accept : (α → Bool) → Bool) (here next : List α)
    (states : List (α → Bool)) :
    transferIndexed accept here next states = transfer accept here next states := by
  unfold transferIndexed transfer
  apply List.filter_congr
  intro row _
  apply congrArg (fun ok => accept row && ok)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_map,List.any_eq_true]
  constructor
  · rintro ⟨prior,mem,same⟩
    exact ⟨prior,mem,(key_eq_iff ..).mp same.symm⟩
  · rintro ⟨prior,mem,same⟩
    exact ⟨prior,mem,((key_eq_iff ..).mpr same).symm⟩

theorem transfer_union (accept : (α → Bool) → Bool) (here next : List α)
    (left right : List (α → Bool)) (row : α → Bool) :
    row ∈ transferIndexed accept here next (left++right) ↔
      row ∈ transferIndexed accept here next left ∨ row ∈ transferIndexed accept here next right := by
  simp only [transferIndexed_eq,transfer,List.mem_filter,Bool.and_eq_true,List.any_append,Bool.or_eq_true]
  constructor
  · rintro ⟨member,valid,h | h⟩
    · exact Or.inl ⟨member,valid,h⟩
    · exact Or.inr ⟨member,valid,h⟩
  · rintro (⟨member,valid,h⟩ | ⟨member,valid,h⟩)
    · exact ⟨member,valid,Or.inl h⟩
    · exact ⟨member,valid,Or.inr h⟩

@[nospecialize] private def push (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int)
    (later : List α × List (α → Bool)) (a : β) : List α × List (α → Bool) :=
  let here := bag slices (owner a)
  (here,transferIndexed (clause a).accepts here later.1 later.2)

/-- Open-ended transfer permits one independently scanned block to be used
    as the incoming relation of another block. -/
@[nospecialize] def runFrom (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int)
    (actions : List β) (later : List α × List (α → Bool)) : List α × List (α → Bool) :=
  actions.reverse.foldl (push clause slices owner) later

theorem runFrom_append (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int)
    (earlier later : List β) (state : List α × List (α → Bool)) :
    runFrom clause slices owner (earlier++later) state =
      runFrom clause slices owner earlier (runFrom clause slices owner later state) := by
  simp only [runFrom,List.reverse_append,List.foldl_append]

/-- The executable fold keeps one current relation and its port. -/
@[nospecialize] def run (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int)
    (actions : List β) : List α × List (α → Bool) :=
  runFrom clause slices owner actions ([],[fun _ => false])

theorem run_eq (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int) (actions : List β) :
    run clause slices owner actions = (scanPort slices owner actions,rows clause slices owner actions) := by
  induction actions with
  | nil => rfl
  | cons a tail ih =>
    rw [run,runFrom,List.reverse_cons,List.foldl_append]
    change push clause slices owner (run clause slices owner tail) a = _
    rw [ih]
    simp only [push,scanPort,rows,transferIndexed_eq]

section Exact

variable (clause : β → LocalClause α) (rank : α → Int) (slices : Int → List α) (owner : β → Int)

private theorem suffix_contact (a : β) (tail : List β)
    (sound : ∀ col p, p ∈ slices col → rank p = col)
    (sorted : (a::tail).Pairwise (fun u v => owner u ≤ owner v))
    (locality : ∀ b ∈ tail, ∀ p ∈ (clause b).sites, p ∈ slices (rank p) ∧
      owner b-1 ≤ rank p ∧ rank p ≤ owner b+1) :
    ∀ p ∈ (tree clause tail).scope, p ∈ bag slices (owner a) → p ∈ scanPort slices owner tail := by
  intro p inScope here
  obtain ⟨b,used,site⟩ := (mem_scope clause tail p).mp inScope
  cases tail with
  | nil => simp at used
  | cons next rest =>
    have atNext := List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2
    have high := (bag_bounds sound here).2
    have nextOwner := (List.pairwise_cons.mp sorted).1 next List.mem_cons_self
    have beginBefore : owner next ≤ owner b := by
      rcases List.mem_cons.mp used with rfl | right
      · exact Int.le_refl _
      · exact atNext.1 b right
    obtain ⟨existsInSlice,low,_⟩ := locality b used p site
    exact bag_contains existsInSlice (by omega) (by omega)

theorem rows_exact (actions : List β)
    (sound : ∀ col p, p ∈ slices col → rank p = col)
    (sorted : actions.Pairwise (fun a b => owner a ≤ owner b))
    (locality : ∀ a ∈ actions, ∀ p ∈ (clause a).sites, p ∈ slices (rank p) ∧
      owner a-1 ≤ rank p ∧ rank p ≤ owner a+1)
    (pin : α → Bool) :
    (∃ row ∈ rows clause slices owner actions, ∀ p ∈ scanPort slices owner actions, row p = pin p) ↔
      (tree clause actions).realizes (scanPort slices owner actions) pin := by
  induction actions generalizing pin with
  | nil => simp [rows,scanPort,tree,SeparatorTree.realizes,SeparatorTree.accepts]
  | cons a tail ih =>
    let here := bag slices (owner a)
    let next := scanPort slices owner tail
    let shared := restrict here next
    have tailLocal b h := locality b (List.mem_cons_of_mem _ h)
    have tailSorted := (List.pairwise_cons.mp sorted).2
    have required (p : α) (listed : p ∈ (clause a).sites) : p ∈ here := by
      obtain ⟨inside,lo,hi⟩ := locality a List.mem_cons_self p listed
      exact bag_contains inside lo hi
    have contact := suffix_contact clause rank slices owner a tail sound sorted tailLocal
    change (∃ row ∈ transfer (clause a).accepts here next (rows clause slices owner tail),
      ∀ p ∈ here, row p = pin p) ↔
        ∃ seed, ((clause a).accepts seed && (tree clause tail).accepts seed) = true ∧
          ∀ p ∈ here, seed p = pin p
    constructor
    · rintro ⟨row,passes,pinRead⟩
      have fits := (List.mem_filter.mp passes).2
      have ⟨localGood,nextGood⟩ := Bool.and_eq_true_iff.mp fits
      obtain ⟨edge,onTable,contactEqual⟩ := List.any_eq_true.mp nextGood
      have onMeet := (SeparatorTree.agrees_iff shared row edge).mp contactEqual
      obtain ⟨seed,tailGood,tailReads⟩ := (ih tailSorted tailLocal edge).mp ⟨edge,onTable,fun _ _ => rfl⟩
      let full := pasteRegion here row seed
      refine ⟨full,Bool.and_eq_true_iff.mpr ⟨?_,?_⟩,?_⟩
      · exact ((clause a).localCongr full row
          (fun p listed => pasteRegion_left _ _ _ p (required p listed))).trans localGood
      · apply Eq.trans ((tree clause tail).localCongr full seed ?_) tailGood
        intro p inside
        by_cases h : p ∈ here
        · have there := contact p inside h
          have same := onMeet p ((SeparatorTree.mem_restrict ..).mpr ⟨h,there⟩)
          exact (pasteRegion_left _ _ _ p h).trans (same.trans (tailReads p there).symm)
        · exact if_neg h
      · intro p h
        exact (pasteRegion_left _ _ _ p h).trans (pinRead p h)
    · rintro ⟨seed,good,reads⟩
      obtain ⟨aGood,tailGood⟩ := Bool.and_eq_true_iff.mp good
      obtain ⟨row,inside,values⟩ := SeparatorTree.assignments_cover here seed
      obtain ⟨edge,onTable,edgeValues⟩ := (ih tailSorted tailLocal seed).mpr ⟨seed,tailGood,fun _ _ => rfl⟩
      have aGoodRow := ((clause a).localCongr row seed (fun p listed => values p (required p listed))).trans aGood
      have sharedAgree : agrees shared row edge = true := by
        apply (SeparatorTree.agrees_iff shared row edge).mpr
        intro p h
        obtain ⟨left,right⟩ := (SeparatorTree.mem_restrict ..).mp h
        exact (values p left).trans (edgeValues p right).symm
      have has := List.any_eq_true.mpr ⟨edge,onTable,sharedAgree⟩
      exact ⟨row,List.mem_filter.mpr ⟨inside,Bool.and_eq_true_iff.mpr ⟨aGoodRow,has⟩⟩,
        fun p h => (values p h).trans (reads p h)⟩

@[nospecialize] def feasible (actions : List β) : Bool := !(run clause slices owner actions).2.isEmpty

theorem feasible_exact (actions : List β) (sound : ∀ col p, p ∈ slices col → rank p = col)
    (sorted : actions.Pairwise (fun a b => owner a ≤ owner b))
    (locality : ∀ a ∈ actions, ∀ p ∈ (clause a).sites, p ∈ slices (rank p) ∧
      owner a-1 ≤ rank p ∧ rank p ≤ owner a+1) :
    feasible clause slices owner actions = true ↔ ∃ seed, (tree clause actions).accepts seed = true := by
  have nonempty : feasible clause slices owner actions = true ↔ ∃ row, row ∈ rows clause slices owner actions := by
    simp only [feasible,run_eq]
    cases rows clause slices owner actions <;> simp
  rw [nonempty]
  constructor
  · rintro ⟨row,present⟩
    obtain ⟨seed,good,_⟩ := (rows_exact clause rank slices owner actions sound sorted locality row).mp
      ⟨row,present,fun _ _ => rfl⟩
    exact ⟨seed,good⟩
  · rintro ⟨seed,good⟩
    obtain ⟨row,present,_⟩ := (rows_exact clause rank slices owner actions sound sorted locality seed).mpr
      ⟨seed,good,fun _ _ => rfl⟩
    exact ⟨row,present⟩

end Exact

/-- Count one projected key per row of the next table and one potential
    lookup per current candidate row. The ordered-set operations are separate. -/
def rowVisits (slices : Int → List α) (owner : β → Int) : List β → Nat
  | [] => 0
  | a::tail => (2^(bag slices (owner a)).length + 2^(scanPort slices owner tail).length) + rowVisits slices owner tail

theorem step_rowVisits (clause : β → LocalClause α) (slices : Int → List α) (owner : β → Int)
    (a : β) (tail : List β) :
    (assignments (bag slices (owner a))).length + (run clause slices owner tail).2.length ≤
      2^(bag slices (owner a)).length + 2^(scanPort slices owner tail).length := by
  rw [run_eq,SeparatorTree.assignments_length]
  exact Nat.add_le_add_left (rows_length clause slices owner tail) _

omit [DecidableEq α] in
theorem rowVisits_le (slices : Int → List α) (cap : Nat) (sizes : ∀ col, (slices col).length ≤ cap)
    (owner : β → Int) (actions : List β) :
    rowVisits slices owner actions ≤ actions.length * (2*2^(3*cap)) := by
  induction actions with
  | nil => exact Nat.zero_le _
  | cons a tail ih =>
    have current := bag_length slices cap sizes (owner a)
    have downstream : (scanPort slices owner tail).length ≤ 3*cap := by
      cases tail with
      | nil => exact Nat.zero_le _
      | cons b more => exact bag_length slices cap sizes (owner b)
    have thisStep : 2^(bag slices (owner a)).length + 2^(scanPort slices owner tail).length ≤ 2*2^(3*cap) := by
      have a := Nat.pow_le_pow_right (n := 2) (by decide) current
      have b := Nat.pow_le_pow_right (n := 2) (by decide) downstream
      omega
    simp only [rowVisits,List.length_cons,Nat.add_mul,Nat.one_mul]
    simpa only [Nat.add_comm] using Nat.add_le_add thisStep ih

end CVLab.ColumnSweep

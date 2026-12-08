import Std

namespace CVLab.OrderedRangeFold

/-- Trees of equal height can be linked without changing their left-to-right order. -/
inductive Tree (α : Type u) : Nat → Type u where
  | leaf (key : Nat) (value : α) : Tree α 0
  | node {d : Nat} (first last : Nat) (value : α) (left right : Tree α d) : Tree α (d+1)

def Tree.first : Tree α d → Nat
  | .leaf key _ => key
  | .node key _ _ _ _ => key

def Tree.last : Tree α d → Nat
  | .leaf key _ => key
  | .node _ key _ _ _ => key

def Tree.value : Tree α d → α
  | .leaf _ value | .node _ _ value _ _ => value

def Tree.entries : Tree α d → List (Nat × α)
  | .leaf key value => [(key,value)]
  | .node _ _ _ left right => left.entries ++ right.entries

def fold (op : α → α → α) (empty : α) (entries : List (Nat × α)) : α :=
  entries.foldr (fun entry rest => op entry.2 rest) empty

theorem fold_append (op : α → α → α) (empty : α)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (leftId : ∀ a, op empty a = a)
    (a b : List (Nat × α)) : fold op empty (a ++ b) = op (fold op empty a) (fold op empty b) := by
  induction a with
  | nil => exact (leftId _).symm
  | cons x rest ih =>
    change op x.2 (fold op empty (rest ++ b)) = op (op x.2 (fold op empty rest)) (fold op empty b)
    rw [ih,assoc]

inductive Tree.Good (op : α → α → α) : {d : Nat} → Tree α d → Prop where
  | leaf {k : Nat} {v : α} : Good op (.leaf k v)
  | node {a b : Tree α d} : Good op a → Good op b → a.last < b.first →
    Good op (.node a.first b.last (op a.value b.value) a b)

private theorem Tree.good_bounds {op : α → α → α} {t : Tree α d} (ok : t.Good op) :
    (t.first ≤ t.last) ∧ (∀ key value, (key,value) ∈ t.entries → t.first ≤ key ∧ key ≤ t.last) := by
  induction ok with
  | leaf => simp [Tree.first,Tree.last,Tree.entries]
  | @node depth a b _ _ apart ihA ihB =>
    refine ⟨by change a.first ≤ b.last; omega,?_⟩
    intro key value listed
    rcases List.mem_append.mp listed with left | right
    · obtain ⟨hi,lo⟩ := ihA.2 key value left
      change a.first ≤ key ∧ key ≤ b.last
      omega
    · obtain ⟨hi,lo⟩ := ihB.2 key value right
      change a.first ≤ key ∧ key ≤ b.last
      omega

private theorem Tree.ends_mem {op : α → α → α} {t : Tree α d} (ok : t.Good op) :
    (∃ v, (t.first,v) ∈ t.entries) ∧ ∃ v, (t.last,v) ∈ t.entries := by
  induction ok with
  | leaf => simp [Tree.first,Tree.last,Tree.entries]
  | @node depth a b _ _ _ ihA ihB =>
    obtain ⟨⟨v,lo⟩,_⟩ := ihA
    obtain ⟨_,⟨w,hi⟩⟩ := ihB
    exact ⟨⟨v,List.mem_append_left _ lo⟩,⟨w,List.mem_append_right _ hi⟩⟩

private theorem Tree.good_value (op : α → α → α) (empty : α) {t : Tree α d} (ok : t.Good op)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (leftId : ∀ a, op empty a = a)
    (rightId : ∀ a, op a empty = a) : t.value = fold op empty t.entries := by
  induction ok with
  | leaf => simp [Tree.value,Tree.entries,fold,rightId]
  | @node depth a b _ _ _ ihA ihB =>
    change op a.value b.value = fold op empty (a.entries ++ b.entries)
    rw [fold_append op empty assoc leftId,ihA,ihB]

/-- Search a half-open interval in a tree, recycling cached folds of covered subtrees. -/
def Tree.query (op : α → α → α) (empty : α) (lo hi : Nat) (t : Tree α d) : α :=
  if hi ≤ lo ∨ t.last < lo ∨ hi ≤ t.first then empty
  else if lo ≤ t.first ∧ t.last < hi then t.value
  else match t with
    | .leaf _ _ => empty
    | .node _ _ _ a b => op (a.query op empty lo hi) (b.query op empty lo hi)

def inside (lo hi : Nat) (entry : Nat × α) : Bool := decide (lo ≤ entry.1 ∧ entry.1 < hi)

private theorem Tree.query_exact (op : α → α → α) (empty : α) (lo hi : Nat) {t : Tree α d} (ok : t.Good op)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (leftId : ∀ a, op empty a = a)
    (rightId : ∀ a, op a empty = a) :
    t.query op empty lo hi = fold op empty (t.entries.filter (inside lo hi)) := by
  have bounds := Tree.good_bounds ok
  rw [Tree.query.eq_def]
  by_cases miss : hi ≤ lo ∨ t.last < lo ∨ hi ≤ t.first
  · rw [if_pos miss]
    have emptyFilter : t.entries.filter (inside lo hi) = [] := List.filter_eq_nil_iff.mpr (by
      rintro ⟨key,val⟩ used accepted
      have between := bounds.2 key val used
      simp only [inside,decide_eq_true_eq] at accepted
      omega)
    rw [emptyFilter]
    rfl
  · rw [if_neg miss]
    by_cases covers : lo ≤ t.first ∧ t.last < hi
    · rw [if_pos covers]
      have fullFilter : t.entries.filter (inside lo hi) = t.entries := List.filter_eq_self.mpr (by
        rintro ⟨key,val⟩ used
        have between := bounds.2 key val used
        exact decide_eq_true (by omega))
      rw [fullFilter]
      exact good_value _ _ ok assoc leftId rightId
    · rw [if_neg covers]
      cases ok with
      | leaf =>
        simp only [Tree.first,Tree.last] at miss covers
        omega
      | @node depth a b left right sep =>
        rw [Tree.entries,List.filter_append,fold_append op empty assoc leftId]
        change op (a.query op empty lo hi) (b.query op empty lo hi) = _
        rw [Tree.query_exact op empty lo hi left assoc leftId rightId,
          Tree.query_exact op empty lo hi right assoc leftId rightId]
termination_by d
decreasing_by all_goals omega

abbrev Forest (α : Type u) := List (Σ d, Tree α d)

def entries (forest : Forest α) : List (Nat × α) := forest.flatMap fun t => t.2.entries

def Forest.Good (op : α → α → α) (forest : Forest α) : Prop :=
  (∀ t ∈ forest, t.2.Good op) ∧ (entries forest).Pairwise (fun a b => a.1 < b.1)

theorem Forest.empty_good (op : α → α → α) : (show Forest α from []).Good op := by
  simp [Forest.Good,entries]

private def carry (op : α → α → α) (t : Σ d, Tree α d) : Forest α → Forest α
  | [] => [t]
  | head::tail =>
    if h : t.1 = head.1 then
      let b : Tree α t.1 := h.symm ▸ head.2
      carry op ⟨t.1+1,.node t.2.first b.last (op t.2.value b.value) t.2 b⟩ tail
    else t::head::tail

private theorem carry_entries (op : α → α → α) (t : Σ d, Tree α d) (forest : Forest α) :
    entries (carry op t forest) = t.2.entries ++ entries forest := by
  induction forest generalizing t with
  | nil => simp [carry,entries]
  | cons head tail ih =>
    rcases t with ⟨d,a⟩
    rcases head with ⟨h,b⟩
    by_cases same : d = h
    · subst h
      rw [carry,dif_pos rfl,ih]
      simp only [Tree.entries,entries,List.flatMap_cons,List.append_assoc]
    · simp [carry,same,entries]

private theorem carry_good (op : α → α → α) (t : Σ d, Tree α d) (forest : Forest α)
    (before : Forest.Good op (t::forest)) : Forest.Good op (carry op t forest) := by
  induction forest generalizing t with
  | nil => exact before
  | cons head tail ih =>
    rcases t with ⟨d,a⟩
    rcases head with ⟨h,b⟩
    by_cases same : d = h
    · subst h
      have goodA := before.1 ⟨d,a⟩ List.mem_cons_self
      have goodB := before.1 ⟨d,b⟩ (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨_,⟨x,last⟩⟩ := Tree.ends_mem goodA
      obtain ⟨⟨y,first⟩,_⟩ := Tree.ends_mem goodB
      have order := List.pairwise_append.mp before.2
      have apart := order.2.2 (a.last,x) last (b.first,y) (List.mem_append_left _ first)
      rw [carry,dif_pos rfl]
      apply ih
      refine ⟨?_,?_⟩
      · intro t used
        rcases List.mem_cons.mp used with rfl | later
        · exact .node goodA goodB apart
        · exact before.1 t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later))
      · simpa only [entries,List.flatMap_cons,Tree.entries,List.append_assoc] using before.2
    · simpa only [carry,dif_neg same] using before

/-- Prepend a new least key. Carrying only merges adjacent trees of equal height. -/
def push (op : α → α → α) (key : Nat) (value : α) (forest : Forest α) : Forest α :=
  carry op ⟨0,.leaf key value⟩ forest

theorem push_entries (op : α → α → α) (key : Nat) (value : α) (forest : Forest α) :
    entries (push op key value forest) = (key,value)::entries forest :=
  carry_entries op ⟨0,.leaf key value⟩ forest

theorem push_good (op : α → α → α) (key : Nat) (value : α) (forest : Forest α)
    (ok : forest.Good op) (least : ∀ e ∈ entries forest, key < e.1) : (push op key value forest).Good op := by
  apply carry_good
  refine ⟨?_,List.pairwise_cons.mpr ⟨least,ok.2⟩⟩
  intro t used
  rcases List.mem_cons.mp used with rfl | later
  · exact .leaf
  · exact ok.1 t later

theorem Tree.entries_length (tree : Tree α d) : tree.entries.length = 2^d := by
  induction tree with
  | leaf => rfl
  | node _ _ _ _ _ left right => simp [Tree.entries,left,right,Nat.pow_succ,Nat.mul_two]

def Ranked (forest : Forest α) : Prop := forest.Pairwise (fun a b => a.1 < b.1)

private theorem carry_ranked (op : α → α → α) (t : Σ d, Tree α d) (forest : Forest α)
    (ranked : Ranked forest) (low : ∀ other ∈ forest, t.1 ≤ other.1) : Ranked (carry op t forest) := by
  induction forest generalizing t with
  | nil => exact List.pairwise_singleton _ _
  | cons head tail ih =>
    have ordered := List.pairwise_cons.mp ranked
    rcases t with ⟨d,a⟩
    rcases head with ⟨h,b⟩
    by_cases same : d = h
    · subst h
      rw [carry,dif_pos rfl]
      apply ih _ ordered.2
      intro t used
      exact Nat.succ_le_of_lt (ordered.1 t used)
    · rw [carry,dif_neg same]
      refine List.pairwise_cons.mpr ⟨?_,ranked⟩
      intro t used
      rcases List.mem_cons.mp used with rfl | inTail
      · have bound := low ⟨h,b⟩ List.mem_cons_self
        change d ≤ h at bound
        change d < h
        omega
      · exact Nat.lt_of_le_of_lt (low _ List.mem_cons_self) (ordered.1 t inTail)

theorem push_ranked (op : α → α → α) (key : Nat) (value : α) (forest : Forest α) (ranked : Ranked forest) :
    Ranked (push op key value forest) := carry_ranked _ _ _ ranked (fun _ _ => Nat.zero_le _)

private theorem depth_le_log (forest : Forest α) (t : Σ d, Tree α d) (mem : t ∈ forest) :
    t.1 ≤ (entries forest).length.log2 := by
  have below : t.2.entries.length ≤ (entries forest).length := by
    obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
    simp only [entries,List.flatMap_append,List.flatMap_cons,List.length_append]
    omega
  rw [Tree.entries_length] at below
  exact (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) below))).mpr below

private theorem increasing_length (xs : List Nat) (ord : xs.Pairwise (· < ·)) (lo hi : Nat)
    (bounds : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) : xs.length ≤ hi+1-lo := by
  induction xs generalizing lo with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨before,after⟩ := bounds x List.mem_cons_self
    have tail := ih (List.pairwise_cons.mp ord).2 (x+1) fun y mem =>
      ⟨List.rel_of_pairwise_cons ord mem,(bounds y (List.mem_cons_of_mem _ mem)).2⟩
    simp only [List.length_cons]
    omega

theorem forest_count (forest : Forest α) (ranked : Ranked forest) : forest.length ≤ (entries forest).length.log2+1 := by
  have pairwise := (List.pairwise_map.mpr ranked : (forest.map Sigma.fst).Pairwise (· < ·))
  have members (d : Nat) (mem : d ∈ forest.map Sigma.fst) : 0 ≤ d ∧ d ≤ (entries forest).length.log2 := by
    obtain ⟨t,listed,rfl⟩ := List.mem_map.mp mem
    exact ⟨Nat.zero_le _,depth_le_log forest t listed⟩
  simpa only [List.length_map,Nat.sub_zero] using increasing_length _ pairwise 0 _ members

/-- Count the nodes visited by the same pruning decisions as `Tree.query`. -/
def Tree.visits (lo hi : Nat) (t : Tree α d) : Nat :=
  if hi ≤ lo ∨ t.last < lo ∨ hi ≤ t.first then 1
  else if lo ≤ t.first ∧ t.last < hi then 1
  else match t with
    | .leaf _ _ => 1
    | .node _ _ _ a b => 1 + a.visits lo hi + b.visits lo hi

private def splitAt (lo hi key : Nat) : Nat := if lo < key ∧ key ≤ hi then 1 else 0

private theorem splitAt_sum (a b c d key : Nat) (left : a ≤ b) (disjoint : b < c) (right : c ≤ d) :
    splitAt a b key + splitAt c d key ≤ splitAt a d key := by
  unfold splitAt
  split <;> split <;> split <;> omega

private theorem Tree.visits_split {op : α → α → α} (lo hi : Nat) {t : Tree α d} (ok : t.Good op) :
    t.visits lo hi ≤ 1+2*d*(splitAt t.first t.last lo+splitAt t.first t.last hi) := by
  induction ok with
  | leaf => simp [Tree.visits]
  | @node depth a b goodA goodB disjoint ihA ihB =>
    have lower := (Tree.good_bounds goodA).1
    have upperB := (Tree.good_bounds goodB).1
    change (Tree.node a.first b.last (op a.value b.value) a b).visits lo hi ≤
      1+2*(depth+1)*(splitAt a.first b.last lo+splitAt a.first b.last hi)
    change (if hi ≤ lo ∨ b.last < lo ∨ hi ≤ a.first then 1 else
        if lo ≤ a.first ∧ b.last < hi then 1 else 1+a.visits lo hi+b.visits lo hi) ≤ _
    split
    · omega
    · rename_i present
      split
      · omega
      · rename_i clipping
        let left := splitAt a.first a.last lo+splitAt a.first a.last hi
        let right := splitAt b.first b.last lo+splitAt b.first b.last hi
        let full := splitAt a.first b.last lo+splitAt a.first b.last hi
        have budget : left+right ≤ full := by
          have one := splitAt_sum a.first a.last b.first b.last lo lower disjoint upperB
          have two := splitAt_sum a.first a.last b.first b.last hi lower disjoint upperB
          dsimp [left,right,full]
          omega
        have charged : 1 ≤ full := by dsimp [full,splitAt]; split <;> split <;> omega
        have combined := Nat.mul_le_mul_left (2*depth) budget
        rw [Nat.mul_add] at combined
        change a.visits lo hi ≤ 1+2*depth*left at ihA
        change b.visits lo hi ≤ 1+2*depth*right at ihB
        change 1+a.visits lo hi+b.visits lo hi ≤ 1+2*(depth+1)*full
        have expand : 2*(depth+1)*full = 2*depth*full+2*full := by rw [Nat.mul_succ,Nat.add_mul]
        rw [expand]
        omega

def visits (forest : Forest α) (lo hi : Nat) : Nat := forest.foldr (fun tree count => tree.2.visits lo hi+count) 0

private def charges (forest : Forest α) (w : Nat) : Nat :=
  forest.foldr (fun t n => splitAt t.2.first t.2.last w+n) 0

private theorem charges_zero (forest : Forest α) (w : Nat) (absent : ∀ s ∈ forest, splitAt s.2.first s.2.last w = 0) :
    charges forest w = 0 := by
  induction forest with
  | nil => rfl
  | cons s rest ih =>
    change splitAt s.2.first s.2.last w + charges rest w = 0
    rw [absent s List.mem_cons_self,ih (fun t used => absent t (List.mem_cons_of_mem _ used))]

private theorem charges_le_one (op : α → α → α) (forest : Forest α) (ok : forest.Good op) (w : Nat) : charges forest w ≤ 1 := by
  induction forest with
  | nil => exact Nat.zero_le _
  | cons t tail ih =>
    have edge := ok.1 t List.mem_cons_self
    have tails : Forest.Good op tail := ⟨fun s used => ok.1 _ (List.mem_cons_of_mem _ used),(List.pairwise_append.mp ok.2).2.1⟩
    change splitAt t.2.first t.2.last w + charges tail w ≤ 1
    by_cases hit : t.2.first < w ∧ w ≤ t.2.last
    · obtain ⟨_,⟨a,finish⟩⟩ := Tree.ends_mem edge
      have order := (List.pairwise_append.mp ok.2).2.2 (t.2.last,a) finish
      have none : ∀ s ∈ tail, splitAt s.2.first s.2.last w = 0 := by
        intro s found
        obtain ⟨⟨b,atStart⟩,_⟩ := Tree.ends_mem (tails.1 s found)
        have earlier := order (s.2.first,b) (List.mem_flatMap.mpr ⟨s,found,atStart⟩)
        exact if_neg (fun found => by omega)
      have zero := charges_zero tail w none
      simp [splitAt,hit,zero]
    · simpa [splitAt,hit] using ih tails

private theorem visits_with_depth (op : α → α → α) (forest : Forest α) (ok : forest.Good op)
    (lo hi height : Nat) (depths : ∀ t ∈ forest, t.1 ≤ height) :
    visits forest lo hi ≤ forest.length+2*height*(charges forest lo+charges forest hi) := by
  induction forest with
  | nil => simp [visits,charges]
  | cons t tail ih =>
    have tails : Forest.Good op tail := ⟨fun s used => ok.1 _ (List.mem_cons_of_mem _ used),(List.pairwise_append.mp ok.2).2.1⟩
    have next := ih tails (fun s used => depths s (List.mem_cons_of_mem _ used))
    have current := Tree.visits_split lo hi (ok.1 t List.mem_cons_self)
    have h := depths t List.mem_cons_self
    have upper := Nat.mul_le_mul_right (splitAt t.2.first t.2.last lo+splitAt t.2.first t.2.last hi)
      (Nat.mul_le_mul_left 2 h)
    simp only [visits,charges,List.foldr_cons,List.length_cons,Nat.mul_add] at next upper current ⊢
    omega

/-- Arbitrary half-open intervals inspect at most five times the binary depth, plus one. -/
theorem visits_bound (op : α → α → α) (forest : Forest α) (ok : forest.Good op) (ranked : Ranked forest)
    (lo hi : Nat) : visits forest lo hi ≤ 5*(entries forest).length.log2+1 := by
  let h := (entries forest).length.log2
  have bound := visits_with_depth op forest ok lo hi h (depth_le_log forest)
  have count := forest_count forest ranked
  have budget : charges forest lo+charges forest hi ≤ 2 := by
    have a := charges_le_one op forest ok lo
    have b := charges_le_one op forest ok hi
    omega
  have scaled := Nat.mul_le_mul_left (2*h) budget
  rw [Nat.mul_two] at scaled
  omega

def query (op : α → α → α) (empty : α) (lo hi : Nat) (forest : Forest α) : α :=
  forest.foldr (fun t rest => op (t.2.query op empty lo hi) rest) empty

theorem query_exact (op : α → α → α) (empty : α) (lo hi : Nat) (forest : Forest α)
    (ok : forest.Good op) (assoc : ∀ a b c, op (op a b) c = op a (op b c))
    (leftId : ∀ a, op empty a = a) (rightId : ∀ a, op a empty = a) :
    query op empty lo hi forest = fold op empty ((entries forest).filter (inside lo hi)) := by
  induction forest with
  | nil => rfl
  | cons t tail ih =>
    have insideTree := ok.1 t List.mem_cons_self
    have insideTail : Forest.Good op tail := ⟨fun t used => ok.1 t (List.mem_cons_of_mem _ used),(List.pairwise_append.mp ok.2).2.1⟩
    change op (t.2.query op empty lo hi) (query op empty lo hi tail) =
      fold op empty ((t.2.entries ++ entries tail).filter (inside lo hi))
    rw [List.filter_append,fold_append op empty assoc leftId,ih insideTail,Tree.query_exact op empty lo hi insideTree assoc leftId rightId]

structure Interval where
  lo : Nat
  hi : Nat

def Interval.contains (range : Interval) (key : Nat) : Bool := decide (range.lo ≤ key ∧ key < range.hi)

/-- Clip each interval to the half-open range `[lo, hi)`, dropping empty pieces. -/
private def clip (lo hi : Nat) (source : List Interval) : List Interval :=
  source.filterMap fun original =>
    let left := max lo original.lo
    let right := min hi original.hi
    if left < right then some ⟨left,right⟩ else none

private theorem clip_sub (lo hi : Nat) (source : List Interval) (piece : Interval) (used : piece ∈ clip lo hi source) :
    ∃ original ∈ source, original.lo ≤ piece.lo ∧ piece.hi ≤ original.hi ∧ lo ≤ piece.lo ∧ piece.hi ≤ hi := by
  obtain ⟨original,listed,entry⟩ := List.mem_filterMap.mp used
  dsimp only at entry
  split at entry
  · cases Option.some.inj entry
    exact ⟨original,listed,Nat.le_max_right ..,Nat.min_le_right ..,Nat.le_max_left ..,Nat.min_le_left ..⟩
  · contradiction

private theorem clip_ordered (lo hi : Nat) (source : List Interval)
    (ordered : source.Pairwise (fun a b => a.hi ≤ b.lo)) : (clip lo hi source).Pairwise (fun a b => a.hi ≤ b.lo) := by
  induction source with
  | nil => exact .nil
  | cons first rest ih =>
    have tail := ih (List.pairwise_cons.mp ordered).2
    by_cases present : max lo first.lo < min hi first.hi
    · have shape : clip lo hi (first::rest) = ⟨max lo first.lo,min hi first.hi⟩ :: clip lo hi rest := by
        simp only [clip,List.filterMap_cons,if_pos present]
      rw [shape,List.pairwise_cons]
      refine ⟨?_,tail⟩
      intro b used
      obtain ⟨original,listed,below,_,_⟩ := clip_sub lo hi rest b used
      exact Nat.le_trans (Nat.min_le_right ..) (Nat.le_trans (List.rel_of_pairwise_cons ordered listed) below)
    · have shape : clip lo hi (first::rest) = clip lo hi rest := by
        simp only [clip,List.filterMap_cons,if_neg present]
      rwa [shape]

private theorem clip_covers (lo hi : Nat) (source : List Interval) (key : Nat) :
    (clip lo hi source).any (·.contains key) = true ↔
      source.any (·.contains key) = true ∧ lo ≤ key ∧ key < hi := by
  simp only [List.any_eq_true,Interval.contains,decide_eq_true_eq]
  constructor
  · rintro ⟨piece,used,inside⟩
    obtain ⟨original,listed,a,b,c,d⟩ := clip_sub lo hi source piece used
    exact ⟨⟨original,listed,by omega⟩,by omega⟩
  · rintro ⟨⟨span,used,inside⟩,lower,upper⟩
    let cut : Interval := ⟨max lo span.lo,min hi span.hi⟩
    have low : cut.lo ≤ key := Nat.max_le.mpr ⟨lower,inside.1⟩
    have high : key < cut.hi := Nat.lt_min.mpr ⟨upper,inside.2⟩
    refine ⟨cut,List.mem_filterMap.mpr ⟨span,used,?_⟩,low,high⟩
    exact if_pos (Nat.lt_of_le_of_lt low high)

def taggedBand (lo hi : Nat) (tag : σ) (enabled : Bool) (source : List Interval) : List (Interval × σ) :=
  if enabled then (clip lo hi source).map (·,tag) else []

theorem taggedBand_sub (lo hi : Nat) (tag : σ) (enabled : Bool) (source : List Interval)
    (pair : Interval × σ) (used : pair ∈ taggedBand lo hi tag enabled source) :
    lo ≤ pair.1.lo ∧ pair.1.hi ≤ hi := by
  cases enabled <;> simp only [taggedBand,if_true,if_false,Bool.false_eq_true,List.not_mem_nil] at used
  obtain ⟨piece,listed,rfl⟩ := List.mem_map.mp used
  obtain ⟨_,_,_,_,lower,upper⟩ := clip_sub lo hi source piece listed
  exact ⟨lower,upper⟩

theorem taggedBand_ordered (lo hi : Nat) (tag : σ) (enabled : Bool) (source : List Interval)
    (ordered : source.Pairwise (fun a b => a.hi ≤ b.lo)) :
    (taggedBand lo hi tag enabled source).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  cases enabled
  · exact .nil
  · exact (clip_ordered lo hi source ordered).map _ (fun _ _ h => h)

theorem taggedBand_length (lo hi : Nat) (tag : σ) (enabled : Bool) (source : List Interval) :
    (taggedBand lo hi tag enabled source).length ≤ source.length := by
  cases enabled
  · simp [taggedBand]
  · simpa only [taggedBand,if_true,List.length_map,clip] using List.length_filterMap_le _ source

theorem taggedBand_covers (lo hi : Nat) (tag state : σ) (enabled : Bool) (source : List Interval) (key : Nat) :
    (∃ span, (span,state) ∈ taggedBand lo hi tag enabled source ∧ span.contains key = true) ↔
      state = tag ∧ enabled = true ∧ source.any (·.contains key) = true ∧ lo ≤ key ∧ key < hi := by
  cases enabled
  · simp [taggedBand]
  · simp only [taggedBand,if_true,List.mem_map,Prod.mk.injEq,and_true,true_and]
    constructor
    · rintro ⟨_,⟨span,used,rfl,rfl⟩,hit⟩
      exact ⟨rfl,(clip_covers lo hi source key).mp (List.any_eq_true.mpr ⟨span,used,hit⟩)⟩
    · rintro ⟨rfl,fit⟩
      obtain ⟨span,used,hit⟩ := List.any_eq_true.mp ((clip_covers lo hi source key).mpr fit)
      exact ⟨span,⟨span,used,rfl,rfl⟩,hit⟩

def queryMany (op : α → α → α) (empty : α) (forest : Forest α) (ranges : List Interval) : α :=
  ranges.foldr (fun span rest => op (query op empty span.lo span.hi forest) rest) empty

private theorem filter_split (xs : List (Nat × α)) (low high : Nat × α → Bool)
    (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (before : ∀ a b, low a = true → high b = true → a.1 < b.1) :
    xs.filter (fun e => low e || high e) = xs.filter low ++ xs.filter high := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have prior := ih (List.pairwise_cons.mp ordered).2
    cases lowX : low x <;> cases highX : high x
    · simp [List.filter_cons,lowX,highX,prior]
    · have empty : rest.filter low = [] := List.filter_eq_nil_iff.mpr fun y used hit => by
        have less := before y x hit highX
        have greater := List.rel_of_pairwise_cons ordered used
        omega
      simp [List.filter_cons,lowX,highX,prior,empty]
    · simp [List.filter_cons,lowX,highX,prior]
    · have bad := before x x lowX highX
      omega

theorem queryMany_exact (op : α → α → α) (empty : α) (forest : Forest α) (ranges : List Interval)
    (ok : forest.Good op) (separated : ranges.Pairwise (fun a b => a.hi ≤ b.lo))
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (leftId : ∀ a, op empty a = a)
    (rightId : ∀ a, op a empty = a) :
    queryMany op empty forest ranges =
      fold op empty ((entries forest).filter fun e => ranges.any (fun span => span.contains e.1)) := by
  induction ranges with
  | nil =>
    have cleared : (entries forest).filter (fun _ => false) = [] := List.filter_eq_nil_iff.mpr (by simp)
    change empty = fold op empty ((entries forest).filter (fun _ => false))
    rw [cleared]
    rfl
  | cons span rest ih =>
    have next := ih (List.pairwise_cons.mp separated).2
    have before (a b : Nat × α) (lo : span.contains a.1 = true)
        (hi : rest.any (fun s => s.contains b.1) = true) : a.1 < b.1 := by
      obtain ⟨later,used,atB⟩ := List.any_eq_true.mp hi
      have sep := List.rel_of_pairwise_cons separated used
      simp only [Interval.contains,decide_eq_true_eq] at lo atB
      omega
    change op (query op empty span.lo span.hi forest) (queryMany op empty forest rest) =
      fold op empty ((entries forest).filter fun e => span.contains e.1 || rest.any (fun s => s.contains e.1))
    rw [filter_split _ _ _ ok.2 before,fold_append op empty assoc leftId,query_exact _ _ _ _ _ ok assoc leftId rightId,next]
    rfl

/-- The first interval containing the key supplies its tag. -/
def taggedAt (ranges : List (Interval × σ)) (key : Nat) : Option σ :=
  (ranges.find? fun item => item.1.contains key).map Prod.snd

private theorem taggedAt_cons (span : Interval) (tag : σ) (rest : List (Interval × σ)) (key : Nat) :
    taggedAt ((span,tag)::rest) key = if span.contains key then some tag else taggedAt rest key := by
  cases hit : span.contains key <;> simp [taggedAt,List.find?_cons,hit]

theorem taggedAt_some {ranges : List (Interval × σ)} {key : Nat} {tag : σ}
    (hit : taggedAt ranges key = some tag) : ∃ span, (span,tag) ∈ ranges ∧ span.contains key = true := by
  unfold taggedAt at hit
  obtain ⟨⟨span,value⟩,found,equal⟩ := Option.map_eq_some'.mp hit
  subst tag
  have contains := List.find?_some (p := fun item : Interval × σ => item.1.contains key) found
  exact ⟨span,List.mem_of_find?_eq_some found,contains⟩

theorem taggedAt_eq_some {ranges : List (Interval × σ)} {key : Nat} {tag : σ}
    (ordered : ranges.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    taggedAt ranges key = some tag ↔ ∃ span, (span,tag) ∈ ranges ∧ span.contains key = true := by
  refine ⟨taggedAt_some,?_⟩
  induction ranges with
  | nil => simp
  | cons item rest ih =>
    rcases item with ⟨first,value⟩
    rintro ⟨span,used,contains⟩
    rw [taggedAt_cons]
    rcases List.mem_cons.mp used with eq | later
    · cases eq
      simp [contains]
    · have before := List.rel_of_pairwise_cons ordered later
      have outside : first.contains key = false := by
        apply Bool.eq_false_iff.mpr
        intro hit
        change first.hi ≤ span.lo at before
        simp only [Interval.contains,decide_eq_true_eq] at hit contains
        omega
      simp only [outside,Bool.false_eq_true,if_false]
      exact ih (List.pairwise_cons.mp ordered).2 ⟨span,later,contains⟩

/-- Intersect a set of intervals with enabled tagged bands, in band order. -/
def restrictTagged (source : List Interval) (enabled : σ → Bool) (bands : List (Interval × σ)) :
    List (Interval × σ) :=
  bands.flatMap fun (span,tag) => taggedBand span.lo span.hi tag (enabled tag) source

theorem restrictTagged_length (source : List Interval) (enabled : σ → Bool) (bands : List (Interval × σ)) :
    (restrictTagged source enabled bands).length ≤ bands.length*source.length := by
  induction bands with
  | nil => simp [restrictTagged]
  | cons first rest ih =>
    have bound := taggedBand_length first.1.lo first.1.hi first.2 (enabled first.2) source
    simp only [restrictTagged,List.flatMap_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul] at ih ⊢
    omega

theorem restrictTagged_ordered (source : List Interval) (enabled : σ → Bool) (bands : List (Interval × σ))
    (sourceOrdered : source.Pairwise (fun a b => a.hi ≤ b.lo))
    (bandsOrdered : bands.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    (restrictTagged source enabled bands).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  induction bands with
  | nil => exact .nil
  | cons first rest ih =>
    simp only [restrictTagged,List.flatMap_cons,List.pairwise_append]
    refine ⟨taggedBand_ordered _ _ _ _ _ sourceOrdered,ih (List.pairwise_cons.mp bandsOrdered).2,?_⟩
    intro x inFirst y inRest
    obtain ⟨later,used,inLater⟩ := List.mem_flatMap.mp inRest
    have order := List.rel_of_pairwise_cons bandsOrdered used
    have hi := (taggedBand_sub first.1.lo first.1.hi first.2 (enabled first.2) source x inFirst).2
    have lo := (taggedBand_sub later.1.lo later.1.hi later.2 (enabled later.2) source y inLater).1
    exact Nat.le_trans hi (Nat.le_trans order lo)

private theorem restrictTagged_member (source : List Interval) (enabled : σ → Bool)
    (bands : List (Interval × σ)) (key : Nat) (tag : σ) :
    (∃ span, (span,tag) ∈ restrictTagged source enabled bands ∧ span.contains key = true) ↔
      (∃ span, (span,tag) ∈ bands ∧ span.contains key = true) ∧
        enabled tag = true ∧ source.any (·.contains key) = true := by
  constructor
  · rintro ⟨part,used,hit⟩
    obtain ⟨⟨span,state⟩,inBands,inPart⟩ := List.mem_flatMap.mp used
    obtain ⟨rfl,on,inSource,lower,upper⟩ :=
      (taggedBand_covers span.lo span.hi state tag (enabled state) source key).mp ⟨part,inPart,hit⟩
    exact ⟨⟨span,inBands,by simp [Interval.contains,lower,upper]⟩,on,inSource⟩
  · rintro ⟨⟨span,used,hit⟩,on,inSource⟩
    have inside : span.lo ≤ key ∧ key < span.hi := by simpa [Interval.contains] using hit
    obtain ⟨part,inPart,covered⟩ :=
      (taggedBand_covers span.lo span.hi tag tag (enabled tag) source key).mpr ⟨rfl,on,inSource,inside⟩
    exact ⟨part,List.mem_flatMap.mpr ⟨(span,tag),used,inPart⟩,covered⟩

theorem restrictTagged_exact (source : List Interval) (enabled : σ → Bool) (bands : List (Interval × σ))
    (key : Nat) (sourceOrdered : source.Pairwise (fun a b => a.hi ≤ b.lo))
    (bandsOrdered : bands.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    taggedAt (restrictTagged source enabled bands) key =
      (taggedAt bands key).bind (fun tag => if source.any (·.contains key) && enabled tag then some tag else none) := by
  apply Option.ext
  intro tag
  change taggedAt (restrictTagged source enabled bands) key = some tag ↔
    (taggedAt bands key).bind (fun t => if source.any (·.contains key) && enabled t then some t else none) = some tag
  rw [taggedAt_eq_some (restrictTagged_ordered source enabled bands sourceOrdered bandsOrdered),
    restrictTagged_member,← taggedAt_eq_some bandsOrdered]
  cases atBand : taggedAt bands key with
  | none => simp
  | some actual =>
    cases source.any (·.contains key) <;> cases enabled actual <;>
      simp_all [and_comm]

private def transitionBands (next : σ → Option τ) (bands : List (Interval × σ)) : List (Interval × τ) :=
  bands.filterMap fun (span,tag) => (next tag).map (span,·)

private theorem transitionBands_ordered (next : σ → Option τ) (bands : List (Interval × σ))
    (ordered : bands.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    (transitionBands next bands).Pairwise (fun a b => a.1.hi ≤ b.1.lo) := by
  apply List.Pairwise.filterMap _ _ ordered
  intro a b before x hx y hy
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hx
  obtain ⟨_,_,rfl⟩ := Option.map_eq_some'.mp hy
  exact before

private theorem transitionBands_exact (next : σ → Option τ) (bands : List (Interval × σ)) (key : Nat)
    (ordered : bands.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    taggedAt (transitionBands next bands) key = (taggedAt bands key).bind next := by
  apply Option.ext
  intro result
  change taggedAt (transitionBands next bands) key = some result ↔ (taggedAt bands key).bind next = some result
  rw [taggedAt_eq_some (transitionBands_ordered next bands ordered)]
  constructor
  · rintro ⟨span,used,inside⟩
    obtain ⟨⟨base,tag⟩,listed,hit⟩ := List.mem_filterMap.mp used
    obtain ⟨value,accepted,same⟩ := Option.map_eq_some'.mp hit
    cases same
    rw [(taggedAt_eq_some ordered).mpr ⟨span,listed,inside⟩]
    exact accepted
  · intro hit
    cases found : taggedAt bands key with
    | none => simp [found] at hit
    | some tag =>
      have accepted : next tag = some result := by simpa [found] using hit
      obtain ⟨span,listed,inside⟩ := taggedAt_some found
      exact ⟨span,List.mem_filterMap.mpr ⟨(span,tag),listed,by simp [accepted]⟩,inside⟩

/-- Each surviving interval carries the result of its transition, in original address order. -/
def restrictTransitions (source : List Interval) (next : σ → Option τ) (bands : List (Interval × σ)) :
    List (Interval × τ) :=
  restrictTagged source (fun _ => true) (transitionBands next bands)

theorem restrictTransitions_length (source : List Interval) (next : σ → Option τ) (bands : List (Interval × σ)) :
    (restrictTransitions source next bands).length ≤ bands.length*source.length :=
  Nat.le_trans (restrictTagged_length _ _ _) (Nat.mul_le_mul_right _ (List.length_filterMap_le _ _))

theorem restrictTransitions_ordered (source : List Interval) (next : σ → Option τ) (bands : List (Interval × σ))
    (sourceOrdered : source.Pairwise (fun a b => a.hi ≤ b.lo))
    (bandsOrdered : bands.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    (restrictTransitions source next bands).Pairwise (fun a b => a.1.hi ≤ b.1.lo) :=
  restrictTagged_ordered _ _ _ sourceOrdered (transitionBands_ordered next bands bandsOrdered)

theorem restrictTransitions_exact (source : List Interval) (next : σ → Option τ) (bands : List (Interval × σ))
    (key : Nat) (sourceOrdered : source.Pairwise (fun a b => a.hi ≤ b.lo))
    (bandsOrdered : bands.Pairwise (fun a b => a.1.hi ≤ b.1.lo)) :
    taggedAt (restrictTransitions source next bands) key =
      if source.any (·.contains key) then (taggedAt bands key).bind next else none := by
  rw [restrictTransitions,restrictTagged_exact _ _ _ _ sourceOrdered (transitionBands_ordered _ _ bandsOrdered),
    transitionBands_exact _ _ _ bandsOrdered]
  cases source.any (·.contains key) <;> cases (taggedAt bands key).bind next <;> rfl

/-- Group a sorted stream by tagged intervals, preserving its order within and across groups. -/
theorem filterMap_tagged_cons (xs : List (Nat × α)) (project : α → σ → β) (span : Interval) (tag : σ)
    (rest : List (Interval × σ)) (ordered : xs.Pairwise (fun a b => a.1 < b.1))
    (separated : ∀ item ∈ rest, span.hi ≤ item.1.lo) :
    xs.filterMap (fun e => (taggedAt ((span,tag)::rest) e.1).map (fun label => (e.1,project e.2 label))) =
      ((xs.filter fun e => span.contains e.1).map fun e => (e.1,project e.2 tag)) ++
        xs.filterMap (fun e => (taggedAt rest e.1).map (fun label => (e.1,project e.2 label))) := by
  induction xs with
  | nil => rfl
  | cons x tail ih =>
    have later := ih (List.pairwise_cons.mp ordered).2
    cases has : span.contains x.1 with
    | false =>
      cases tagged : taggedAt rest x.1 with
      | none =>
        rw [List.filterMap_cons,taggedAt_cons,if_neg (by simp [has])]
        simp [List.filter_cons,has,tagged,later]
      | some state =>
        obtain ⟨after,used,atX⟩ := taggedAt_some tagged
        have afterSpan := separated (after,state) used
        change span.hi ≤ after.lo at afterSpan
        have empty : tail.filter (fun e => span.contains e.1) = [] := List.filter_eq_nil_iff.mpr fun e listed => by
          have gt := List.rel_of_pairwise_cons ordered listed
          simp only [Interval.contains,decide_eq_true_eq] at atX
          simp only [Interval.contains,decide_eq_true_eq]
          omega
        rw [List.filterMap_cons,taggedAt_cons,if_neg (by simp [has])]
        simp [List.filter_cons,has,tagged,later,empty]
    | true =>
      have gone : taggedAt rest x.1 = none := by
        cases used : taggedAt rest x.1 with
        | none => rfl
        | some state =>
          obtain ⟨after,found,cover⟩ := taggedAt_some used
          have afterSpan := separated (after,state) found
          change span.hi ≤ after.lo at afterSpan
          simp only [Interval.contains,decide_eq_true_eq] at has cover
          omega
      rw [List.filterMap_cons,taggedAt_cons,if_pos has]
      simp [List.filter_cons,has,gone,later]

end CVLab.OrderedRangeFold

import CVLab.HighLifeBoundaryPricePatch

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

private theorem count_of_nodup {α : Type u} [BEq α] [LawfulBEq α] (xs : List α)
    (unique : xs.Nodup) (x : α) : xs.count x = (xs.contains x).toNat := by
  induction xs with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp unique
    by_cases same : head = x
    · subst head
      simp [List.count_cons,List.count_eq_zero_of_not_mem absent]
    · simp [List.count_cons,beq_iff_eq,same,Ne.symm same,ih rest]

private theorem countP_disjoint_or {α : Type u} (xs : List α) (p q : α → Bool)
    (disjoint : ∀ x, p x = true → q x = false) :
    xs.countP (fun x => p x || q x) = xs.countP p+xs.countP q := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases on : p x with
    | true => simp [List.countP_cons,on,disjoint x on,ih]; omega
    | false => simp [List.countP_cons,on,ih]; omega

private theorem countP_contains_eq_sum {α : Type u} [BEq α] [LawfulBEq α] (candidates known : List α)
    (unique : known.Nodup) :
    candidates.countP known.contains = (known.map (fun key => candidates.count key)).sum := by
  induction known with
  | nil => simp
  | cons key keys ih =>
    obtain ⟨absent,more⟩ := List.nodup_cons.mp unique
    simp only [List.contains_cons,List.map_cons,List.sum_cons,List.count_eq_countP (a := key)]
    change candidates.countP (fun x => x == key || keys.contains x) = _
    rw [countP_disjoint_or _ _ _ ?_]
    rw [ih more]
    intro x equal
    have same := beq_iff_eq.mp equal
    subst x
    exact Bool.eq_false_iff.mpr (fun seen => absent (List.contains_iff_mem.mp seen))

private theorem foldl_add_eq_sum {α : Type u} (xs : List α) (f : α → Nat) (initial : Nat) :
    xs.foldl (fun total x => total+f x) initial = initial+(xs.map f).sum := by
  induction xs generalizing initial with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,List.map_cons,List.sum_cons,ih]; omega

namespace JoinPlan

variable {k slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}
variable {leaves : Vector (Leaf base) slots}

private theorem summaries_unique (items : List (Leaf base)) :
    (summarize items).ends.Nodup ∧ (summarize items).starts.Nodup := by
  constructor <;> unfold summarize List.Nodup <;>
    exact Std.TreeSet.distinct_toList.imp (fun other same => other (Std.compare_eq_iff_eq.mpr same))

/-- The multiplicity of one ordered key in the two directional cut products. -/
def cutMultiplicity (classify : Fin k → Nat) (a b : LeafPorts k) (key : Edge k) : Nat :=
  if classify key.1 == classify key.2 then
    (a.ends.contains key.1 && b.starts.contains key.2).toNat +
    (b.ends.contains key.1 && a.starts.contains key.2).toNat
  else 0

private theorem directional_count (classify : Fin k → Nat) (ends starts : List (Fin k))
    (endsUnique : ends.Nodup) (startsUnique : starts.Nodup) (key : Edge k) :
    (productProbeKeysFrom classify ends starts).count key =
      (if classify key.1 == classify key.2 then ends.contains key.1 && starts.contains key.2 else false).toNat := by
  rw [count_of_nodup _ (productProbeKeysFrom_nodup classify endsUnique startsUnique)]
  congr 1
  rcases key with ⟨x,y⟩
  apply Bool.eq_iff_iff.mpr
  by_cases same : classify x = classify y <;> simp [same,mem_productProbeKeysFrom,List.contains_iff_mem]

theorem SpanProbeTable.cutMultiplicity_eq (table : SpanProbeTable leaves classify) (key : Edge k)
    {s l r : Nat} (fits : s+l+r ≤ slots) :
    cutMultiplicity classify (table.directory s l) (table.directory (s+l) r) key =
      (table.keys s l r).count key := by
  rw [table.exactDirectory s l (by omega),table.exactDirectory (s+l) r fits,table.exactKeys s l r fits]
  let a := summarize (slice leaves.toList s l)
  let b := summarize (slice leaves.toList (s+l) r)
  have aUnique := summaries_unique (slice leaves.toList s l)
  have bUnique := summaries_unique (slice leaves.toList (s+l) r)
  change cutMultiplicity classify a b key =
    (productProbeKeysFrom classify a.ends b.starts ++ productProbeKeysFrom classify b.ends a.starts).count key
  rw [List.count_append,directional_count _ _ _ aUnique.1 bUnique.2,
      directional_count _ _ _ bUnique.1 aUnique.2]
  unfold cutMultiplicity
  split <;> rfl

private theorem count_key_delta (xs : List (Edge k)) (key : Edge k)
    (before after : Edge k → Bool) (same : ∀ other, other ≠ key → before other = after other) :
    xs.countP before + (if after key then xs.count key else 0) =
    xs.countP after + (if before key then xs.count key else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases equal : x = key
    · subst x
      cases old : before key <;> cases new : after key <;>
        simp [List.count_cons,List.countP_cons,old,new] at ih ⊢ <;> omega
    · simp only [List.count_cons,List.countP_cons,beq_iff_eq,equal,if_false,Nat.add_zero,same x equal]
      omega

/-- Exact correction for one changed bit, expressed without subtraction.
A key present in both directional products contributes twice. -/
theorem SpanProbeTable.cutCount_delta (table : SpanProbeTable leaves classify) (key : Edge k)
    (before after : Edge k → Bool) (same : ∀ other, other ≠ key → before other = after other)
    {s l r : Nat} (fits : s+l+r ≤ slots) :
    let copies := cutMultiplicity classify (table.directory s l) (table.directory (s+l) r) key
    (table.keys s l r).countP before + (if after key then copies else 0) =
    (table.keys s l r).countP after + (if before key then copies else 0) := by
  dsimp only
  rw [table.cutMultiplicity_eq key fits]
  exact count_key_delta _ key before after same

theorem SpanProbeTable.price_increase_at (table : SpanProbeTable leaves classify) (key : Edge k)
    (before after : Edge k → Bool) (same : ∀ other, other ≠ key → before other = after other)
    (oldBit : before key = false) (newBit : after key = true) {s l r : Nat}
    (present : key ∈ table.keys s l r) :
    table.price before s l r+1 ≤ table.price after s l r := by
  have delta := count_key_delta (table.keys s l r) key before after same
  simp only [oldBit,newBit,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero] at delta
  have copies := List.count_pos_iff.mpr present
  let a := (table.keys s l r).countP before
  let b := (table.keys s l r).countP after
  have grows : a < b := by dsimp [a,b]; omega
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right a (Nat.le_of_lt grows))
    (Nat.mul_lt_mul_of_pos_left grows (Nat.lt_of_le_of_lt (Nat.zero_le a) grows))

/-- A slot supplying both roles on each side makes a newly enabled
key contribute two groups, increasing the squared price by at least four. -/
theorem SpanProbeTable.price_add_four_of_marks (table : SpanProbeTable leaves classify) (key : Edge k)
    (cls : classify key.1 = classify key.2)
    (before after : Edge k → Bool) (same : ∀ other, other ≠ key → before other = after other)
    (oldBit : before key = false) (newBit : after key = true) {s l r : Nat} (fits : s+l+r ≤ slots)
    (left : 0 < IntervalMarkCounts.count (keyMark leaves key) s l)
    (right : 0 < IntervalMarkCounts.count (keyMark leaves key) (s+l) r) :
    table.price before s l r+4 ≤ table.price after s l r := by
  obtain ⟨leftEnd,leftStart⟩ := table.mark_contains_endpoints key (by omega) left
  obtain ⟨rightEnd,rightStart⟩ := table.mark_contains_endpoints key fits right
  have groups := table.cutCount_delta key before after same fits
  simp only [cutMultiplicity,oldBit,newBit,cls,beq_self_eq_true,ite_true,Bool.false_eq_true,ite_false,
    leftEnd,leftStart,rightEnd,rightStart,Bool.and_self,Bool.toNat_true,Nat.add_zero] at groups
  unfold SpanProbeTable.price
  rw [← groups]
  simp only [Nat.mul_add,Nat.add_mul]
  omega

/-- Two marks need not lie in different cache groups. They still force a
four-unit premium if no single admissible cached leaf can cover both. -/
theorem SpanProbeTable.cost_add_four_of_unhidden_marks (table : SpanProbeTable leaves classify) (key : Edge k)
    (cls : classify key.1 = classify key.2)
    (before after : Edge k → Bool) (stable : ∀ other, other ≠ key → before other = after other)
    (oldBit : before key = false) (newBit : after key = true)
    (monotone : ∀ s l r, s+l+r ≤ slots → table.price before s l r ≤ table.price after s l r)
    (tree : IntervalCover allowed start width) {a b : Nat}
    (ordered : a < b) (lo : start ≤ a) (hi : b < start+width) (fits : start+width ≤ slots)
    (first : keyMark leaves key a = true) (last : keyMark leaves key b = true)
    (noCover : ∀ s w, start ≤ s → s+w ≤ start+width → s ≤ a → b < s+w → ¬ allowed s w) :
    tree.cost (table.price before)+4 ≤ tree.cost (table.price after) := by
  apply tree.cost_add_le_of_pair ordered lo hi fits noCover _ _ 4 monotone
  intro s l r enters firstHalf secondHalf leavesSpan valid
  exact table.price_add_four_of_marks key cls before after stable oldBit newBit valid
    ((IntervalMarkCounts.count_positive _ s l).mpr ⟨a,enters,firstHalf,first⟩)
    ((IntervalMarkCounts.count_positive _ (s+l) r).mpr ⟨b,secondHalf,leavesSpan,last⟩)

/-- The size of the two directional products, computed from endpoint class sizes. -/
def cutCapacity (classify : Fin k → Nat) (a b : LeafPorts k) : Nat :=
  productProbeCountFrom classify a.ends b.starts + productProbeCountFrom classify b.ends a.starts

theorem SpanProbeTable.cutCapacity_eq (table : SpanProbeTable leaves classify)
    {s l r : Nat} (fits : s+l+r ≤ slots) :
    cutCapacity classify (table.directory s l) (table.directory (s+l) r) = (table.keys s l r).length := by
  rw [table.exactDirectory s l (by omega),table.exactDirectory (s+l) r fits,table.exactKeys s l r fits]
  simp only [cutCapacity,productProbeCountFrom_eq,spanKeys,List.length_append]

private def cutsRead (memo : BridgeMemo base) (unknown : Bool) (key : Edge k) : Bool :=
  if unknown then memo.cachedPossible key else memo.cachedTrue key

/-- Store only the finite set of observations that differ from the assumed
value of an unread key. -/
structure CutCounting (memo : BridgeMemo base) (unknown : Bool) where
  private known : List (Edge k)
  size : Nat
  private exactSize : size = known.length
  private unique : known.Nodup
  private exact : ∀ key, known.contains key = (cutsRead memo unknown key != unknown)

def CutCounting.build (memo : BridgeMemo base) (unknown : Bool) : CutCounting memo unknown :=
  let keys := memo.keysWith (!unknown)
  ⟨keys,keys.length,rfl,memo.keysWith_nodup _,fun key => by
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,memo.mem_keysWith]
    unfold cutsRead
    cases unknown <;> cases lookup : memo.lookup key
    all_goals
      first
      | simp [SourceMemo.cachedTrue,SourceMemo.cachedPossible,lookup]
      | rename_i bit
        cases value : bit.val <;> simp [SourceMemo.cachedTrue,SourceMemo.cachedPossible,lookup,value]⟩

private theorem cutsRead_of_absent (memo : BridgeMemo base) (unknown : Bool) (key : Edge k)
    (absent : memo.contains key = false) : cutsRead memo unknown key = unknown := by
  cases unknown
  · exact memo.cachedTrue_of_absent key absent
  · exact memo.cachedPossible_of_absent key absent

private theorem cutsRead_of_present (memo : BridgeMemo base) (unknown : Bool) (key : Edge k)
    (present : memo.contains key = true) : cutsRead memo unknown key = base.reaches key.1 key.2 := by
  cases unknown
  · exact memo.cachedTrue_of_present key present
  · exact memo.cachedPossible_of_present key present

private def CutCounting.reuse {memo next : BridgeMemo base} {unknown : Bool}
    (counting : CutCounting memo unknown) (same : cutsRead memo unknown = cutsRead next unknown) :
    CutCounting next unknown :=
  ⟨counting.known,counting.size,counting.exactSize,counting.unique,fun key => by rw [counting.exact,same]⟩

/-- The next snapshot shares the previous list, adding one term exactly when
a newly read key differs from the default for unknown keys. -/
def CutCounting.advance {memo : BridgeMemo base} {unknown : Bool} (counting : CutCounting memo unknown)
    (key : Edge k) (probe : memo.Batch [key]) (verified : probe = memo.batch [key]) :
    CutCounting probe.next unknown :=
  let answer := probe.values.headD false
  have newBit : cutsRead probe.next unknown key = answer := by
    rw [cutsRead_of_present _ _ _ ((probe.membership key).mpr (.inr (by simp)))]
    simp [answer,probe.exact]
  have otherBit (other : Edge k) (different : other ≠ key) :
      cutsRead memo unknown other = cutsRead probe.next unknown other := by
    have same := memo.singleton_other key other different
    cases unknown
    · simpa only [verified] using same.1
    · simpa only [verified] using same.2
  if present : memo.contains key then
    counting.reuse (funext fun other => by
      by_cases same : other = key
      · subst other
        rw [cutsRead_of_present _ _ _ present,newBit]
        simp [answer,probe.exact]
      · exact otherBit other same)
  else
    have oldBit := cutsRead_of_absent memo unknown key (Bool.eq_false_iff.mpr present)
    if flip : answer != unknown then
      ⟨key :: counting.known,counting.size+1,congrArg (·+1) counting.exactSize,
        List.nodup_cons.mpr ⟨fun found => by
          have seen := List.contains_iff_mem.mpr found
          rw [counting.exact,oldBit] at seen
          simp at seen,counting.unique⟩,
        fun other => by
          by_cases same : other = key
          · subst other
            simp [newBit,flip]
          · have different : (other == key) = false :=
              Bool.eq_false_iff.mpr (fun equals => same (beq_iff_eq.mp equals))
            rw [List.contains_cons,different,Bool.false_or,counting.exact,otherBit other same]⟩
    else
      counting.reuse (funext fun other => by
        by_cases same : other = key
        · subst other
          have agree : answer = unknown := by
            cases ha : answer <;> cases unknown <;> simp_all
          exact oldBit.trans (agree.symm.trans newBit.symm)
        · exact otherBit other same)

/-- Group count via transposing the count over the product to a sum over
explicitly observed keys. Unknowns interpreted as true use the complement. -/
def CutCounting.factored {memo : BridgeMemo base} {unknown : Bool} (counting : CutCounting memo unknown)
    (classify : Fin k → Nat) (a b : LeafPorts k) (capacity : Nat) : Nat :=
  let picked := counting.known.foldl (fun sum key => sum+cutMultiplicity classify a b key) 0
  if unknown then capacity-picked else picked

theorem CutCounting.factored_eq {memo : BridgeMemo base} {unknown : Bool}
    (counting : CutCounting memo unknown) (table : SpanProbeTable leaves classify) {s l r : Nat}
    (fits : s+l+r ≤ slots) :
    counting.factored classify (table.directory s l) (table.directory (s+l) r)
      (cutCapacity classify (table.directory s l) (table.directory (s+l) r)) =
      (table.keys s l r).countP (cutsRead memo unknown) := by
  have mult : cutMultiplicity classify (table.directory s l) (table.directory (s+l) r) =
      fun key => (table.keys s l r).count key :=
    funext fun key => table.cutMultiplicity_eq key fits
  unfold CutCounting.factored
  rw [foldl_add_eq_sum,Nat.zero_add,mult,← countP_contains_eq_sum _ _ counting.unique,table.cutCapacity_eq fits]
  simp only [counting.exact]
  have readKnown : counting.known.contains = fun key => cutsRead memo unknown key != unknown :=
    funext counting.exact
  rw [readKnown]
  cases unknown
  · simp [bne]
  · have whole := List.length_eq_countP_add_countP (cutsRead memo true) (l := table.keys s l r)
    have complement : (fun key => cutsRead memo true key != true) =
        fun key => decide (¬ cutsRead memo true key = true) := by
      funext key
      cases cutsRead memo true key <;> rfl
    simp only [ite_true,complement]
    omega

structure CutEvaluation where
  groups : Nat
  enumerated : Bool

/-- Use the factored count when its worst-case number of port membership
comparisons does not exceed the size of the candidate list. -/
def CutCounting.evaluate {memo : BridgeMemo base} {unknown : Bool} (counting : CutCounting memo unknown)
    (table : SpanProbeTable leaves classify) (s l r : Nat) : CutEvaluation :=
  let enumerate (_ : Unit) : CutEvaluation := ⟨(table.keys s l r).countP (cutsRead memo unknown),true⟩
  if !unknown && counting.size == 0 then ⟨0,false⟩
  else if s+l+r ≤ slots then
    let a := table.directory s l
    let b := table.directory (s+l) r
    let capacity := cutCapacity classify a b
    let ports := a.ends.length+a.starts.length+b.ends.length+b.starts.length
    if capacity = 0 then ⟨0,false⟩
    else if counting.size*ports ≤ capacity then
      ⟨counting.factored classify a b capacity,false⟩
    else enumerate ()
  else enumerate ()

theorem CutCounting.evaluate_eq {memo : BridgeMemo base} {unknown : Bool} (counting : CutCounting memo unknown)
    (table : SpanProbeTable leaves classify) (s l r : Nat) :
    (counting.evaluate table s l r).groups = (table.keys s l r).countP (cutsRead memo unknown) := by
  unfold evaluate
  split
  · next noTerms =>
    have assumption := Bool.and_eq_true_iff.mp noTerms
    have noKnown : counting.known = [] := List.length_eq_zero_iff.mp
      (counting.exactSize.symm.trans (beq_iff_eq.mp assumption.2))
    have lower : unknown = false := by simpa using assumption.1
    subst unknown
    have reader : cutsRead memo false = (fun _ => false) := funext fun key => by
      have item := counting.exact key
      simpa [noKnown,bne] using item.symm
    simp [reader]
  · split
    · next fits =>
      dsimp only
      split
      · next empty =>
        have none := List.length_eq_zero_iff.mp ((table.cutCapacity_eq fits).symm.trans empty)
        simp [none]
      · split
        · exact counting.factored_eq table fits
        · rfl
    · rfl

def CutCounting.price {memo : BridgeMemo base} {unknown : Bool} (counting : CutCounting memo unknown)
    (table : SpanProbeTable leaves classify) (s l r : Nat) : Nat :=
  let count := (counting.evaluate table s l r).groups
  count*count

theorem CutCounting.price_eq {memo : BridgeMemo base} {unknown : Bool} (counting : CutCounting memo unknown)
    (table : SpanProbeTable leaves classify) : counting.price table = table.price (cutsRead memo unknown) := by
  funext s l r
  unfold price SpanProbeTable.price
  rw [counting.evaluate_eq]

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

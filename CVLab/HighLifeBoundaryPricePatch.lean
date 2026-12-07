import CVLab.HighLifeBoundaryJoinOptimal

namespace CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

namespace SourceMemo

variable {α : Type u} [Ord α] [Std.TransOrd α] {read : α → Bool}

theorem cachedTrue_of_present (memo : SourceMemo read) (key : α) (known : memo.contains key = true) :
    memo.cachedTrue key = read key := by
  cases hit : memo.lookup key with
  | none =>
    have absent := (memo.lookup_none key).mp hit
    rw [known] at absent
    contradiction
  | some value => simpa only [cachedTrue,hit] using value.property

theorem cachedPossible_of_present (memo : SourceMemo read) (key : α) (known : memo.contains key = true) :
    memo.cachedPossible key = read key := by
  cases hit : memo.lookup key with
  | none =>
    have absent := (memo.lookup_none key).mp hit
    rw [known] at absent
    contradiction
  | some value => simpa only [cachedPossible,hit] using value.property

theorem cachedTrue_of_absent (memo : SourceMemo read) (key : α) (cold : memo.contains key = false) :
    memo.cachedTrue key = false := by
  simp only [cachedTrue,(memo.lookup_none key).mpr cold]

theorem cachedPossible_of_absent (memo : SourceMemo read) (key : α) (cold : memo.contains key = false) :
    memo.cachedPossible key = true := by
  simp only [cachedPossible,(memo.lookup_none key).mpr cold]

theorem cachedReads_agree (before after : SourceMemo read) (key : α)
    (unchanged : before.contains key = after.contains key) :
    before.cachedTrue key = after.cachedTrue key ∧ before.cachedPossible key = after.cachedPossible key := by
  cases first : before.contains key with
  | false =>
    have last := unchanged ▸ first
    rw [before.cachedTrue_of_absent key first,after.cachedTrue_of_absent key last,
      before.cachedPossible_of_absent key first,after.cachedPossible_of_absent key last]
    exact ⟨rfl,rfl⟩
  | true =>
    have last := unchanged ▸ first
    rw [before.cachedTrue_of_present key first,after.cachedTrue_of_present key last,
      before.cachedPossible_of_present key first,after.cachedPossible_of_present key last]
    exact ⟨rfl,rfl⟩

variable [Std.LawfulEqOrd α]

theorem singleton_other (memo : SourceMemo read) (selected key : α) (other : key ≠ selected) :
    let next := (memo.batch [selected]).next
    memo.cachedTrue key = next.cachedTrue key ∧ memo.cachedPossible key = next.cachedPossible key := by
  let next := (memo.batch [selected]).next
  have known := (memo.batch [selected]).membership key
  simp only [List.mem_singleton,other,or_false] at known
  exact memo.cachedReads_agree next key (Bool.eq_iff_iff.mpr known.symm)

theorem singleton_lower_same (memo : SourceMemo read) (key : α) (answer : read key = false) :
    (memo.batch [key]).next.cachedTrue = memo.cachedTrue := by
  funext other
  by_cases same : other = key
  · subst other
    let next := (memo.batch [key]).next
    have present : next.contains key = true := ((memo.batch [key]).membership key).mpr (.inr (by simp))
    rw [next.cachedTrue_of_present key present,answer]
    cases known : memo.contains key with
    | false => exact (memo.cachedTrue_of_absent key known).symm
    | true => exact ((memo.cachedTrue_of_present key known).trans answer).symm
  · exact (memo.singleton_other key other same).1.symm

theorem singleton_upper_same (memo : SourceMemo read) (key : α) (answer : read key = true) :
    (memo.batch [key]).next.cachedPossible = memo.cachedPossible := by
  funext other
  by_cases same : other = key
  · subst other
    let next := (memo.batch [key]).next
    have present : next.contains key = true := ((memo.batch [key]).membership key).mpr (.inr (by simp))
    rw [next.cachedPossible_of_present key present,answer]
    cases known : memo.contains key with
    | false => exact (memo.cachedPossible_of_absent key known).symm
    | true => exact ((memo.cachedPossible_of_present key known).trans answer).symm
  · exact (memo.singleton_other key other same).2.symm

end SourceMemo

namespace JoinPlan

variable {k slots : Nat} {base : ClosedView k} {classify : Fin k → Nat}
variable {leaves : Vector (Leaf base) slots}

private theorem slice_included {α : Type} (xs : List α) {start width within length : Nat}
    (begins : start ≤ within) (ends : within+length ≤ start+width) {elt : α}
    (member : elt ∈ slice xs within length) : elt ∈ slice xs start width := by
  have size : width = ((within-start)+length)+(start+width-within-length) := by omega
  have offset : start+(within-start) = within := by omega
  rw [size,slice_split,slice_split,offset]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr member)))

private theorem summarized_starts {first second : List (Leaf base)}
    (included : ∀ leaf ∈ first, leaf ∈ second) (x : Fin k)
    (member : x ∈ (summarize first).starts) : x ∈ (summarize second).starts := by
  simp only [summarize,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap] at member ⊢
  obtain ⟨leaf,inside,hit⟩ := member
  exact ⟨leaf,included leaf inside,hit⟩

private theorem summarized_ends {first second : List (Leaf base)}
    (included : ∀ leaf ∈ first, leaf ∈ second) (x : Fin k)
    (member : x ∈ (summarize first).ends) : x ∈ (summarize second).ends := by
  simp only [summarize,Std.TreeSet.mem_toList,Std.TreeSet.mem_ofList,List.contains_iff_mem,List.mem_flatMap] at member ⊢
  obtain ⟨leaf,inside,hit⟩ := member
  exact ⟨leaf,included leaf inside,hit⟩

/-- A span may be affected only if it has both physical endpoints of the changed
ordered key. This is a conservative check and avoids generating its cut candidates. -/
def SpanProbeTable.mayAffect (table : SpanProbeTable leaves classify) (key : Edge k) (start width : Nat) : Bool :=
  let directory := table.directory start width
  (classify key.1 == classify key.2) && directory.ends.contains key.1 && directory.starts.contains key.2

private theorem SpanProbeTable.required_by_span (table : SpanProbeTable leaves classify) (key : Edge k)
    {start width s l r : Nat} (valid : start+width ≤ slots) (begins : start ≤ s)
    (ends : s+l+r ≤ start+width) (member : key ∈ table.keys s l r) :
    table.mayAffect key start width = true := by
  rcases key with ⟨x,y⟩
  rw [table.exactKeys s l r (by omega)] at member
  simp only [spanKeys,List.mem_append,mem_productProbeKeysFrom] at member
  simp only [mayAffect,table.exactDirectory start width valid,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq]
  rcases member with ⟨source,target,same⟩ | ⟨source,target,same⟩
  · exact ⟨⟨same,summarized_ends (fun _ => slice_included leaves.toList begins (by omega)) x source⟩,
      summarized_starts (fun _ => slice_included leaves.toList (by omega) ends) y target⟩
  · exact ⟨⟨same,summarized_ends (fun _ => slice_included leaves.toList (by omega) ends) x source⟩,
      summarized_starts (fun _ => slice_included leaves.toList begins (by omega)) y target⟩

/-- Any change limited to a single ordered key can reuse all provably stable cells. -/
def SpanProbeTable.pricePatch (table : SpanProbeTable leaves classify) (key : Edge k)
    (previous next : Edge k → Bool) (unchanged : ∀ other, other ≠ key → previous other = next other) :
    IntervalCover.PricePatch (table.price previous) (table.price next) slots :=
  ⟨table.mayAffect key,fun start width valid stable s l r begins ends => by
    have count : (table.keys s l r).countP previous = (table.keys s l r).countP next := by
      apply List.countP_congr
      intro other seen
      have distinct : other ≠ key := by
        intro same
        subst other
        have marked := table.required_by_span key valid begins ends seen
        rw [stable] at marked
        contradiction
      exact Bool.eq_iff_iff.mp (unchanged other distinct)
    exact congrArg (fun count => count*count) count⟩

end JoinPlan
end CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles

import CVLab.StencilLayout

namespace CVLab.StencilCompletion

theorem requiredZeros_append (high : Bool) (left right : List Request) (site : Point) :
    site ∈ requiredZeros high (left++right) ↔ site ∈ requiredZeros high left ∨ site ∈ requiredZeros high right := by
  simp only [requiredZeros_exact,List.mem_append]
  constructor
  · rintro ⟨entry,here | there,slot,zero,atSite⟩
    · exact Or.inl ⟨entry,here,slot,zero,atSite⟩
    · exact Or.inr ⟨entry,there,slot,zero,atSite⟩
  · rintro (⟨entry,here,slot,zero,atSite⟩ | ⟨entry,there,slot,zero,atSite⟩)
    · exact ⟨entry,Or.inl here,slot,zero,atSite⟩
    · exact ⟨entry,Or.inr there,slot,zero,atSite⟩

private def intersect (own other : Std.TreeSet Point) : Config :=
  fun site => !own.contains site && !other.contains site

theorem largestState_append (high : Bool) (left right : List Request) :
    largestState high (left++right) = intersect (requiredZeros high left) (requiredZeros high right) := by
  funext site
  have setUnion : (requiredZeros high (left++right)).contains site =
      ((requiredZeros high left).contains site || (requiredZeros high right).contains site) :=
    Bool.eq_iff_iff.mpr ((requiredZeros_append high left right site).trans Bool.or_eq_true_iff.symm)
  change (!(requiredZeros high (left++right)).contains site) =
    (!(requiredZeros high left).contains site && !(requiredZeros high right).contains site)
  rw [setUnion,Bool.not_or]

private def affected (own other : Std.TreeSet Point) (entry : Request) : Bool :=
  (List.finRange 9).any fun i =>
    let site := add entry.1 offsets[i]
    other.contains site && !own.contains site

private theorem unchanged {own other : Std.TreeSet Point} {entry : Request}
    (unaffected : affected own other entry = false) :
    readMask entry.1 (intersect own other) = readMask entry.1 (fun site => !own.contains site) := by
  apply readMask_congr
  intro i
  let site := add entry.1 offsets[i]
  have noChange : (other.contains site && !own.contains site) = false := by
    apply Bool.eq_false_iff.mpr
    intro hit
    have found : affected own other entry = true := List.any_eq_true.mpr ⟨i,mem_finRange _,hit⟩
    rw [unaffected] at found
    cases found
  change (!own.contains site && !other.contains site) = !own.contains site
  cases owned : own.contains site <;> cases extra : other.contains site <;> simp_all

/-- A verified layout only repeats the label checks whose read stencils
    encounter newly forced dead cells. -/
def checkExtension (high : Bool) (own other : Std.TreeSet Point) (requests : List Request) : Bool :=
  requests.all fun entry =>
    if affected own other entry then representative high (readMask entry.1 (intersect own other)) == entry.2
    else true

private theorem extension_exact {high : Bool} {requests : List Request} (standalone : checkLayout high requests = true)
    (other : Std.TreeSet Point) :
    checkExtension high (requiredZeros high requests) other requests = true ↔
      Fits high requests (intersect (requiredZeros high requests) other) := by
  have localFits : Fits high requests (largestState high requests) :=
    fun entry listed => beq_iff_eq.mp (List.all_eq_true.mp standalone entry listed)
  simp only [checkExtension,List.all_eq_true,Fits]
  apply forall_congr'
  intro entry
  apply forall_congr'
  intro listed
  cases hit : affected (requiredZeros high requests) other entry
  · have equal := unchanged hit
    change readMask entry.1 _ = readMask entry.1 (largestState high requests) at equal
    simp [hit,equal,localFits entry listed]
  · simp [hit,beq_iff_eq]

/-- Exact composition for arbitrary child layouts. At each child only
    the labels affected by newly forced zeros are recomputed. -/
theorem check_append_iff (high : Bool) (left right : List Request) :
    checkLayout high (left++right) = true ↔
      checkLayout high left = true ∧ checkLayout high right = true ∧
        checkExtension high (requiredZeros high left) (requiredZeros high right) left = true ∧
        checkExtension high (requiredZeros high right) (requiredZeros high left) right = true := by
  have swapped : intersect (requiredZeros high left) (requiredZeros high right) =
      intersect (requiredZeros high right) (requiredZeros high left) := by
    funext site
    exact Bool.and_comm ..
  have splitting : Fits high (left++right) (largestState high (left++right)) ↔
      Fits high left (intersect (requiredZeros high left) (requiredZeros high right)) ∧
        Fits high right (intersect (requiredZeros high right) (requiredZeros high left)) := by
    unfold Fits
    rw [largestState_append,← swapped]
    constructor
    · exact fun whole => ⟨fun entry here => whole entry (List.mem_append_left _ here),
        fun entry there => whole entry (List.mem_append_right _ there)⟩
    · rintro ⟨first,second⟩ entry present
      exact (List.mem_append.mp present).elim (first entry) (second entry)
  have same : checkLayout high (left++right) = true ↔
      Fits high (left++right) (largestState high (left++right)) := by
    simp only [checkLayout,Fits,List.all_eq_true,beq_iff_eq]
  constructor
  · intro whole
    have parts := splitting.mp (same.mp whole)
    have leftOK := (checkLayout_iff high left).mpr ⟨_,parts.1⟩
    have rightOK := (checkLayout_iff high right).mpr ⟨_,parts.2⟩
    exact ⟨leftOK,rightOK,(extension_exact leftOK _).mpr parts.1,(extension_exact rightOK _).mpr parts.2⟩
  · rintro ⟨leftOK,rightOK,checkLeft,checkRight⟩
    exact same.mpr (splitting.mpr ⟨(extension_exact leftOK _).mp checkLeft,(extension_exact rightOK _).mp checkRight⟩)

end CVLab.StencilCompletion

import CVLab.QuietVerticalFollowerClasses
import CVLab.QuietVerticalSignatureCount

namespace CVLab

abbrev QuietVerticalLegalParent (width : Nat) :=
  {parent : QuietVerticalParent width // quietVerticalQuiet parent = true}

private def quietVerticalFirstAnswer {width : Nat} (parent : QuietVerticalParent width)
    (label : QuietVerticalLabel width) : Nat :=
  if quietVerticalPackedAdvance (width := width) (2^parent.val) label = 0 then 0 else 1

/-- The finite encoding appropriate to the width. At narrow widths use the
    permitted first labels, and from five columns use the ternary profile. -/
def quietVerticalFollowerDescriptor {width : Nat} (parent : QuietVerticalParent width) : List Nat :=
  if width ≤ 4 then (List.finRange (2^width)).map (quietVerticalFirstAnswer parent)
  else quietVerticalProfile parent

private theorem finRange_map_eq_iff {n : Nat} {α : Type} (a b : Fin n → α) :
    (List.finRange n).map a = (List.finRange n).map b ↔ ∀ i, a i = b i := by
  constructor
  · intro equal i
    have first : i.val < ((List.finRange n).map a).length := by simp
    have second : i.val < ((List.finRange n).map b).length := by simp
    have reading := congrArg (fun row : List α => row[i.val]?) equal
    simpa only [List.getElem?_eq_getElem first,List.getElem?_eq_getElem second,
      List.getElem_map,List.getElem_finRange,Option.some.injEq] using reading
  · intro equal
    exact List.map_congr_left (fun i _ => equal i)

theorem quietVerticalFollowerDescriptor_exact {width : Nat} (a b : QuietVerticalLegalParent width) :
    quietVerticalFollowerDescriptor a.val = quietVerticalFollowerDescriptor b.val ↔
      QuietVerticalFollowerEquivalent a.val b.val := by
  by_cases narrow : width ≤ 4
  · simp only [quietVerticalFollowerDescriptor,if_pos narrow,finRange_map_eq_iff]
    rw [quietVerticalSmallWidth_followers_iff_first narrow _ _ a.property b.property]
    apply forall_congr'
    intro label
    rw [quietVerticalFrom_iff_singleton _ a.property,quietVerticalFrom_iff_singleton _ b.property]
    change (quietVerticalFirstAnswer a.val label = quietVerticalFirstAnswer b.val label) ↔
      ((quietVerticalPackedAdvance (width := width) (2^a.val.val) label ≠ 0) ↔
        (quietVerticalPackedAdvance (width := width) (2^b.val.val) label ≠ 0))
    by_cases left : quietVerticalPackedAdvance (width := width) (2^a.val.val) label = 0 <;>
      by_cases right : quietVerticalPackedAdvance (width := width) (2^b.val.val) label = 0 <;>
      simp [quietVerticalFirstAnswer,left,right]
  · simp only [quietVerticalFollowerDescriptor,if_neg narrow,quietVerticalProfile_iff]
    exact (quietVerticalFollowerEquivalent_iff_signature (by omega) _ _ a.property b.property).symm

def quietVerticalFollowerDescriptors (width : Nat) : List (List Nat) :=
  ((quietVerticalLegalParents width).map quietVerticalFollowerDescriptor).eraseDups

theorem quietVerticalFollowerDescriptors_member {width : Nat} (code : List Nat) :
    code ∈ quietVerticalFollowerDescriptors width ↔
      ∃ parent : QuietVerticalLegalParent width, quietVerticalFollowerDescriptor parent.val = code := by
  simp only [quietVerticalFollowerDescriptors,List.eraseDups,eraseDupsLoop_member,
    List.not_mem_nil,or_false,quietVerticalLegalParents,List.mem_map,List.mem_filter,mem_finRange,true_and]
  constructor
  · rintro ⟨parent,quiet,rfl⟩
    exact ⟨⟨parent,quiet⟩,rfl⟩
  · rintro ⟨⟨parent,quiet⟩,rfl⟩
    exact ⟨parent,quiet,rfl⟩

private theorem quietVerticalFollowerDescriptors_distinct (width : Nat) :
    (quietVerticalFollowerDescriptors width).Nodup :=
  eraseDupsLoop_distinct _ [] List.Pairwise.nil

theorem quietVerticalFollowerDescriptors_wide (width : Nat) (wide : 5 ≤ width) :
    quietVerticalFollowerDescriptors width = quietVerticalSignatures width := by
  have eq : ∀ p : QuietVerticalParent width, quietVerticalFollowerDescriptor p = quietVerticalProfile p := by
    intro p
    simp [quietVerticalFollowerDescriptor,show ¬ width ≤ 4 by omega]
  change ((quietVerticalLegalParents width).map quietVerticalFollowerDescriptor).eraseDups =
    ((quietVerticalLegalParents width).map quietVerticalProfile).eraseDups
  rw [funext eq]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 25000000 in
theorem quietVerticalFollowerDescriptors_small :
    (quietVerticalFollowerDescriptors 0).length = 1 ∧
    (quietVerticalFollowerDescriptors 1).length = 2 ∧
    (quietVerticalFollowerDescriptors 2).length = 4 ∧
    (quietVerticalFollowerDescriptors 3).length = 7 ∧
    (quietVerticalFollowerDescriptors 4).length = 11 := by
  decide +kernel

def QuietVerticalFollowerCode {width size : Nat} (encode : QuietVerticalLegalParent width → Fin size) : Prop :=
  ∀ a b, encode a = encode b → QuietVerticalFollowerEquivalent a.val b.val

def quietVerticalEncode {width : Nat} (parent : QuietVerticalLegalParent width) :
    Fin (quietVerticalFollowerDescriptors width).length :=
  ⟨(quietVerticalFollowerDescriptors width).idxOf (quietVerticalFollowerDescriptor parent.val),
    List.idxOf_lt_length ((quietVerticalFollowerDescriptors_member _).mpr ⟨parent,rfl⟩)⟩

private theorem getElem?_idxOf_member {α : Type} [BEq α] [LawfulBEq α]
    (rows : List α) (a : α) (listed : a ∈ rows) : rows[rows.idxOf a]? = some a := by
  induction rows with
  | nil => simp at listed
  | cons first rest ih =>
    by_cases same : first = a
    · subst first
      simp
    · have inside : a ∈ rest := (List.mem_cons.mp listed).resolve_left (Ne.symm same)
      have unequal : (first == a) = false := Bool.eq_false_iff.mpr (fun h => same (beq_iff_eq.mp h))
      simpa only [List.idxOf_cons,unequal,Bool.cond_false,List.getElem?_cons_succ] using ih inside

theorem quietVerticalEncode_exact (width : Nat) :
    QuietVerticalFollowerCode (width := width) quietVerticalEncode := by
  intro a b equal
  apply (quietVerticalFollowerDescriptor_exact a b).mp
  have position := congrArg Fin.val equal
  have first := getElem?_idxOf_member (quietVerticalFollowerDescriptors width) (quietVerticalFollowerDescriptor a.val)
    ((quietVerticalFollowerDescriptors_member _).mpr ⟨a,rfl⟩)
  have second := getElem?_idxOf_member (quietVerticalFollowerDescriptors width) (quietVerticalFollowerDescriptor b.val)
    ((quietVerticalFollowerDescriptors_member _).mpr ⟨b,rfl⟩)
  change (quietVerticalFollowerDescriptors width).idxOf _ = (quietVerticalFollowerDescriptors width).idxOf _ at position
  rw [position,second,Option.some.injEq] at first
  exact first.symm

private theorem distinct_list_indices {α : Type} {states : List α} (unique : states.Nodup)
    (a b : Fin states.length) (equal : states[a.val] = states[b.val]) : a = b := by
  apply Fin.ext
  have distinct := List.pairwise_iff_getElem.mp unique
  rcases Nat.lt_trichotomy a.val b.val with before | same | after
  · exact False.elim (distinct _ _ a.isLt b.isLt before equal)
  · exact same
  · exact False.elim (distinct _ _ b.isLt a.isLt after equal.symm)

/-- No encoding with fewer states can preserve all fixed-parent continuations. -/
theorem quietVerticalFollowerCode_lower {width size : Nat}
    (encode : QuietVerticalLegalParent width → Fin size) (sound : QuietVerticalFollowerCode encode) :
    (quietVerticalFollowerDescriptors width).length ≤ size := by
  let codes := quietVerticalFollowerDescriptors width
  have witnesses (i : Fin codes.length) :
      ∃ p : QuietVerticalLegalParent width, quietVerticalFollowerDescriptor p.val = codes[i.val] :=
    (quietVerticalFollowerDescriptors_member _).mp (List.getElem_mem i.isLt)
  let choose (i : Fin codes.length) := Classical.choose (witnesses i)
  let states (i : Fin codes.length) := encode (choose i)
  have injective (i j : Fin codes.length) (equal : states i = states j) : i = j := by
    apply distinct_list_indices (quietVerticalFollowerDescriptors_distinct width) i j
    have same := (quietVerticalFollowerDescriptor_exact (choose i) (choose j)).mpr (sound _ _ equal)
    exact (Classical.choose_spec (witnesses i)).symm.trans (same.trans (Classical.choose_spec (witnesses j)))
  have distinct : ((List.finRange codes.length).map states).Nodup :=
    List.pairwise_map.mpr ((finRange_distinct _).imp fun ne equal => ne (injective _ _ equal))
  have count := nodup_length_of_subset _ (List.finRange size) distinct (fun p _ => mem_finRange p)
  simpa only [List.length_map,List.length_finRange,codes] using count

end CVLab

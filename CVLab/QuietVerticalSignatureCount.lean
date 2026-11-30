import CVLab.QuietVerticalResidues
import CVLab.SlotInteraction

namespace CVLab

/-- Number of raw columns, including guards, in a given residue modulo three. -/
def quietVerticalResidueCount (width residue : Nat) : Nat := (width+4-residue)/3

def quietVerticalLegalParents (width : Nat) : List (QuietVerticalParent width) :=
  (List.finRange (2^(width+2))).filter quietVerticalQuiet

def quietVerticalCanonicalParents (width : Nat) : List (QuietVerticalParent width) :=
  (quietVerticalLegalParents width).filter fun parent => !quietVerticalInversionCheck parent

private inductive InversionPair where
  | zeroOne | zeroTwo | oneTwo

private def InversionPair.live : InversionPair → Nat
  | .zeroOne | .zeroTwo => 0
  | .oneTwo => 1

private def InversionPair.dead : InversionPair → Nat
  | .zeroOne => 1
  | .zeroTwo | .oneTwo => 2

private def InversionPair.free : InversionPair → Nat
  | .zeroOne => 2
  | .zeroTwo => 1
  | .oneTwo => 0

private theorem inversionPair_bounds (pair : InversionPair) :
    pair.live < pair.dead ∧ pair.dead < 3 ∧ pair.free < 3 ∧ pair.free ≠ pair.live ∧ pair.free ≠ pair.dead := by
  cases pair <;> decide

private theorem inversionPair_remaining (pair : InversionPair) (i : Nat)
    (live : i%3 ≠ pair.live) (dead : i%3 ≠ pair.dead) : i%3 = pair.free := by
  cases pair <;> simp only [InversionPair.live,InversionPair.dead,InversionPair.free] at * <;> omega

private theorem residue_placement_iff (width residue k : Nat) :
    3*k+residue < width+2 ↔ k < quietVerticalResidueCount width residue := by
  unfold quietVerticalResidueCount
  omega

private abbrev InversionData (width : Nat) (pair : InversionPair) :=
  Fin (2^(quietVerticalResidueCount width pair.free))

private def inversionFill (width : Nat) (pair : InversionPair) (data : InversionData width pair) :
    QuietVerticalParent width :=
  ⟨packBits (fun i => if i%3 = pair.live then true else if i%3 = pair.dead then false else data.val.testBit (i/3))
    0 (width+2),packBits_bound _ _⟩

private theorem inversionFill_bit (width : Nat) (pair : InversionPair) (data : InversionData width pair)
    (i : Nat) (inside : i < width+2) :
    (inversionFill width pair data).val.testBit i =
      if i%3 = pair.live then true else if i%3 = pair.dead then false else data.val.testBit (i/3) := by
  simp [inversionFill,testBit_packBits,inside]

private theorem inversionFill_uniform (width : Nat) (pair : InversionPair) (data : InversionData width pair) :
    QuietVerticalUniform (inversionFill width pair data) pair.live true ∧
      QuietVerticalUniform (inversionFill width pair data) pair.dead false := by
  have apart : pair.dead ≠ pair.live := Nat.ne_of_gt (inversionPair_bounds pair).1
  constructor
  · intro i inside exactResidue
    rw [inversionFill_bit _ _ _ i inside,if_pos exactResidue]
  · intro i inside exactResidue
    rw [inversionFill_bit _ _ _ i inside,exactResidue,if_neg apart,if_pos rfl]

private theorem inversionFill_free (width : Nat) (pair : InversionPair) (data : InversionData width pair)
    (k : Nat) (inside : k < quietVerticalResidueCount width pair.free) :
    (inversionFill width pair data).val.testBit (3*k+pair.free) = data.val.testBit k := by
  obtain ⟨_,_,remBound,absentLive,absentDead⟩ := inversionPair_bounds pair
  rw [inversionFill_bit _ _ _ _ ((residue_placement_iff width _ k).mpr inside),
    show (3*k+pair.free)%3 = pair.free by omega,if_neg absentLive,if_neg absentDead,
    show (3*k+pair.free)/3 = k by omega]

private theorem inversionFill_injective (width : Nat) (pair : InversionPair)
    {data first : InversionData width pair} (same : inversionFill width pair data = inversionFill width pair first) :
    data = first := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases inside : k < quietVerticalResidueCount width pair.free
  · rw [← inversionFill_free width pair data k inside,← inversionFill_free width pair first k inside,same]
  · have limit := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le data.isLt limit),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le first.isLt limit)]

private theorem inversionFill_surjective (width : Nat) (pair : InversionPair) (parent : QuietVerticalParent width)
    (one : QuietVerticalUniform parent pair.live true) (zero : QuietVerticalUniform parent pair.dead false) :
    ∃ data : InversionData width pair, inversionFill width pair data = parent := by
  let columns := quietVerticalResidueCount width pair.free
  let data : InversionData width pair :=
    ⟨packBits (fun k => parent.val.testBit (3*k+pair.free)) 0 columns,packBits_bound _ _⟩
  refine ⟨data,?_⟩
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < width+2
  · rw [inversionFill_bit _ _ _ i inside]
    by_cases atLive : i%3 = pair.live
    · rw [if_pos atLive,one i inside atLive]
    · rw [if_neg atLive]
      by_cases atDead : i%3 = pair.dead
      · rw [if_pos atDead,zero i inside atDead]
      · rw [if_neg atDead]
        have last := inversionPair_remaining pair i atLive atDead
        have reconstruct : 3*(i/3)+pair.free = i := by omega
        have fits : i/3 < columns := by
          apply (residue_placement_iff width _ _).mp
          rwa [reconstruct]
        simp only [data,testBit_packBits,Nat.zero_le,Nat.zero_add,true_and,if_pos fits,reconstruct]
  · have limit := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inversionFill width pair data).isLt limit),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le parent.isLt limit)]

private theorem inversionFill_uniform_free (width : Nat) (pair : InversionPair) (data : InversionData width pair)
    (value : Bool) :
    QuietVerticalUniform (inversionFill width pair data) pair.free value ↔
      ∀ k < quietVerticalResidueCount width pair.free, data.val.testBit k = value := by
  constructor
  · intro uniform k fits
    have bound := (inversionPair_bounds pair).2.2.1
    rw [← inversionFill_free width pair data k fits]
    exact uniform _ ((residue_placement_iff width _ _).mpr fits) (by omega)
  · intro uniform i fits residue
    have reconstruct : 3*(i/3)+pair.free = i := by omega
    have inside : i/3 < quietVerticalResidueCount width pair.free := by
      exact (residue_placement_iff width _ _).mp (by rwa [reconstruct])
    rw [← reconstruct,inversionFill_free width pair data _ inside]
    exact uniform _ inside

private theorem uniformDead_quiet (width : Nat) (parent : QuietVerticalParent width)
    (residue : Nat) (bound : residue < 3) (dead : QuietVerticalUniform parent residue false) :
    quietVerticalQuiet parent = true := by
  apply (quietVerticalQuiet_iff_bound parent).mpr
  intro i
  rw [quietVerticalSignature_raw]
  have fits := i.isLt
  have hasDead : i.val%3 = residue ∨ (i.val+1)%3 = residue ∨ (i.val+2)%3 = residue := by omega
  have atMost (k : Nat) : bit (parent.val.testBit k) ≤ 1 := by cases parent.val.testBit k <;> decide
  have a := atMost i.val
  have b := atMost (i.val+1)
  have c := atMost (i.val+2)
  rcases hasDead with first | second | third
  · rw [dead i.val (by omega) first]
    change 0 + _ + _ ≤ 2
    omega
  · rw [dead (i.val+1) (by omega) second]
    change _ + 0 + _ ≤ 2
    omega
  · rw [dead (i.val+2) (by omega) third]
    change _ + _ + 0 ≤ 2
    omega

private def uniformData (size : Nat) (value : Bool) : Fin (2^size) :=
  if value then ⟨2^size-1,Nat.sub_lt (Nat.two_pow_pos _) (by decide)⟩ else ⟨0,Nat.two_pow_pos _⟩

private theorem uniformData_bit (size : Nat) (value : Bool) (i : Nat) :
    (uniformData size value).val.testBit i = (decide (i < size) && value) := by
  cases value <;> simp [uniformData,Nat.testBit_two_pow_sub_one]

private theorem uniformData_eq_iff {size : Nat} (data : Fin (2^size)) (value : Bool) :
    data = uniformData size value ↔ ∀ i < size, data.val.testBit i = value := by
  constructor
  · rintro rfl i fits
    simp [uniformData_bit,fits]
  · intro uniform
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    rw [uniformData_bit]
    by_cases fits : i < size
    · simp [uniform i fits,fits]
    · have limit := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt fits)
      simp [fits,Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le data.isLt limit)]

private def inversionKeep {width : Nat} (pair : InversionPair) (parent : QuietVerticalParent width) : Prop :=
  match pair with
  | .zeroOne => True
  | .zeroTwo => ¬ QuietVerticalUniform parent 1 false
  | .oneTwo => ¬ QuietVerticalUniform parent 0 true

private def inversionChoices (width : Nat) (pair : InversionPair) : List (InversionData width pair) :=
  match pair with
  | .zeroOne => List.finRange _
  | .zeroTwo => (List.finRange _).erase (uniformData _ false)
  | .oneTwo => (List.finRange _).erase (uniformData _ true)

private theorem inversionChoices_member (width : Nat) (pair : InversionPair) (data : InversionData width pair) :
    data ∈ inversionChoices width pair ↔ inversionKeep pair (inversionFill width pair data) := by
  cases pair
  · simp [inversionChoices,inversionKeep,mem_finRange]
  · have uniform := (inversionFill_uniform_free width .zeroTwo data false).trans
      (uniformData_eq_iff data false).symm
    simp only [inversionChoices,inversionKeep,← show (InversionPair.zeroTwo).free = 1 from rfl,uniform]
    rw [List.Nodup.erase_eq_filter (finRange_distinct _) _]
    simp [List.mem_filter,mem_finRange]
  · have uniform := (inversionFill_uniform_free width .oneTwo data true).trans
      (uniformData_eq_iff data true).symm
    simp only [inversionChoices,inversionKeep,← show (InversionPair.oneTwo).free = 0 from rfl,uniform]
    rw [List.Nodup.erase_eq_filter (finRange_distinct _) _]
    simp [List.mem_filter,mem_finRange]

private def inversionCase (width : Nat) (pair : InversionPair) : List (QuietVerticalParent width) :=
  (inversionChoices width pair).map (inversionFill width pair)

private theorem inversionCase_member (width : Nat) (pair : InversionPair) (parent : QuietVerticalParent width) :
    parent ∈ inversionCase width pair ↔ QuietVerticalUniform parent pair.live true ∧
      QuietVerticalUniform parent pair.dead false ∧ inversionKeep pair parent := by
  constructor
  · intro listed
    obtain ⟨data,present,rfl⟩ := List.mem_map.mp listed
    obtain ⟨live,dead⟩ := inversionFill_uniform width pair data
    exact ⟨live,dead,(inversionChoices_member width pair data).mp present⟩
  · rintro ⟨live,dead,keep⟩
    obtain ⟨data,rfl⟩ := inversionFill_surjective width pair parent live dead
    exact List.mem_map.mpr ⟨data,(inversionChoices_member width pair data).mpr keep,rfl⟩

private theorem inversionCase_distinct (width : Nat) (pair : InversionPair) :
    (inversionCase width pair).Nodup := by
  apply List.pairwise_map.mpr
  have distinct : (inversionChoices width pair).Nodup := by
    cases pair
    · exact finRange_distinct _
    · exact (finRange_distinct _).erase _
    · exact (finRange_distinct _).erase _
  apply distinct.imp
  intro first second unequal equal
  exact unequal (inversionFill_injective width pair equal)

private def invertedParents (width : Nat) : List (QuietVerticalParent width) :=
  inversionCase width .zeroOne ++ inversionCase width .zeroTwo ++ inversionCase width .oneTwo

private theorem invertedParents_distinct (width : Nat) :
    (invertedParents width).Nodup := by
  apply List.pairwise_append.mpr
  refine ⟨List.pairwise_append.mpr ⟨inversionCase_distinct _ _,inversionCase_distinct _ _,?_⟩,
    inversionCase_distinct _ _,?_⟩
  · intro p left q right equal
    subst q
    have A := (inversionCase_member width .zeroOne p).mp left
    have B := (inversionCase_member width .zeroTwo p).mp right
    exact B.2.2 A.2.1
  · intro p left q right equal
    subst q
    have C := (inversionCase_member width .oneTwo p).mp right
    rcases List.mem_append.mp left with first | second
    · have A := (inversionCase_member width .zeroOne p).mp first
      have quiet := A.2.1 1 (by omega) rfl
      have loud := C.1 1 (by omega) rfl
      rw [quiet] at loud
      contradiction
    · exact C.2.2 ((inversionCase_member width .zeroTwo p).mp second).1

private theorem inversionCase_inverted (width : Nat) (case : InversionPair)
    (parent : QuietVerticalParent width) (listed : parent ∈ inversionCase width case) :
    quietVerticalInversionCheck parent = true ∧ quietVerticalQuiet parent = true := by
  obtain ⟨one,zero,_⟩ := (inversionCase_member width case parent).mp listed
  have bounds := inversionPair_bounds case
  exact ⟨(quietVerticalInversionCheck_iff parent).mpr
    ⟨⟨case.live,by omega⟩,⟨case.dead,bounds.2.1⟩,bounds.1,one,zero⟩,
    uniformDead_quiet width parent case.dead bounds.2.1 zero⟩

private theorem invertedParents_member (width : Nat) (parent : QuietVerticalParent width) :
    parent ∈ invertedParents width ↔ quietVerticalInversionCheck parent = true := by
  constructor
  · intro listed
    rcases List.mem_append.mp listed with leading | third
    · rcases List.mem_append.mp leading with first | second
      · exact (inversionCase_inverted width .zeroOne parent first).1
      · exact (inversionCase_inverted width .zeroTwo parent second).1
    · exact (inversionCase_inverted width .oneTwo parent third).1
  · intro inverted
    obtain ⟨r,s,before,live,dead⟩ := (quietVerticalInversionCheck_iff parent).mp inverted
    have possibilities : (r.val = 0 ∧ s.val = 1) ∨ (r.val = 0 ∧ s.val = 2) ∨ (r.val = 1 ∧ s.val = 2) := by
      have a := r.isLt
      have b := s.isLt
      omega
    have first (one : QuietVerticalUniform parent 0 true) (zero : QuietVerticalUniform parent 1 false) :
        parent ∈ invertedParents width :=
      List.mem_append_left _ (List.mem_append_left _ ((inversionCase_member width .zeroOne parent).mpr ⟨one,zero,trivial⟩))
    have second (one : QuietVerticalUniform parent 0 true) (zero : QuietVerticalUniform parent 2 false) :
        parent ∈ invertedParents width := by
      by_cases earlier : QuietVerticalUniform parent 1 false
      · exact first one earlier
      · exact List.mem_append_left _ (List.mem_append_right _ ((inversionCase_member width .zeroTwo parent).mpr ⟨one,zero,earlier⟩))
    rcases possibilities with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a] at live <;> rw [b] at dead
    · exact first live dead
    · exact second live dead
    · by_cases earlier : QuietVerticalUniform parent 0 true
      · exact second earlier dead
      · exact List.mem_append_right _ ((inversionCase_member width .oneTwo parent).mpr ⟨live,dead,earlier⟩)

private theorem invertedParents_length (width : Nat) :
    (invertedParents width).length =
      2^(quietVerticalResidueCount width 0) +
      2^(quietVerticalResidueCount width 1) +
      2^(quietVerticalResidueCount width 2) - 2 := by
  simp only [invertedParents,inversionCase,List.length_append,List.length_map,inversionChoices,
    InversionPair.free,List.length_finRange,List.length_erase_of_mem (mem_finRange _)]
  change 2^(quietVerticalResidueCount width 2) + (2^(quietVerticalResidueCount width 1)-1) +
    (2^(quietVerticalResidueCount width 0)-1) = _
  have tally (a b c : Nat) (aPos : 0 < a) (bPos : 0 < b) :
      c+(b-1)+(a-1) = a+b+c-2 := by omega
  exact tally _ _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)

private theorem inversionImpliesQuiet {width : Nat} (parent : QuietVerticalParent width)
    (inverted : quietVerticalInversionCheck parent = true) : quietVerticalQuiet parent = true := by
  obtain ⟨_,s,_,_,blank⟩ := (quietVerticalInversionCheck_iff parent).mp inverted
  exact uniformDead_quiet width parent s.val s.isLt blank

private theorem length_filters_complement {α : Type} (entries : List α) (keep : α → Bool) :
    (entries.filter keep).length + (entries.filter fun a => !keep a).length = entries.length := by
  induction entries with
  | nil => rfl
  | cons head tail ih =>
    cases mark : keep head <;> simp [List.filter_cons,mark] <;> omega

theorem quietVerticalCanonicalParents_mem {width : Nat} (parent : QuietVerticalParent width) :
    parent ∈ quietVerticalCanonicalParents width ↔ quietVerticalQuiet parent = true ∧ QuietVerticalCanonical parent := by
  simp [quietVerticalCanonicalParents,quietVerticalLegalParents,List.mem_filter,
    mem_finRange,quietVerticalInversionCheck_canonical,and_comm]

theorem quietVerticalCanonicalParents_distinct (width : Nat) : (quietVerticalCanonicalParents width).Nodup :=
  ((finRange_distinct _).filter _).filter _

theorem quietVerticalCanonicalParents_size (width : Nat) :
    (quietVerticalCanonicalParents width).length = (quietVerticalLegalParents width).length -
      (2^(quietVerticalResidueCount width 0) + 2^(quietVerticalResidueCount width 1) +
        2^(quietVerticalResidueCount width 2) - 2) := by
  let inverted := (quietVerticalLegalParents width).filter quietVerticalInversionCheck
  have exactly (parent : QuietVerticalParent width) :
      parent ∈ inverted ↔ parent ∈ invertedParents width := by
    rw [invertedParents_member]
    simp only [inverted,quietVerticalLegalParents,List.mem_filter,mem_finRange,true_and]
    exact ⟨And.right,fun marked => ⟨inversionImpliesQuiet parent marked,marked⟩⟩
  have unique : inverted.Nodup := ((finRange_distinct _).filter _).filter _
  have equal : inverted.length = (invertedParents width).length :=
    Nat.le_antisymm (nodup_length_of_subset _ _ unique (fun p => (exactly p).mp))
      (nodup_length_of_subset _ _ (invertedParents_distinct width) (fun p => (exactly p).mpr))
  have sum : inverted.length + (quietVerticalCanonicalParents width).length = (quietVerticalLegalParents width).length :=
    length_filters_complement _ quietVerticalInversionCheck
  rw [equal,invertedParents_length] at sum
  omega

def quietVerticalProfile {width : Nat} (parent : QuietVerticalParent width) : List Nat :=
  (List.finRange width).map fun i => quietVerticalSignature parent i.val

theorem quietVerticalProfile_iff {width : Nat} (a b : QuietVerticalParent width) :
    quietVerticalProfile a = quietVerticalProfile b ↔
      ∀ x : Fin width, quietVerticalSignature a x.val = quietVerticalSignature b x.val := by
  constructor
  · intro same site
    have atSite := congrArg (fun row : List Nat => row[site.val]?.getD 0) same
    unfold quietVerticalProfile at atSite
    have left : site.val < ((List.finRange width).map fun x => quietVerticalSignature a x.val).length := by simp
    have right : site.val < ((List.finRange width).map fun x => quietVerticalSignature b x.val).length := by simp
    simpa only [List.getElem?_eq_getElem left,List.getElem?_eq_getElem right,
      Option.getD_some,List.getElem_map,List.getElem_finRange] using atSite
  · intro same
    apply List.map_congr_left
    exact fun site _ => same site

theorem quietVerticalCanonicalProfiles_distinct (width : Nat) (positive : 0 < width) :
    ((quietVerticalCanonicalParents width).map quietVerticalProfile).Nodup := by
  apply List.pairwise_map.mpr
  apply (quietVerticalCanonicalParents_distinct width).imp_of_mem
  intro a b aListed bListed unequal same
  exact unequal (quietVerticalCanonical_injective positive a b
    ((quietVerticalCanonicalParents_mem a).mp aListed).2
    ((quietVerticalCanonicalParents_mem b).mp bListed).2 ((quietVerticalProfile_iff a b).mp same))

theorem eraseDupsLoop_member {α : Type} [BEq α] [LawfulBEq α] (target : α)
    (entries seen : List α) : target ∈ List.eraseDups.loop entries seen ↔ target ∈ entries ∨ target ∈ seen := by
  induction entries generalizing seen with
  | nil => simp [List.eraseDups.loop]
  | cons first rest ih =>
    rw [List.eraseDups.loop]
    cases check : seen.elem first
    · simp only [ih,List.mem_cons,or_assoc,or_left_comm,or_comm]
    · have present := List.elem_iff.mp check
      simp only [ih,List.mem_cons]
      constructor
      · intro h
        exact Or.elim h (fun found => Or.inl (Or.inr found)) Or.inr
      · rintro ((rfl | found) | found)
        · exact Or.inr present
        · exact Or.inl found
        · exact Or.inr found

theorem eraseDupsLoop_distinct {α : Type} [BEq α] [LawfulBEq α] (entries seen : List α)
    (unique : seen.Nodup) : (List.eraseDups.loop entries seen).Nodup := by
  induction entries generalizing seen with
  | nil =>
    apply List.pairwise_reverse.mpr
    exact unique.imp (fun unequal same => unequal same.symm)
  | cons first rest ih =>
    rw [List.eraseDups.loop]
    cases mark : seen.elem first
    · exact ih _ (List.nodup_cons.mpr ⟨fun listed => Bool.eq_false_iff.mp mark (List.elem_iff.mpr listed),unique⟩)
    · exact ih _ unique

theorem quietVerticalSignatures_member {width : Nat} (profile : List Nat) :
    profile ∈ quietVerticalSignatures width ↔
      ∃ parent : QuietVerticalParent width, quietVerticalQuiet parent = true ∧ quietVerticalProfile parent = profile := by
  unfold quietVerticalSignatures List.eraseDups
  simp only [eraseDupsLoop_member,List.not_mem_nil,or_false,List.mem_map,List.mem_filter,mem_finRange,true_and]
  rfl

private theorem quietVerticalSignatures_distinct (width : Nat) : (quietVerticalSignatures width).Nodup :=
  eraseDupsLoop_distinct _ [] List.Pairwise.nil

theorem quietVerticalSignatures_canonical_count (width : Nat) (positive : 0 < width) :
    (quietVerticalSignatures width).length = (quietVerticalCanonicalParents width).length := by
  let reps := (quietVerticalCanonicalParents width).map quietVerticalProfile
  have belongs (profile : List Nat) : profile ∈ quietVerticalSignatures width ↔ profile ∈ reps := by
    rw [quietVerticalSignatures_member]
    constructor
    · rintro ⟨parent,quiet,rfl⟩
      obtain ⟨canonical,clean,legal,equal⟩ := quietVerticalCanonical_exists positive parent quiet
      exact List.mem_map.mpr ⟨canonical,(quietVerticalCanonicalParents_mem canonical).mpr ⟨legal,clean⟩,
        ((quietVerticalProfile_iff parent canonical).mpr equal).symm⟩
    · intro listed
      obtain ⟨parent,present,rfl⟩ := List.mem_map.mp listed
      exact ⟨parent,((quietVerticalCanonicalParents_mem parent).mp present).1,rfl⟩
  have equal : (quietVerticalSignatures width).length = reps.length :=
    Nat.le_antisymm (nodup_length_of_subset _ _ (quietVerticalSignatures_distinct width) (fun p => (belongs p).mp))
      (nodup_length_of_subset _ _ (quietVerticalCanonicalProfiles_distinct width positive) (fun p => (belongs p).mpr))
  simpa only [reps,List.length_map] using equal

/-- Each inverted pair removes one representative. The two overlapping
    inversion classes are counted once each. -/
theorem quietVerticalSignatures_count (width : Nat) (positive : 0 < width) :
    (quietVerticalSignatures width).length = (quietVerticalLegalParents width).length -
      (2^(quietVerticalResidueCount width 0) + 2^(quietVerticalResidueCount width 1) +
        2^(quietVerticalResidueCount width 2) - 2) := by
  rw [quietVerticalSignatures_canonical_count width positive,quietVerticalCanonicalParents_size]

end CVLab

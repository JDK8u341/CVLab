import CVLab.MaskSupport
import CVLab.SlotInteraction

namespace CVLab

def MaskTestsAgree (bank : List Nat) (left right : Nat) : Prop :=
  ∀ support ∈ bank, MaskHits left support ↔ MaskHits right support

theorem maskTestsAgree_unionOf {bank : List Nat} {left right support : Nat}
    (agree : MaskTestsAgree bank left right) (covered : MaskUnionOf bank support) :
    MaskHits left support ↔ MaskHits right support := by
  obtain ⟨parts,listed,rfl⟩ := covered
  simp only [maskHits_union]
  constructor
  · rintro ⟨part,inside,hit⟩
    exact ⟨part,inside,(agree part (listed part inside)).mp hit⟩
  · rintro ⟨part,inside,hit⟩
    exact ⟨part,inside,(agree part (listed part inside)).mpr hit⟩

def maskDifference (allowed removed : Nat) : Nat :=
  allowed ^^^ (allowed &&& removed)

@[simp] theorem maskDifference_bit (allowed removed i : Nat) :
    (maskDifference allowed removed).testBit i =
      (allowed.testBit i && !removed.testBit i) := by
  rw [maskDifference,Nat.testBit_xor,Nat.testBit_and]
  cases allowed.testBit i <;> cases removed.testBit i <;> decide

theorem maskDifference_subset (allowed removed : Nat) : MaskSubset (maskDifference allowed removed) allowed := by
  intro i seen
  rw [maskDifference_bit] at seen
  exact (Bool.and_eq_true_iff.mp seen).1

theorem maskDifference_misses_iff {allowed removed support : Nat} (inside : MaskSubset support allowed) :
    ¬ MaskHits (maskDifference allowed removed) support ↔ MaskSubset support removed := by
  constructor
  · intro misses i present
    apply Classical.byContradiction
    intro absent
    have outside : removed.testBit i = false := Bool.eq_false_iff.mpr absent
    apply misses
    exact (maskHits_iff_bit _ _).mpr ⟨i,by simp [inside i present,outside],present⟩
  · intro within hit
    obtain ⟨i,left,right⟩ := (maskHits_iff_bit _ _).mp hit
    simp [within i right] at left

def maskMissedUnion (bank : List Nat) (pool : Nat) : Nat :=
  maskUnion (bank.filter fun support => pool &&& support == 0)

theorem maskMissedUnion_misses (bank : List Nat) (pool : Nat) :
    ¬ MaskHits pool (maskMissedUnion bank pool) := by
  intro hit
  obtain ⟨support,present,hits⟩ := (maskHits_union _ _).mp hit
  exact hits (beq_iff_eq.mp (List.mem_filter.mp present).2)

theorem maskMissedUnion_contains_iff {bank : List Nat} {pool support : Nat} (listed : support ∈ bank) :
    MaskSubset support (maskMissedUnion bank pool) ↔ ¬ MaskHits pool support := by
  constructor
  · intro included hit
    apply maskMissedUnion_misses bank pool
    obtain ⟨i,left,right⟩ := (maskHits_iff_bit _ _).mp hit
    exact (maskHits_iff_bit _ _).mpr ⟨i,left,included i right⟩
  · intro missing
    have zero : pool &&& support = 0 := Classical.not_not.mp missing
    exact maskUnion_contains (List.mem_filter.mpr ⟨listed,beq_iff_eq.mpr zero⟩)

theorem maskTestsAgree_iff_missedUnion (bank : List Nat) (a b : Nat) :
    MaskTestsAgree bank a b ↔ maskMissedUnion bank a = maskMissedUnion bank b := by
  constructor
  · intro agree
    have equal (part : Nat) (listed : part ∈ bank) : (a &&& part == 0) = (b &&& part == 0) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      simpa only [MaskHits,Classical.not_not] using not_congr (agree part listed)
    unfold maskMissedUnion
    congr 1
    exact List.filter_congr fun part listed => equal part listed
  · intro equal part listed
    have misses : ¬ MaskHits a part ↔ ¬ MaskHits b part := by
      rw [← maskMissedUnion_contains_iff (pool := a) listed,← maskMissedUnion_contains_iff (pool := b) listed,equal]
    simpa only [Classical.not_not] using not_congr misses

/-- The numerical complement of the union of all missed supports is the
    greatest pool with exactly the same test answers. -/
def maskSaturate (bank : List Nat) (allowed pool : Nat) : Nat :=
  maskDifference allowed (maskMissedUnion bank pool)

theorem maskSaturate_agrees {bank : List Nat} {allowed pool : Nat}
    (inside : MaskSubset pool allowed) : MaskTestsAgree bank pool (maskSaturate bank allowed pool) := by
  have extensive : MaskSubset pool (maskSaturate bank allowed pool) := by
    intro i active
    have missed : (maskMissedUnion bank pool).testBit i = false :=
      Bool.eq_false_iff.mpr (fun found => maskMissedUnion_misses _ _ ((maskHits_iff_bit _ _).mpr ⟨i,active,found⟩))
    simp [maskSaturate,inside i active,missed]
  intro support listed
  constructor
  · intro hit
    obtain ⟨i,source,target⟩ := (maskHits_iff_bit _ _).mp hit
    exact (maskHits_iff_bit _ _).mpr ⟨i,extensive i source,target⟩
  · intro hit
    apply Classical.byContradiction
    intro missing
    obtain ⟨i,source,target⟩ := (maskHits_iff_bit _ _).mp hit
    have excluded := (maskMissedUnion_contains_iff (pool := pool) listed).mpr missing i target
    simp [maskSaturate,excluded] at source

theorem maskSaturate_greatest {bank : List Nat} {allowed left right : Nat}
    (inside : MaskSubset right allowed) (agree : MaskTestsAgree bank left right) :
    MaskSubset right (maskSaturate bank allowed left) := by
  intro i active
  have equal := (maskTestsAgree_iff_missedUnion bank _ _).mp agree
  have missed : (maskMissedUnion bank right).testBit i = false :=
    Bool.eq_false_iff.mpr (fun found => maskMissedUnion_misses _ _ ((maskHits_iff_bit _ _).mpr ⟨i,active,found⟩))
  simp [maskSaturate,equal,inside i active,missed]

/-- The exact class descriptors are the unions of the support family. -/
theorem maskMissedUnion_range {bank : List Nat} {allowed value : Nat}
    (bounded : ∀ mask ∈ bank, MaskSubset mask allowed) :
    MaskUnionOf bank value ↔ ∃ pool, MaskSubset pool allowed ∧ maskMissedUnion bank pool = value := by
  constructor
  · rintro ⟨pieces,fromBank,rfl⟩
    let pool := maskDifference allowed (maskUnion pieces)
    refine ⟨pool,maskDifference_subset _ _,MaskSubset.antisymm ?_ ?_⟩
    · apply maskUnion_least
      intro item listed
      obtain ⟨inBank,misses⟩ := List.mem_filter.mp listed
      exact (maskDifference_misses_iff (bounded item inBank)).mp
        (fun hit => hit (beq_iff_eq.mp misses))
    · apply maskUnion_least
      intro item listed
      apply (maskMissedUnion_contains_iff (pool := pool) (fromBank item listed)).mpr
      exact (maskDifference_misses_iff (bounded item (fromBank item listed))).mpr (maskUnion_contains listed)
  · rintro ⟨pool,_,rfl⟩
    exact ⟨_,fun _ listed => (List.mem_filter.mp listed).1,rfl⟩

def MaskSupportEssential (bank : List Nat) (support pivot : Nat) : Prop :=
  support.testBit pivot = true ∧
    ∀ other ∈ bank, MaskSubset other support → other.testBit pivot = true → other = support

/-- Two concrete pools isolate a support test. The same pools agree on all
    other realizable tests, even on the supports outside the chosen bank. -/
theorem maskSupportEssential_pair {bank : List Nat} {allowed support pivot : Nat}
    (inside : MaskSubset support allowed) (essential : MaskSupportEssential bank support pivot) :
    ∃ left right, MaskSubset left allowed ∧ MaskSubset right allowed ∧ MaskSubset left right ∧
      ∀ candidate, MaskUnionOf bank candidate → MaskSubset candidate allowed →
        ((MaskHits right candidate ∧ ¬ MaskHits left candidate) ↔ candidate = support) := by
  let left := maskDifference allowed support
  let right := left ||| 2^pivot
  have single : MaskSubset (2^pivot) allowed := by
    intro i active
    rw [Nat.testBit_two_pow,decide_eq_true_eq] at active
    simpa only [← active] using inside pivot essential.1
  refine ⟨left,right,maskDifference_subset _ _,?_,?_,?_⟩
  · intro i active
    rw [Nat.testBit_or,Bool.or_eq_true_iff] at active
    exact active.elim (maskDifference_subset _ _ i) (single i)
  · intro i active
    simp [right,Nat.testBit_or,active]
  · intro candidate covered fits
    constructor
    · rintro ⟨rightFinds,leftMisses⟩
      have included : MaskSubset candidate support :=
        (maskDifference_misses_iff fits).mp leftMisses
      obtain ⟨i,source,seen⟩ := (maskHits_iff_bit _ _).mp rightFinds
      rw [Nat.testBit_or,Bool.or_eq_true_iff] at source
      rcases source with impossible | probe
      · exact (leftMisses ((maskHits_iff_bit _ _).mpr ⟨i,impossible,seen⟩)).elim
      · rw [Nat.testBit_two_pow,decide_eq_true_eq] at probe
        subst i
        obtain ⟨part,member,marked,below⟩ := covered.parts_wholly_inside seen
        have same := essential.2 part member (below.trans included) marked
        rw [same] at below
        exact included.antisymm below
    · rintro rfl
      exact ⟨(maskHits_iff_bit _ _).mpr ⟨pivot,by simp [right,Nat.testBit_two_pow],essential.1⟩,
        (maskDifference_misses_iff inside).mpr (fun _ h => h)⟩

/-- Every bank support with an essential bit is needed by any exact list of
    realizable tests on all legal pools. -/
theorem maskTestCount_lower {Label : Type} (support : List Label → Nat) (allowed : Nat)
    (bank : List Nat) (unique : bank.Nodup)
    (available : ∀ mask ∈ bank, ∃ word, support word = mask)
    (essential : ∀ mask ∈ bank, ∃ pivot, MaskSupportEssential bank mask pivot)
    (covers : ∀ word, MaskUnionOf bank (support word))
    (bounded : ∀ word, MaskSubset (support word) allowed)
    (words : List (List Label))
    (complete : ∀ a b, MaskSubset a allowed → MaskSubset b allowed →
      (∀ word ∈ words, MaskHits a (support word) ↔ MaskHits b (support word)) →
      ∀ word, MaskHits a (support word) ↔ MaskHits b (support word)) :
    bank.length ≤ words.length := by
  have present (mask : Nat) (listed : mask ∈ bank) : mask ∈ words.map support := by
    obtain ⟨word,realized⟩ := available mask listed
    obtain ⟨pivot,needed⟩ := essential mask listed
    have fits : MaskSubset mask allowed := realized ▸ bounded word
    obtain ⟨left,right,lo,hi,le,separates⟩ := maskSupportEssential_pair fits needed
    apply Classical.byContradiction
    intro absent
    have sameTest (other : List Label) (member : other ∈ words) :
        MaskHits left (support other) ↔ MaskHits right (support other) := by
      constructor
      · intro hit
        obtain ⟨i,has,seen⟩ := (maskHits_iff_bit _ _).mp hit
        exact (maskHits_iff_bit _ _).mpr ⟨i,le i has,seen⟩
      · intro hit
        apply Classical.byContradiction
        intro no
        apply absent
        exact List.mem_map.mpr ⟨other,member,(separates _ (covers other) (bounded other)).mp ⟨hit,no⟩⟩
    have differ := (separates _ (covers word) (bounded word)).mpr realized
    exact differ.2 ((complete left right lo hi sameTest word).mpr differ.1)
  simpa only [List.length_map] using nodup_length_of_subset _ _ unique present

end CVLab

import CVLab.MaskSupportTests
import CVLab.QuietVerticalCutMatrix
import CVLab.QuietVerticalWidthFiveTable

namespace CVLab

/-- The raw parent rows that admit a given continuation. -/
def quietVerticalBackward {width : Nat} (word : List (QuietVerticalLabel width)) : Nat :=
  quietVerticalPackedRun (quietVerticalPackedInitial width) word.reverse

def QuietVerticalPoolFrom {width : Nat} (pool : Nat) (word : List (QuietVerticalLabel width)) : Prop :=
  ∃ parent : QuietVerticalParent width, pool.testBit parent.val = true ∧ QuietVerticalFrom parent word

def QuietVerticalPoolEquivalent (width : Nat) (a b : Nat) : Prop :=
  ∀ word : List (QuietVerticalLabel width), QuietVerticalPoolFrom a word ↔ QuietVerticalPoolFrom b word

theorem quietVerticalBackward_bit {width : Nat} (word : List (QuietVerticalLabel width))
    {i : Nat} (bitSet : (quietVerticalBackward word).testBit i = true) : i < 2^(width+2) := by
  apply Classical.byContradiction
  intro outside
  have upper : quietVerticalBackward word < 2^(2^(width+2)) :=
    quietVerticalPackedRun_bound _ (packBits_bound _ _) word.reverse
  have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le upper
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt outside)))
  rw [off] at bitSet
  contradiction

theorem quietVerticalBackward_subset {width : Nat} (word : List (QuietVerticalLabel width)) :
    MaskSubset (quietVerticalBackward word) (quietVerticalPackedInitial width) := by
  intro i bitSet
  let parent : QuietVerticalParent width := ⟨i,quietVerticalBackward_bit word bitSet⟩
  have clean := ((quietVerticalFrom_iff_bit parent word).mpr bitSet).1
  exact (congrFun (tabulate_observation quietVerticalQuiet) parent).trans clean

theorem quietVerticalPoolFrom_iff_hit {width : Nat} (pool : Nat) (word : List (QuietVerticalLabel width)) :
    QuietVerticalPoolFrom pool word ↔ MaskHits pool (quietVerticalBackward word) := by
  rw [maskHits_iff_bit]
  constructor
  · rintro ⟨parent,on,future⟩
    exact ⟨parent.val,on,(quietVerticalFrom_iff_bit parent word).mp future⟩
  · rintro ⟨i,on,accepted⟩
    let parent : QuietVerticalParent width := ⟨i,quietVerticalBackward_bit word accepted⟩
    exact ⟨parent,on,(quietVerticalFrom_iff_bit parent word).mpr accepted⟩

theorem quietVerticalPoolFrom_cons {width : Nat} (pool : Nat) (label : QuietVerticalLabel width)
    (tail : List (QuietVerticalLabel width)) :
    QuietVerticalPoolFrom pool (label :: tail) ↔ QuietVerticalPoolFrom (quietVerticalPackedAdvance pool label) tail := by
  have source_iff (parent : QuietVerticalParent width) :
      (quietVerticalPackedAdvance pool label).testBit parent.val = true ↔
        ∃ origin : QuietVerticalParent width, pool.testBit origin.val = true ∧ quietVerticalEdge label origin parent = true := by
    unfold quietVerticalPackedAdvance
    simp only [selectMaskUnion_bit,mem_finRange,true_and]
    have entry (origin : QuietVerticalParent width) :
        (tabulate (quietVerticalEdge label origin)).testBit parent.val = quietVerticalEdge label origin parent :=
      congrFun (tabulate_observation (quietVerticalEdge label origin)) parent
    simp only [entry]
  constructor
  · rintro ⟨parent,on,_,finish,middle,edge,path⟩
    exact ⟨middle,(source_iff middle).mpr ⟨parent,on,edge⟩,(quietVerticalEdge_quiet edge).2,finish,path⟩
  · rintro ⟨parent,on,_,finish,path⟩
    obtain ⟨origin,active,edge⟩ := (source_iff parent).mp on
    exact ⟨origin,active,(quietVerticalEdge_quiet edge).1,finish,parent,edge,path⟩

theorem quietVerticalPoolEquivalent_advance {width a b : Nat}
    (same : QuietVerticalPoolEquivalent width a b) (label : QuietVerticalLabel width) :
    QuietVerticalPoolEquivalent width (quietVerticalPackedAdvance a label) (quietVerticalPackedAdvance b label) := by
  intro word
  rw [← quietVerticalPoolFrom_cons,← quietVerticalPoolFrom_cons]
  exact same (label :: word)

theorem quietVerticalPoolFrom_or {width a b : Nat} (word : List (QuietVerticalLabel width)) :
    QuietVerticalPoolFrom (a ||| b) word ↔ QuietVerticalPoolFrom a word ∨ QuietVerticalPoolFrom b word := by
  simp only [QuietVerticalPoolFrom,Nat.testBit_or,Bool.or_eq_true_iff]
  constructor
  · rintro ⟨parent,fromA | fromB,future⟩
    · exact Or.inl ⟨parent,fromA,future⟩
    · exact Or.inr ⟨parent,fromB,future⟩
  · rintro (⟨parent,fromA,future⟩ | ⟨parent,fromB,future⟩)
    · exact ⟨parent,Or.inl fromA,future⟩
    · exact ⟨parent,Or.inr fromB,future⟩

theorem quietVerticalPoolEquivalent_union {width a b c d : Nat}
    (first : QuietVerticalPoolEquivalent width a b) (second : QuietVerticalPoolEquivalent width c d) :
    QuietVerticalPoolEquivalent width (a ||| c) (b ||| d) := by
  intro word
  simpa only [quietVerticalPoolFrom_or] using or_congr (first word) (second word)

theorem quietVerticalPoolFrom_prefix {width : Nat} (prefixWord word : List (QuietVerticalLabel width)) :
    QuietVerticalPoolFrom (quietVerticalPackedRun (quietVerticalPackedInitial width) prefixWord) word ↔
      QuietVerticalAccepts (prefixWord ++ word) := by
  rw [quietVerticalPoolFrom_iff_hit,quietVertical_cut_iff]
  rfl

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def poolAfterTen := widthFiveAdvance widthFiveInitialPool 10
private def poolAfterFourteen := widthFiveAdvance widthFiveInitialPool 14

private theorem poolAfterTenFourteen_step :
    ∀ label : QuietVerticalLabel 5, widthFiveAdvance poolAfterTen label = widthFiveAdvance poolAfterFourteen label := by
  decide +kernel

private theorem poolAfterTenFourteen_equal :
    QuietVerticalPoolEquivalent 5 poolAfterTen poolAfterFourteen := by
  intro word
  cases word with
  | nil =>
    rw [quietVerticalPoolFrom_iff_hit,quietVerticalPoolFrom_iff_hit]
    change MaskHits poolAfterTen (quietVerticalPackedInitial 5) ↔ MaskHits poolAfterFourteen (quietVerticalPackedInitial 5)
    rw [widthFiveInitial_verified]
    unfold MaskHits
    decide +kernel
  | cons label rest =>
    rw [quietVerticalPoolFrom_cons,quietVerticalPoolFrom_cons,← widthFiveAdvance_eq,
      poolAfterTenFourteen_step label]

private theorem poolAfterTen_eq :
    quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) [10] = poolAfterTen := by
  rw [widthFiveInitial_verified]
  exact (congrFun (congrFun widthFiveAdvance_eq widthFiveInitialPool) 10).symm

private theorem poolAfterFourteen_eq :
    quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) [14] = poolAfterFourteen := by
  rw [widthFiveInitial_verified]
  exact (congrFun (congrFun widthFiveAdvance_eq widthFiveInitialPool) 14).symm

/-- Distinct reachable parent pools can have identical free futures. A fixed
    choice for the shared parent distinguishes these two one-row histories. -/
theorem quietVertical_one_row_pool_collision :
    (∀ word : List (QuietVerticalLabel 5), QuietVerticalAccepts (10 :: word) ↔
      QuietVerticalAccepts (14 :: word)) ∧
    QuietVerticalFrom (34 : QuietVerticalParent 5) [10] ∧
    ¬ QuietVerticalFrom (34 : QuietVerticalParent 5) [14] := by
  constructor
  · intro word
    have same : QuietVerticalPoolFrom (quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) [10]) word ↔
        QuietVerticalPoolFrom (quietVerticalPackedRun (width := 5) (quietVerticalPackedInitial 5) [14]) word := by
      simpa only [poolAfterTen_eq,poolAfterFourteen_eq] using poolAfterTenFourteen_equal word
    simpa only [List.cons_append,List.nil_append] using
      (quietVerticalPoolFrom_prefix [10] word).symm.trans
        (same.trans (quietVerticalPoolFrom_prefix [14] word))
  · simp only [quietVerticalFrom_iff_bit, show ([10] : List (QuietVerticalLabel 5)).reverse = [10] from rfl,
      show ([14] : List (QuietVerticalLabel 5)).reverse = [14] from rfl,poolAfterTen_eq,poolAfterFourteen_eq]
    decide +kernel

end CVLab

import CVLab.QuietVerticalSlice
import CVLab.QuietVerticalWidthFour
import CVLab.QuietVerticalWidthFive

namespace CVLab

def QuietVerticalFollowerEquivalent {width : Nat} (a b : QuietVerticalParent width) : Prop :=
  ∀ word : List (QuietVerticalLabel width), QuietVerticalFrom a word ↔ QuietVerticalFrom b word

/-- A difference anywhere in a wider interface can be tested in a five-column
    window and lifted to a continuation of the full interface. -/
theorem quietVerticalFollowers_iff_four {width : Nat} (wide : 5 ≤ width)
    (a b : QuietVerticalParent width)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true) :
    (∀ word : List (QuietVerticalLabel width), word.length ≤ 4 →
      (QuietVerticalFrom a word ↔ QuietVerticalFrom b word)) ↔
      ∀ site : Fin width, quietVerticalSignature a site.val = quietVerticalSignature b site.val := by
  constructor
  · intro equally site
    let offset := min site.val (width-5)
    have fit : offset+5 ≤ width := by
      have := Nat.min_le_right site.val (width-5)
      dsimp [offset]
      omega
    have left : offset ≤ site.val := Nat.min_le_left _ _
    have openIndex : site.val-offset < 5 := by
      have rank := site.isLt
      dsimp [offset]
      omega
    let localSite : Fin 5 := ⟨site.val-offset,openIndex⟩
    let aSlice := quietVerticalSlice offset 5 a
    let bSlice := quietVerticalSlice offset 5 b
    have narrow : ∀ word : List (QuietVerticalLabel 5), word.length ≤ 4 →
        (QuietVerticalFrom aSlice word ↔ QuietVerticalFrom bSlice word) := by
      intro word short
      have carry {before after : QuietVerticalParent width} (clean : quietVerticalQuiet before = true)
          (same : ∀ w : List (QuietVerticalLabel width), w.length ≤ 4 →
            QuietVerticalFrom before w → QuietVerticalFrom after w)
          (allowed : QuietVerticalFrom (quietVerticalSlice offset 5 before) word) :
          QuietVerticalFrom (quietVerticalSlice offset 5 after) word := by
        obtain ⟨full,projects,holds⟩ := quietVerticalFrom_lift offset 5 fit word before clean allowed
        have length : full.length = word.length := by
          simpa only [List.length_map] using congrArg List.length projects
        rw [← projects]
        exact quietVerticalFrom_slice offset 5 fit after full (same full (length.symm ▸ short) holds)
      exact ⟨carry aQuiet (fun w h => (equally w h).mp),carry bQuiet (fun w h => (equally w h).mpr)⟩
    have same := quietVerticalWidthFive_signature_of_four aSlice bSlice
      (quietVerticalSlice_quiet offset 5 a aQuiet) (quietVerticalSlice_quiet offset 5 b bQuiet) narrow localSite
    change quietVerticalSignature (quietVerticalSlice offset 5 a) localSite.val =
      quietVerticalSignature (quietVerticalSlice offset 5 b) localSite.val at same
    rw [quietVerticalSignature_slice _ _ _ localSite,quietVerticalSignature_slice _ _ _ localSite,
      show (offset : Int)+(localSite.val : Int) = (site.val : Int) by dsimp [localSite]; omega] at same
    exact same
  · intro same word _
    exact quietVerticalFrom_signature a b aQuiet bQuiet same word

theorem quietVerticalFollowerEquivalent_iff_signature {width : Nat} (wide : 5 ≤ width)
    (a b : QuietVerticalParent width)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true) :
    QuietVerticalFollowerEquivalent a b ↔
      ∀ site : Fin width, quietVerticalSignature a site.val = quietVerticalSignature b site.val :=
  ⟨fun holds => (quietVerticalFollowers_iff_four wide a b aQuiet bQuiet).mp (fun w _ => holds w),
    fun same word => quietVerticalFrom_signature a b aQuiet bQuiet same word⟩

private theorem quietVerticalWidthFour_first (parent : QuietVerticalParent 4)
    (label : QuietVerticalLabel 4) (rest : List (QuietVerticalLabel 4)) :
    QuietVerticalFrom parent (label::rest) ↔ QuietVerticalFrom parent [label] := by
  rw [quietVerticalFrom_iff_bit,quietVerticalFrom_iff_bit,List.reverse_cons,quietVertical_widthFour_latest]
  rfl

private def quietVerticalLabelWiden {width : Nat} (narrow : width ≤ 4) (label : QuietVerticalLabel width) :
    QuietVerticalLabel 4 :=
  ⟨label.val,Nat.lt_of_lt_of_le label.isLt (Nat.pow_le_pow_right (by decide) narrow)⟩

private theorem quietVerticalLabelSlice_widen {width : Nat} (narrow : width ≤ 4)
    (label : QuietVerticalLabel width) :
    quietVerticalLabelSlice 0 width (quietVerticalLabelWiden narrow label) = label := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases fits : i < width
  · simpa only [Nat.zero_add,quietVerticalLabelWiden] using
      quietVerticalLabelSlice_bit 0 width (quietVerticalLabelWiden narrow label) ⟨i,fits⟩
  · have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt fits)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (quietVerticalLabelSlice _ _ _).isLt bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le label.isLt bound)]

/-- Through width four, a fixed quiet parent admits a nonempty continuation
    exactly when it admits the first label. -/
theorem quietVerticalSmallWidth_first {width : Nat} (narrow : width ≤ 4)
    (parent : QuietVerticalParent width) (label : QuietVerticalLabel width)
    (rest : List (QuietVerticalLabel width)) :
    QuietVerticalFrom parent (label::rest) ↔ QuietVerticalFrom parent [label] := by
  constructor
  · rintro ⟨quiet,_,middle,edge,_⟩
    exact ⟨quiet,middle,middle,edge,rfl⟩
  · rintro ⟨quiet,_,middle,edge,_⟩
    let low := quietVerticalEmbed 0 4 parent
    let up := quietVerticalEmbed 0 4 middle
    let first := quietVerticalOutput low up
    have lowQuiet := quietVerticalEmbed_quiet 0 4 parent quiet
    have midQuiet := (quietVerticalEdge_quiet edge).2
    have upQuiet := quietVerticalEmbed_quiet 0 4 middle midQuiet
    have aFit : 0+width ≤ 4 := by simpa
    have firstOnly : QuietVerticalFrom low [first] := ⟨lowQuiet,up,up,quietVerticalOutput_edge _ _ lowQuiet upQuiet,rfl⟩
    have extended := (quietVerticalWidthFour_first low first (rest.map (quietVerticalLabelWiden narrow))).mpr firstOnly
    have projected := quietVerticalFrom_slice 0 width aFit low _ extended
    have tail : (rest.map (quietVerticalLabelWiden narrow)).map (quietVerticalLabelSlice 0 width) = rest := by
      rw [List.map_map]
      have eq : quietVerticalLabelSlice 0 width ∘ quietVerticalLabelWiden narrow = id := by
        funext l
        exact quietVerticalLabelSlice_widen narrow l
      rw [eq,List.map_id]
    have firstProjects : quietVerticalLabelSlice 0 width first = label := by
      dsimp only [first]
      rw [quietVerticalOutput_slice 0 width aFit,quietVerticalSlice_embed 0 4 aFit parent,
        quietVerticalSlice_embed 0 4 aFit middle]
      exact ((quietVerticalEdge_eq_output _ _ _ quiet midQuiet).mp edge).symm
    rw [List.map_cons,tail,firstProjects,quietVerticalSlice_embed 0 4 aFit parent] at projected
    exact projected

theorem quietVerticalSmallWidth_followers_iff_first {width : Nat} (narrow : width ≤ 4)
    (a b : QuietVerticalParent width) (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true) :
    QuietVerticalFollowerEquivalent a b ↔
      ∀ label : QuietVerticalLabel width, (QuietVerticalFrom a [label] ↔ QuietVerticalFrom b [label]) := by
  constructor
  · intro same l
    exact same [l]
  · intro same word
    cases word with
    | nil => exact ⟨fun _ => ⟨bQuiet,b,rfl⟩,fun _ => ⟨aQuiet,a,rfl⟩⟩
    | cons l rest =>
      rw [quietVerticalSmallWidth_first narrow a l rest,quietVerticalSmallWidth_first narrow b l rest]
      exact same l

end CVLab

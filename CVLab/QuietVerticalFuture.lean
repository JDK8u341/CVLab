import CVLab.QuietVerticalPacked
import CVLab.QuietVerticalSignatures

namespace CVLab

/-- Future output labels in a vertical composition with the bottom parent fixed.
    A word may choose all remaining parents independently subject to its edges. -/
def QuietVerticalFrom {width : Nat} (parent : QuietVerticalParent width)
    (labels : List (QuietVerticalLabel width)) : Prop :=
  quietVerticalQuiet parent = true ∧
    ∃ finish, relationTrace (fun l a b => quietVerticalEdge l a b = true) labels parent finish

theorem quietVerticalEdge_quiet {width : Nat} {label : QuietVerticalLabel width}
    {a b : QuietVerticalParent width} (edge : quietVerticalEdge label a b = true) :
    quietVerticalQuiet a = true ∧ quietVerticalQuiet b = true :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1)

theorem quietVerticalEdge_symmetric {width : Nat} (label : QuietVerticalLabel width)
    (a b : QuietVerticalParent width) : quietVerticalEdge label a b = quietVerticalEdge label b a := by
  unfold quietVerticalEdge
  rw [Bool.and_comm (quietVerticalQuiet a) (quietVerticalQuiet b)]
  have counts (x : Int) : quietVerticalCount a b x = quietVerticalCount b a x := by
    simp only [quietVerticalCount_signatures,Nat.add_comm]
  simp only [counts]

/-- A reversed word starting at any quiet row generates exactly the possible
    starting parents of the original word, since the vertical relation is symmetric. -/
theorem quietVerticalFrom_iff_bit {width : Nat} (parent : QuietVerticalParent width)
    (labels : List (QuietVerticalLabel width)) :
    QuietVerticalFrom parent labels ↔
      (quietVerticalPackedRun (quietVerticalPackedInitial width) labels.reverse).testBit parent.val = true := by
  let all := List.finRange (2^(width+2))
  let initial := all.filter quietVerticalQuiet
  have same (a : QuietVerticalParent width) :
      a ∈ initial ↔ (quietVerticalPackedInitial width).testBit a.val = true := by
    change a ∈ initial ↔ rowObservation _ (tabulate quietVerticalQuiet) a = true
    rw [tabulate_observation]
    simp [initial,all,mem_finRange]
  rw [← quietVerticalPackedRun_member _ initial same]
  rw [relationRun_member all quietVerticalEdge mem_finRange]
  have symmetric (l : QuietVerticalLabel width) (a b : QuietVerticalParent width)
      (edge : quietVerticalEdge l a b = true) : quietVerticalEdge l b a = true := by
    rwa [← quietVerticalEdge_symmetric l a b]
  constructor
  · rintro ⟨quiet,finish,path⟩
    have q := quietVerticalTrace_end labels parent finish quiet path
    exact ⟨finish,List.mem_filter.mpr ⟨mem_finRange _,q⟩,relationTrace_reverse _ symmetric path⟩
  · rintro ⟨finish,inside,path⟩
    have q := (List.mem_filter.mp inside).2
    have quiet := quietVerticalTrace_end labels.reverse finish parent q path
    exact ⟨quiet,finish,by simpa only [List.reverse_reverse] using relationTrace_reverse _ symmetric path⟩

theorem quietVerticalFrom_iff_singleton {width : Nat} (parent : QuietVerticalParent width)
    (quiet : quietVerticalQuiet parent = true) (word : List (QuietVerticalLabel width)) :
    QuietVerticalFrom parent word ↔ quietVerticalPackedRun (2^parent.val) word ≠ 0 := by
  let output := quietVerticalPackedRun (2^parent.val) word
  have related (q : QuietVerticalParent width) : q ∈ [parent] ↔ (2^parent.val : Nat).testBit q.val = true := by
    simp only [List.mem_singleton,Nat.testBit_two_pow,decide_eq_true_eq]
    exact ⟨fun h => congrArg Fin.val h.symm,fun h => Fin.ext h.symm⟩
  have trace := fun finish =>
    relationRun_member (List.finRange (2^(width+2))) quietVerticalEdge mem_finRange [parent] word finish
  have bits := quietVerticalPackedRun_member _ [parent] related word
  constructor
  · rintro ⟨_,finish,path⟩ empty
    have bitSet := (bits finish).mp ((trace finish).mpr ⟨parent,List.mem_cons_self, path⟩)
    simp [empty] at bitSet
  · intro nonzero
    have existsBit : ∃ index : QuietVerticalParent width, output.testBit index.val = true := by
      apply Classical.byContradiction
      intro missing
      apply nonzero
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.zero_testBit]
      by_cases valid : j < 2^(width+2)
      · exact Bool.eq_false_iff.mpr (fun yes => missing ⟨⟨j,valid⟩,yes⟩)
      · apply Nat.testBit_lt_two_pow
        apply Nat.lt_of_lt_of_le (quietVerticalPackedRun_bound _ (Nat.pow_lt_pow_of_lt (by decide) parent.isLt) word)
        exact Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt valid)
    obtain ⟨finish,bitSet⟩ := existsBit
    obtain ⟨start,initial,path⟩ := (trace finish).mp ((bits finish).mpr bitSet)
    rw [List.mem_singleton.mp initial] at path
    exact ⟨quiet,finish,path⟩

theorem quietVerticalFrom_signature {width : Nat} (a b : QuietVerticalParent width)
    (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true)
    (same : ∀ site : Fin width, quietVerticalSignature a site.val = quietVerticalSignature b site.val)
    (labels : List (QuietVerticalLabel width)) :
    QuietVerticalFrom a labels ↔ QuietVerticalFrom b labels := by
  cases labels with
  | nil => exact ⟨fun _ => ⟨bQuiet,b,rfl⟩,fun _ => ⟨aQuiet,a,rfl⟩⟩
  | cons label rest =>
    have agrees (middle : QuietVerticalParent width) (q : quietVerticalQuiet middle = true) :
        quietVerticalEdge label a middle = quietVerticalEdge label b middle :=
      quietVerticalEdge_signature_congr label a middle b middle aQuiet q bQuiet q same (fun _ => rfl)
    constructor
    · rintro ⟨_,finish,middle,first,tail⟩
      exact ⟨bQuiet,finish,middle,(agrees middle (quietVerticalEdge_quiet first).2).symm.trans first,tail⟩
    · rintro ⟨_,finish,middle,first,tail⟩
      exact ⟨aQuiet,finish,middle,(agrees middle (quietVerticalEdge_quiet first).2).trans first,tail⟩

theorem quietVerticalEdge_eq_output {width : Nat} (label : QuietVerticalLabel width)
    (a b : QuietVerticalParent width) (aQuiet : quietVerticalQuiet a = true) (bQuiet : quietVerticalQuiet b = true) :
    quietVerticalEdge label a b = true ↔ label = quietVerticalOutput a b := by
  constructor
  · intro edge
    have observed (x : Fin width) : (quietVerticalCount a b x.val == 3) = label.val.testBit x.val := by
      exact beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp edge).2 _ (mem_finRange x))
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases inside : i < width
    · exact (observed ⟨i,inside⟩).symm.trans (quietVerticalOutput_bit a b ⟨i,inside⟩).symm
    · have limit := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le label.isLt limit),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (quietVerticalOutput a b).isLt limit)]
  · rintro rfl
    exact quietVerticalOutput_edge a b aQuiet bQuiet

end CVLab

import CVLab.QuietVerticalFuture

namespace CVLab

/-- Retain an observed window together with one guard column on each side. -/
def quietVerticalSlice {width : Nat} (offset span : Nat) (row : QuietVerticalParent width) :
    QuietVerticalParent span :=
  quietVerticalClip span (fun x => quietVerticalRead row ((offset : Int)+x))

/-- Place a narrow parent in a wider crop, filling the remainder with dead cells. -/
def quietVerticalEmbed {span : Nat} (offset width : Nat) (row : QuietVerticalParent span) :
    QuietVerticalParent width :=
  quietVerticalClip width (fun x => quietVerticalRead row (x-(offset : Int)))

theorem quietVerticalSlice_read {width : Nat} (offset span : Nat) (row : QuietVerticalParent width)
    (x : Int) (inside : -1 ≤ x ∧ x ≤ (span : Int)) :
    quietVerticalRead (quietVerticalSlice offset span row) x = quietVerticalRead row ((offset : Int)+x) :=
  quietVerticalRead_clip span _ x inside

theorem quietVerticalSlice_quiet {width : Nat} (offset span : Nat) (row : QuietVerticalParent width)
    (quiet : quietVerticalQuiet row = true) : quietVerticalQuiet (quietVerticalSlice offset span row) = true := by
  apply quietVerticalQuiet_clip
  intro x
  simpa only [Int.add_sub_assoc,Int.add_assoc] using (quietVerticalQuiet_iff row).mp quiet ((offset : Int)+x)

theorem quietVerticalEmbed_quiet {span : Nat} (offset width : Nat) (row : QuietVerticalParent span)
    (quiet : quietVerticalQuiet row = true) : quietVerticalQuiet (quietVerticalEmbed offset width row) = true := by
  apply quietVerticalQuiet_clip
  intro x
  have prior := (quietVerticalQuiet_iff row).mp quiet (x-(offset : Int))
  simpa only [show x-(offset : Int)-1 = x-1-(offset : Int) by omega,
    show x-(offset : Int)+1 = x+1-(offset : Int) by omega] using prior

theorem quietVerticalRead_ext {width : Nat} (a b : QuietVerticalParent width)
    (reads : ∀ x, -1 ≤ x ∧ x ≤ (width : Int) → quietVerticalRead a x = quietVerticalRead b x) :
    a = b := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases here : i < width+2
  · have atBit := reads ((i : Int)-1) (by omega)
    simpa only [quietVerticalRead,Int.sub_add_cancel,middleValue,readBits_nat] using atBit
  · have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt here)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.isLt bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.isLt bound)]

theorem quietVerticalSlice_embed {span : Nat} (offset width : Nat)
    (fits : offset+span ≤ width) (row : QuietVerticalParent span) :
    quietVerticalSlice offset span (quietVerticalEmbed offset width row) = row := by
  apply quietVerticalRead_ext
  intro x inside
  rw [quietVerticalSlice_read offset span _ x inside]
  change quietVerticalRead (quietVerticalClip width _) ((offset : Int)+x) = _
  rw [quietVerticalRead_clip width _ _ (by omega)]
  congr 1
  omega

theorem quietVerticalSignature_slice {width : Nat} (offset span : Nat) (row : QuietVerticalParent width)
    (site : Fin span) :
    quietVerticalSignature (quietVerticalSlice offset span row) site.val =
      quietVerticalSignature row ((offset : Int)+(site.val : Int)) := by
  have bound := site.isLt
  unfold quietVerticalSignature
  rw [quietVerticalSlice_read offset span row ((site.val : Int)-1) (by omega),
    quietVerticalSlice_read offset span row site.val (by omega),
    quietVerticalSlice_read offset span row ((site.val : Int)+1) (by omega)]
  simp only [Int.add_sub_assoc,Int.add_assoc]

def quietVerticalLabelSlice {width : Nat} (offset span : Nat) (label : QuietVerticalLabel width) :
    QuietVerticalLabel span :=
  ⟨(label.val >>> offset) &&& (2^span-1),Nat.and_lt_two_pow _ (Nat.sub_lt (Nat.two_pow_pos span) (by decide))⟩

theorem quietVerticalLabelSlice_bit {width : Nat} (offset span : Nat) (label : QuietVerticalLabel width)
    (site : Fin span) :
    (quietVerticalLabelSlice offset span label).val.testBit site.val = label.val.testBit (offset+site.val) := by
  simp [quietVerticalLabelSlice,Nat.testBit_and,Nat.testBit_shiftRight,
    Nat.testBit_two_pow_sub_one,site.isLt,Nat.add_comm]

theorem quietVerticalOutput_slice {width : Nat} (offset span : Nat) (fits : offset+span ≤ width)
    (a b : QuietVerticalParent width) :
    quietVerticalLabelSlice offset span (quietVerticalOutput a b) =
      quietVerticalOutput (quietVerticalSlice offset span a) (quietVerticalSlice offset span b) := by
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < span
  · let x : Fin span := ⟨i,inside⟩
    let y : Fin width := ⟨offset+i,by omega⟩
    rw [quietVerticalLabelSlice_bit offset span _ x]
    change (quietVerticalOutput a b).val.testBit y.val =
      (quietVerticalOutput (quietVerticalSlice offset span a) (quietVerticalSlice offset span b)).val.testBit x.val
    rw [quietVerticalOutput_bit,quietVerticalOutput_bit,quietVerticalCount_signatures,
      quietVerticalCount_signatures,quietVerticalSignature_slice _ _ _ x,quietVerticalSignature_slice _ _ _ x]
    simp only [y,x,Int.natCast_add]
  · have bound := Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (Nat.le_of_not_gt inside)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (quietVerticalLabelSlice offset span (quietVerticalOutput a b)).isLt bound),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (quietVerticalOutput _ _).isLt bound)]

theorem quietVerticalTrace_slice {width : Nat} (offset span : Nat) (fits : offset+span ≤ width)
    {word : List (QuietVerticalLabel width)} {a b : QuietVerticalParent width}
    (path : relationTrace (fun l p q => quietVerticalEdge l p q = true) word a b) :
    relationTrace (fun l p q => quietVerticalEdge l p q = true)
      (word.map (quietVerticalLabelSlice offset span)) (quietVerticalSlice offset span a) (quietVerticalSlice offset span b) := by
  induction word generalizing a with
  | nil =>
    change a = b at path
    exact congrArg (quietVerticalSlice offset span) path
  | cons label rest ih =>
    obtain ⟨middle,first,tail⟩ := path
    have clean := quietVerticalEdge_quiet first
    have chosen := (quietVerticalEdge_eq_output label a middle clean.1 clean.2).mp first
    refine ⟨quietVerticalSlice offset span middle,?_,ih tail⟩
    apply (quietVerticalEdge_eq_output _ _ _
      (quietVerticalSlice_quiet offset span a clean.1) (quietVerticalSlice_quiet offset span middle clean.2)).mpr
    rw [chosen,quietVerticalOutput_slice offset span fits]

theorem quietVerticalFrom_slice {width : Nat} (offset span : Nat) (fits : offset+span ≤ width)
    (parent : QuietVerticalParent width) (word : List (QuietVerticalLabel width))
    (possible : QuietVerticalFrom parent word) :
    QuietVerticalFrom (quietVerticalSlice offset span parent) (word.map (quietVerticalLabelSlice offset span)) := by
  obtain ⟨quiet,finish,path⟩ := possible
  exact ⟨quietVerticalSlice_quiet offset span parent quiet,quietVerticalSlice offset span finish,
    quietVerticalTrace_slice offset span fits path⟩

/-- A narrow continuation can be lifted with a wider fixed parent. Outputs
    outside the window are determined by the chosen continuation parents. -/
theorem quietVerticalFrom_lift {width : Nat} (offset span : Nat) (fits : offset+span ≤ width)
    (word : List (QuietVerticalLabel span)) (parent : QuietVerticalParent width)
    (quiet : quietVerticalQuiet parent = true) (possible : QuietVerticalFrom (quietVerticalSlice offset span parent) word) :
    ∃ wide : List (QuietVerticalLabel width),
      wide.map (quietVerticalLabelSlice offset span) = word ∧ QuietVerticalFrom parent wide := by
  induction word generalizing parent with
  | nil => exact ⟨[],rfl,quiet,parent,rfl⟩
  | cons label rest ih =>
    obtain ⟨_,finish,middle,first,tail⟩ := possible
    have middleQuiet := (quietVerticalEdge_quiet first).2
    let next := quietVerticalEmbed offset width middle
    have stays : quietVerticalQuiet next = true := quietVerticalEmbed_quiet offset width middle middleQuiet
    have recovered : quietVerticalSlice offset span next = middle := quietVerticalSlice_embed offset width fits middle
    have nextPossible : QuietVerticalFrom (quietVerticalSlice offset span next) rest := by
      rw [recovered]
      exact ⟨middleQuiet,finish,tail⟩
    obtain ⟨wide,projects,_,ending,continues⟩ := ih next stays nextPossible
    let firstLabel := quietVerticalOutput parent next
    refine ⟨firstLabel::wide,?_,quiet,ending,next,quietVerticalOutput_edge parent next quiet stays,continues⟩
    simp only [List.map_cons,projects,List.cons.injEq,and_true,firstLabel]
    rw [quietVerticalOutput_slice offset span fits,recovered]
    exact ((quietVerticalEdge_eq_output label _ _
      (quietVerticalSlice_quiet offset span parent quiet) middleQuiet).mp first).symm

end CVLab

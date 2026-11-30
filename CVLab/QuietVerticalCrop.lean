import CVLab.QuietBandCrop
import CVLab.MiddleRowAlgebra
import CVLab.TypedRelationTrace

namespace CVLab

abbrev QuietVerticalParent (width : Nat) := MiddleRowState (width+2)
abbrev QuietVerticalLabel (width : Nat) := Fin (2^width)

def quietVerticalRead {width : Nat} (parent : QuietVerticalParent width) (x : Int) : Bool :=
  middleValue (x+1) parent

def quietVerticalClip (width : Nat) (row : Int → Bool) : QuietVerticalParent width :=
  ⟨packBits (fun i => row ((i : Int)-1)) 0 (width+2),packBits_bound _ _⟩

theorem quietVerticalRead_clip (width : Nat) (row : Int → Bool) (x : Int)
    (inside : -1 ≤ x ∧ x ≤ (width : Int)) :
    quietVerticalRead (quietVerticalClip width row) x = row x := by
  have nonneg : 0 ≤ x+1 := by omega
  have enough : (x+1).toNat < width+2 := by omega
  have cast : (((x+1).toNat : Nat) : Int)-1 = x := by omega
  simp only [quietVerticalRead, middleValue, readBits, quietVerticalClip, if_pos nonneg,
    testBit_packBits, Nat.zero_le, Nat.zero_add, true_and, if_pos enough, cast]

theorem quietVerticalRead_supported {width : Nat} (parent : QuietVerticalParent width) (x : Int)
    (outside : x < -1 ∨ (width : Int) < x) : quietVerticalRead parent x = false :=
  middleValue_outside (x+1) parent (by omega)

def quietVerticalQuiet {width : Nat} (parent : QuietVerticalParent width) : Bool :=
  (List.finRange width).all fun j =>
    !(rowLiveTriple (quietVerticalRead parent ((j.val : Int)-1)) (quietVerticalRead parent j.val)
      (quietVerticalRead parent ((j.val : Int)+1)))

theorem quietVerticalQuiet_iff {width : Nat} (parent : QuietVerticalParent width) :
    quietVerticalQuiet parent = true ↔
      ∀ x, rowLiveTriple (quietVerticalRead parent (x-1)) (quietVerticalRead parent x)
        (quietVerticalRead parent (x+1)) = false := by
  simp only [quietVerticalQuiet,List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  constructor
  · intro checks x
    by_cases inside : 0 ≤ x ∧ x < (width : Int)
    · let j : Fin width := ⟨x.toNat,by omega⟩
      have col : (j.val : Int) = x := Int.toNat_of_nonneg inside.1
      simpa only [col] using checks j
    · by_cases early : x < 0
      · simp [rowLiveTriple,quietVerticalRead_supported parent (x-1) (by omega)]
      · simp [rowLiveTriple,quietVerticalRead_supported parent (x+1) (by omega)]
  · intro checks j
    exact checks j.val

theorem quietVerticalQuiet_clip {width : Nat} (row : Int → Bool)
    (quiet : ∀ x, rowLiveTriple (row (x-1)) (row x) (row (x+1)) = false) :
    quietVerticalQuiet (quietVerticalClip width row) = true := by
  simp only [quietVerticalQuiet,List.all_eq_true,mem_finRange,true_implies,Bool.not_eq_true']
  intro j
  have bound := j.isLt
  rw [quietVerticalRead_clip width row ((j.val : Int)-1) (by omega),
    quietVerticalRead_clip width row (j.val : Int) (by omega),
    quietVerticalRead_clip width row ((j.val : Int)+1) (by omega)]
  exact quiet j.val

def quietVerticalCount {width : Nat} (lower upper : QuietVerticalParent width) (x : Int) : Nat :=
  let column := fun j => bit (quietVerticalRead lower j)+bit (quietVerticalRead upper j)
  column (x-1) + column x + column (x+1)

def quietVerticalEdge {width : Nat} (label : QuietVerticalLabel width)
    (lower upper : QuietVerticalParent width) : Bool :=
  quietVerticalQuiet lower && quietVerticalQuiet upper &&
    (List.finRange width).all fun j => (quietVerticalCount lower upper j.val == 3) == label.val.testBit j.val

theorem quietVerticalEdge_iff {width : Nat} (rule : Rule) (supported : rule = life ∨ rule = highLife)
    (label : QuietVerticalLabel width) (lower upper : QuietVerticalParent width) :
    quietVerticalEdge label lower upper = true ↔
      quietVerticalQuiet lower = true ∧ quietVerticalQuiet upper = true ∧
      ∀ j : Fin width, step rule (separatedRows (quietVerticalRead lower) (quietVerticalRead upper)) (j.val,1) =
        label.val.testBit j.val := by
  have read (lo : quietVerticalQuiet lower = true) (hi : quietVerticalQuiet upper = true) (x : Int) :
      step rule (separatedRows (quietVerticalRead lower) (quietVerticalRead upper)) (x,1) =
        (quietVerticalCount lower upper x == 3) := by
    rw [separatedRows_middle_step]
    exact quietBand_birth rule supported _ _ _ _ _ _
      ((quietVerticalQuiet_iff lower).mp lo x) ((quietVerticalQuiet_iff upper).mp hi x)
  simp only [quietVerticalEdge,Bool.and_eq_true_iff,List.all_eq_true,
    mem_finRange,true_implies,beq_iff_eq]
  constructor
  · rintro ⟨⟨lo,hi⟩,labels⟩
    exact ⟨lo,hi,fun j => (read lo hi _).trans (labels j)⟩
  · rintro ⟨lo,hi,labels⟩
    exact ⟨⟨lo,hi⟩,fun j => (read lo hi _).symm.trans (labels j)⟩

def quietVerticalLabels {height : Nat} (word : List (QuietBandLabel height)) :
    List (QuietVerticalLabel word.length) :=
  List.ofFn fun i : Fin height =>
    ⟨tabulate (fun j : Fin word.length => word[j.val].val.testBit i.val),packBits_bound _ _⟩

@[simp] theorem quietVerticalLabels_length {height : Nat} (word : List (QuietBandLabel height)) :
    (quietVerticalLabels word).length = height := by simp [quietVerticalLabels]

theorem quietVerticalLabels_bit {height : Nat} (word : List (QuietBandLabel height))
    (i : Fin (quietVerticalLabels word).length) (j : Fin word.length) :
    (quietVerticalLabels word)[i.val].val.testBit j.val = word[j.val].val.testBit i.val := by
  simp only [quietVerticalLabels,List.getElem_ofFn]
  exact congrFun (tabulate_observation (fun k : Fin word.length => word[k.val].val.testBit i.val)) j

def QuietVerticalAccepts {width : Nat} (labels : List (QuietVerticalLabel width)) : Prop :=
  ∃ start finish, quietVerticalQuiet start = true ∧ quietVerticalQuiet finish = true ∧
    relationTrace (fun label low up => quietVerticalEdge label low up = true) labels start finish

theorem quietVerticalAccepts_iff_run {width : Nat} (labels : List (QuietVerticalLabel width)) :
    QuietVerticalAccepts labels ↔ ∃ finish ∈ relationRun (List.finRange (2^(width+2))) quietVerticalEdge
      ((List.finRange (2^(width+2))).filter quietVerticalQuiet) labels, quietVerticalQuiet finish = true := by
  have trace := fun finish => relationRun_member (List.finRange (2^(width+2))) quietVerticalEdge
    mem_finRange ((List.finRange (2^(width+2))).filter quietVerticalQuiet) labels finish
  constructor
  · rintro ⟨start,finish,lo,hi,witness⟩
    exact ⟨finish,(trace finish).mpr ⟨start,List.mem_filter.mpr ⟨mem_finRange _,lo⟩,witness⟩,hi⟩
  · rintro ⟨finish,present,hi⟩
    obtain ⟨start,begins,witness⟩ := (trace finish).mp present
    exact ⟨start,finish,(List.mem_filter.mp begins).2,hi,witness⟩

def QuietVerticalCrop {width height : Nat} (rule : Rule) (labels : List (QuietVerticalLabel width))
    (rows : QuietBandParents height) : Prop :=
  QuietBandParentsQuiet rows ∧ ∀ (i : Fin labels.length) (x : Fin width),
    step rule (quietBandConfig rows) (x.val,2*(i.val : Int)+1) = labels[i.val].val.testBit x.val

/-- The vertical relation describes the exact planar geometry with just one
    horizontal parent row and two guard cells at every cut. -/
theorem quietVerticalCrop_iff_accepts {width height : Nat}
    (rule : Rule) (supported : rule = life ∨ rule = highLife) (labels : List (QuietVerticalLabel width))
    (sameHeight : labels.length = height) :
    (∃ rows : QuietBandParents height, QuietVerticalCrop rule labels rows) ↔ QuietVerticalAccepts labels := by
  constructor
  · rintro ⟨rows,quiet,output⟩
    let state (i : Nat) : QuietVerticalParent width :=
      if h : i < height+1 then quietVerticalClip width (rows ⟨i,h⟩) else 0
    have clean (i : Nat) (inside : i < height+1) : quietVerticalQuiet (state i) = true := by
      simpa only [state,dif_pos inside] using quietVerticalQuiet_clip _ (quiet ⟨i,inside⟩)
    refine ⟨state 0,state labels.length,clean _ (by omega),clean _ (by simp only [sameHeight]; omega),?_⟩
    apply (relationTrace_indexed _ _ _ _).mpr
    refine ⟨state,rfl,rfl,?_⟩
    intro i
    let j : Fin height := ⟨i.val,by simpa only [sameHeight] using i.isLt⟩
    let lower : Fin (height+1) := j.castSucc
    let upper : Fin (height+1) := j.succ
    have lo : state i.val = quietVerticalClip width (rows lower) := by
      unfold state
      rw [dif_pos (by have := j.isLt; change i.val < height at this; omega)]
      rfl
    have hi : state (i.val+1) = quietVerticalClip width (rows upper) := by
      unfold state
      rw [dif_pos (by have := j.isLt; change i.val < height at this; omega)]
      rfl
    apply (quietVerticalEdge_iff rule supported _ _ _).mpr
    refine ⟨clean _ (by have := j.isLt; change i.val < height at this; omega),
      clean _ (by have := j.isLt; change i.val < height at this; omega),?_⟩
    intro x
    have seen := output i x
    have lowRead : quietBandSlots rows (j.val : Int) = rows lower := quietBandSlots_at rows lower
    have highRead : quietBandSlots rows ((j.val : Int)+1) = rows upper := quietBandSlots_at rows upper
    rw [quietBandConfig,interleavedRow_local_step rule _ _ _ 1 (by decide),lowRead,highRead] at seen
    rw [lo,hi,separatedRows_middle_step]
    rw [separatedRows_middle_step] at seen
    have bound := x.isLt
    have preserves (r : Fin (height+1)) :
        (∀ z, -1 ≤ z ∧ z ≤ (width : Int) →
          quietVerticalRead (quietVerticalClip width (rows r)) z = rows r z) :=
      quietVerticalRead_clip width (rows r)
    dsimp only
    rw [preserves lower ((x.val : Int)-1) (by omega),preserves upper ((x.val : Int)-1) (by omega),
      preserves lower x.val (by omega),preserves upper x.val (by omega),
      preserves lower ((x.val : Int)+1) (by omega),preserves upper ((x.val : Int)+1) (by omega)]
    exact seen
  · rintro ⟨start,finish,_,hi,path⟩
    obtain ⟨state,_,ends,edges⟩ := (relationTrace_indexed _ labels start finish).mp path
    let rows : QuietBandParents height := fun i => quietVerticalRead (state i.val)
    refine ⟨rows,?_,?_⟩
    · intro i
      apply (quietVerticalQuiet_iff (state i.val)).mp
      by_cases internal : i.val < height
      · let j : Fin labels.length := ⟨i.val,by simpa only [sameHeight] using internal⟩
        exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (edges j)).1).1
      · have last : i.val = labels.length := by
          have bound := i.isLt
          have len : labels.length = height := sameHeight
          omega
        rwa [last,ends]
    · intro j x
      let i : Fin height := ⟨j.val,by simpa only [sameHeight] using j.isLt⟩
      let lower : Fin (height+1) := i.castSucc
      let upper : Fin (height+1) := i.succ
      have law := ((quietVerticalEdge_iff rule supported _ _ _).mp (edges j)).2.2 x
      have lowRead : quietBandSlots rows (j.val : Int) = rows lower := quietBandSlots_at rows lower
      have highRead : quietBandSlots rows ((j.val : Int)+1) = rows upper := quietBandSlots_at rows upper
      rw [quietBandConfig,interleavedRow_local_step rule _ _ _ 1 (by decide),lowRead,highRead]
      exact law

theorem quietBandCrop_iff_vertical {height : Nat}
    (rule : Rule) (supported : rule = life ∨ rule = highLife) (word : List (QuietBandLabel height)) :
    (∃ rows, QuietBandCrop rule word rows) ↔ QuietVerticalAccepts (quietVerticalLabels word) := by
  rw [← quietVerticalCrop_iff_accepts rule supported _ (quietVerticalLabels_length word)]
  constructor
  · rintro ⟨rows,quiet,outputs⟩
    refine ⟨rows,quiet,fun i x => ?_⟩
    rw [quietVerticalLabels_bit]
    exact outputs x ⟨i.val,by simpa only [quietVerticalLabels_length] using i.isLt⟩
  · rintro ⟨rows,quiet,outputs⟩
    refine ⟨rows,quiet,fun x i => ?_⟩
    let j : Fin (quietVerticalLabels word).length :=
      ⟨i.val,by simpa only [quietVerticalLabels_length] using i.isLt⟩
    exact (outputs j x).trans (quietVerticalLabels_bit word j x)

theorem quietBandSweeps_agree {height : Nat} (word : List (QuietBandLabel height)) :
    QuietBandAccepts word ↔ QuietVerticalAccepts (quietVerticalLabels word) :=
  (quietBandCrop_iff_window life (Or.inl rfl) word).symm.trans
    (quietBandCrop_iff_vertical life (Or.inl rfl) word)

end CVLab

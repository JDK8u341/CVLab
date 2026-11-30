import CVLab.QuietVerticalFuture

namespace CVLab

private theorem quietVerticalAssignedEdge {width height : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife)
    (assignment : Fin (height+1) → QuietVerticalParent width) (i : Fin height)
    (label : QuietVerticalLabel width) :
    quietVerticalEdge label (assignment i.castSucc) (assignment i.succ) = true ↔
      (quietVerticalQuiet (assignment i.castSucc) = true ∧
       quietVerticalQuiet (assignment i.succ) = true ∧
       ∀ x : Fin width, step rule (quietBandConfig (quietVerticalRead ∘ assignment)) (x.val,2*(i.val : Int)+1) =
         label.val.testBit x.val) := by
  let rows : QuietBandParents height := quietVerticalRead ∘ assignment
  have lo : quietBandSlots rows (i.val : Int) = rows i.castSucc := quietBandSlots_at rows i.castSucc
  have hi : quietBandSlots rows ((i.val : Int)+1) = rows i.succ := quietBandSlots_at rows i.succ
  rw [quietVerticalEdge_iff rule supported]
  have same (x : Fin width) :
      step rule (quietBandConfig rows) (x.val,2*(i.val : Int)+1) =
      step rule (separatedRows (quietVerticalRead (assignment i.castSucc)) (quietVerticalRead (assignment i.succ))) (x.val,1) := by
    rw [quietBandConfig,interleavedRow_local_step rule _ _ _ _ (by decide),lo,hi]
    rfl
  simp only [rows] at same
  simp only [same]

/-- With both boundary parents specified, a typed trace is equivalent to a
    finite planar witness with exactly those boundary rows. -/
theorem quietVerticalTrace_iff_planar {width : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife)
    (word : List (QuietVerticalLabel width)) (start finish : QuietVerticalParent width) :
    (quietVerticalQuiet start = true ∧
      relationTrace (fun l a b => quietVerticalEdge l a b = true) word start finish) ↔
    ∃ assignment : Fin (word.length+1) → QuietVerticalParent width,
      assignment 0 = start ∧ assignment ⟨word.length,by omega⟩ = finish ∧
      QuietVerticalCrop rule word (quietVerticalRead ∘ assignment) := by
  constructor
  · rintro ⟨quiet,path⟩
    have finalQuiet := quietVerticalTrace_end word start finish quiet path
    obtain ⟨state,source,target,edges⟩ := (relationTrace_indexed _ word start finish).mp path
    let assignment (i : Fin (word.length+1)) := state i.val
    refine ⟨assignment,source,target,?_⟩
    constructor
    · intro i
      apply (quietVerticalQuiet_iff (assignment i)).mp
      by_cases inside : i.val < word.length
      · exact (quietVerticalEdge_quiet (edges ⟨i.val,inside⟩)).1
      · have last : i.val = word.length := by have := i.isLt; omega
        dsimp only [assignment]
        rw [last,target]
        exact finalQuiet
    · intro i x
      exact ((quietVerticalAssignedEdge rule supported assignment i word[i.val]).mp (edges i)).2.2 x
  · rintro ⟨assignment,source,target,quiet,observed⟩
    let state (i : Nat) : QuietVerticalParent width :=
      if h : i < word.length+1 then assignment ⟨i,h⟩ else start
    have clean (i : Fin (word.length+1)) : quietVerticalQuiet (assignment i) = true :=
      (quietVerticalQuiet_iff _).mpr (quiet i)
    have startQuiet : quietVerticalQuiet start = true := source ▸ clean 0
    refine ⟨startQuiet,(relationTrace_indexed _ word start finish).mpr ⟨state,?_,?_,?_⟩⟩
    · simpa only [state,dif_pos (by omega : 0 < word.length+1)] using source
    · simpa only [state,dif_pos (by omega : word.length < word.length+1)] using target
    · intro i
      have valid := i.isLt
      simp only [state,dif_pos (by omega : i.val < word.length+1),dif_pos (by omega : i.val+1 < word.length+1)]
      exact (quietVerticalAssignedEdge rule supported assignment i word[i.val]).mpr
        ⟨clean i.castSucc,clean i.succ,observed i⟩

theorem quietVerticalFrom_iff_planar {width : Nat} (rule : Rule)
    (supported : rule = life ∨ rule = highLife)
    (word : List (QuietVerticalLabel width)) (start : QuietVerticalParent width) :
    QuietVerticalFrom start word ↔
      ∃ assignment : Fin (word.length+1) → QuietVerticalParent width, assignment 0 = start ∧
        QuietVerticalCrop rule word (quietVerticalRead ∘ assignment) := by
  constructor
  · rintro ⟨quiet,finish,path⟩
    obtain ⟨assignment,begin,_,crop⟩ :=
      (quietVerticalTrace_iff_planar rule supported word start finish).mp ⟨quiet,path⟩
    exact ⟨assignment,begin,crop⟩
  · rintro ⟨assignment,begin,crop⟩
    let finish := assignment ⟨word.length,by omega⟩
    have realized := (quietVerticalTrace_iff_planar rule supported word start finish).mpr
      ⟨assignment,begin,rfl,crop⟩
    exact ⟨realized.1,finish,realized.2⟩

end CVLab

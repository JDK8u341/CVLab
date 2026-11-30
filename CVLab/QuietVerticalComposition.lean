import CVLab.QuietVerticalCrop

namespace CVLab

theorem quietVerticalTrace_end {width : Nat}
    (labels : List (QuietVerticalLabel width)) (start finish : QuietVerticalParent width)
    (startQuiet : quietVerticalQuiet start = true)
    (path : relationTrace (fun label a b => quietVerticalEdge label a b = true) labels start finish) :
    quietVerticalQuiet finish = true := by
  induction labels generalizing start with
  | nil =>
    change start = finish at path
    rwa [← path]
  | cons label rest ih =>
    obtain ⟨middle,edge,tail⟩ := path
    exact ih middle (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp edge).1).2 tail

theorem quietVerticalAccepts_prefix {width : Nat} (left right : List (QuietVerticalLabel width))
    (accepted : QuietVerticalAccepts (left ++ right)) : QuietVerticalAccepts left := by
  obtain ⟨start,finish,clean,_,path⟩ := accepted
  obtain ⟨middle,first,_⟩ := (relationTrace_append _ left right start finish).mp path
  exact ⟨start,middle,clean,quietVerticalTrace_end left start middle clean first,first⟩

theorem quietVerticalAccepts_suffix {width : Nat} (left right : List (QuietVerticalLabel width))
    (accepted : QuietVerticalAccepts (left ++ right)) : QuietVerticalAccepts right := by
  obtain ⟨start,finish,clean,done,path⟩ := accepted
  obtain ⟨middle,first,second⟩ := (relationTrace_append _ left right start finish).mp path
  exact ⟨middle,finish,quietVerticalTrace_end left start middle clean first,done,second⟩

def quietVerticalOutput {width : Nat} (lower upper : QuietVerticalParent width) : QuietVerticalLabel width :=
  ⟨tabulate (fun j : Fin width => quietVerticalCount lower upper j.val == 3),packBits_bound _ _⟩

private theorem quietVerticalOutput_edge {width : Nat} (lower upper : QuietVerticalParent width)
    (lo : quietVerticalQuiet lower = true) (hi : quietVerticalQuiet upper = true) :
    quietVerticalEdge (quietVerticalOutput lower upper) lower upper = true := by
  simp only [quietVerticalEdge,lo,hi,Bool.true_and,List.all_eq_true]
  intro j _
  apply beq_iff_eq.mpr
  exact (congrFun (tabulate_observation
    (fun k : Fin width => quietVerticalCount lower upper k.val == 3)) j).symm

/-- One unconstrained shared row joins any two realizable blocks. Its output
    is whatever the supplied pair of quiet boundary rows produces. -/
theorem quietVerticalAccepts_with_free_row {width : Nat} (left right : List (QuietVerticalLabel width))
    (first : QuietVerticalAccepts left) (second : QuietVerticalAccepts right) :
    ∃ label, QuietVerticalAccepts (left ++ label :: right) := by
  obtain ⟨start,bottom,a,b,lower⟩ := first
  obtain ⟨top,finish,c,d,upper⟩ := second
  let free := quietVerticalOutput bottom top
  refine ⟨free,start,finish,a,d,(relationTrace_append _ left (free::right) start finish).mpr ?_⟩
  exact ⟨bottom,lower,top,quietVerticalOutput_edge bottom top b c,upper⟩

/-- If both one-row boundary deletions are realizable, every strict subset
    of the rows is realizable in the original geometry with omitted rows free. -/
theorem quietVerticalAccepts_omit_any {width : Nat}
    (left right : List (QuietVerticalLabel width)) (omitted : QuietVerticalLabel width)
    (front : QuietVerticalAccepts (left ++ omitted :: right).dropLast)
    (back : QuietVerticalAccepts (left ++ omitted :: right).tail) :
    ∃ label, QuietVerticalAccepts (left ++ label :: right) := by
  rw [List.dropLast_append_cons] at front
  apply quietVerticalAccepts_with_free_row left right
  · exact quietVerticalAccepts_prefix _ _ front
  · cases left with
    | nil => exact back
    | cons first rest =>
      change QuietVerticalAccepts (rest ++ omitted :: right) at back
      exact quietVerticalAccepts_suffix (rest ++ [omitted]) right (by simpa only [List.append_assoc] using back)

end CVLab

import CVLab.StencilReachability
import CVLab.StencilVerticalPeriods

namespace CVLab.StencilCompletion

theorem RowFragment.fill_length {high : Bool} {entry exit : RowSeam} {word : List Row3}
    (fr : RowFragment high entry exit word) : fr.fill.length = word.length := by
  have len := playRows_length high entry fr.fill
  rw [fr.checked] at len
  exact len.symm

private theorem emptyFragment_exit {high : Bool} {entry exit : RowSeam}
    (fr : RowFragment high entry exit []) : entry = exit := by
  have empty := List.length_eq_zero_iff.mp fr.fill_length
  have checked := fr.checked
  rw [empty,playRows] at checked
  exact congrArg Prod.snd checked

private def firstFragment (high : Bool) (a b c : Row5) (want : Row3)
    (reads : middleRow high a b c = want) : RowFragment high (a,b) (b,c) [want] :=
  ⟨[c],by simp only [playRows,reads]⟩

theorem RowFragment.uncons {high : Bool} {entry exit : RowSeam} {want : Row3} {word : List Row3}
    (fr : RowFragment high entry exit (want::word)) :
    ∃ (c : Row5) (tail : RowFragment high (entry.2,c) exit word),
      middleRow high entry.1 entry.2 c = want ∧ fr.fill = c::tail.fill := by
  obtain ⟨a,b⟩ := entry
  have checked := fr.checked
  cases rows : fr.fill with
  | nil => simp [rows,playRows] at checked
  | cons c rest =>
    rw [rows,playRows] at checked
    have eq := congrArg Prod.fst checked
    obtain ⟨one,more⟩ := List.cons.inj eq
    have finish : (playRows high (b,c) rest).2 = exit := congrArg Prod.snd checked
    exact ⟨c,⟨rest,Prod.ext more finish⟩,one,rfl⟩

/-- Split a certificate at an output-word boundary. The input filling splits
    at the same offset and the intermediate seam is the one from the replay. -/
theorem RowFragment.cut {high : Bool} {entry exit : RowSeam} {first second : List Row3}
    (fr : RowFragment high entry exit (first++second)) :
    ∃ (seam : RowSeam) (left : RowFragment high entry seam first)
      (right : RowFragment high seam exit second), fr.fill = left.fill ++ right.fill := by
  let left := fr.fill.take first.length
  let right := fr.fill.drop first.length
  let leftPlay := playRows high entry left
  let rightPlay := playRows high leftPlay.2 right
  have split : fr.fill = left++right := (List.take_append_drop ..).symm
  have pieces := (playRows_append high entry left right).symm.trans ((congrArg (playRows high entry) split).symm.trans fr.checked)
  change (leftPlay.1 ++ rightPlay.1,rightPlay.2) = (first++second,exit) at pieces
  have shorter : first.length ≤ fr.fill.length := by rw [fr.fill_length,List.length_append]; omega
  have len : leftPlay.1.length = first.length := by
    simp [leftPlay,left,playRows_length,Nat.min_eq_left shorter]
  have outputs := List.append_inj (congrArg Prod.fst pieces) len
  have finish : rightPlay.2 = exit := congrArg Prod.snd pieces
  exact ⟨leftPlay.2,⟨left,Prod.ext outputs.1 rfl⟩,⟨right,Prod.ext outputs.2 finish⟩,split⟩

def scanForward (edges : Row3 → EdgeTable) : SeamSet → List Row3 → SeamSet
  | start, [] => start
  | start, want::rest => scanForward edges (forwardRows (edges want) start) rest

def scanBackward (edges : Row3 → EdgeTable) (finish : SeamSet) : List Row3 → SeamSet
  | [] => finish
  | want::rest => backwardRows (edges want) (scanBackward edges finish rest)

def ValidEdgeTables (high : Bool) (edges : Row3 → EdgeTable) : Prop :=
  ∀ want a b c, edgeHas (edges want) a b c = (middleRow high a b c == want)

theorem scanForward_path (high : Bool) (edges : Row3 → EdgeTable) (valid : ValidEdgeTables high edges)
    (start : SeamSet) (word : List Row3) (exit : RowSeam) :
    seamHas (scanForward edges start word) exit = true ↔
      ∃ entry, seamHas start entry = true ∧ Nonempty (RowFragment high entry exit word) := by
  induction word generalizing start with
  | nil =>
    constructor
    · intro bit
      exact ⟨exit,bit,⟨⟨[],rfl⟩⟩⟩
    · rintro ⟨entry,bit,⟨fr⟩⟩
      simpa only [scanForward,emptyFragment_exit fr] using bit
  | cons want tail ih =>
    rw [scanForward,ih]
    constructor
    · rintro ⟨⟨b,c⟩,seen,⟨fr⟩⟩
      obtain ⟨a,old,reads⟩ := (forwardRows_has _ _ _ _).mp seen
      rw [valid,beq_iff_eq] at reads
      exact ⟨(a,b),old,⟨(firstFragment high a b c want reads).attach fr⟩⟩
    · rintro ⟨⟨a,b⟩,old,⟨fr⟩⟩
      obtain ⟨c,after,reads,_⟩ := fr.uncons
      refine ⟨(b,c),(forwardRows_has _ _ _ _).mpr ⟨a,old,?_⟩,⟨after⟩⟩
      rw [valid,beq_iff_eq]
      exact reads

theorem scanBackward_path (high : Bool) (edges : Row3 → EdgeTable) (valid : ValidEdgeTables high edges)
    (finish : SeamSet) (word : List Row3) (entry : RowSeam) :
    seamHas (scanBackward edges finish word) entry = true ↔
      ∃ exit, seamHas finish exit = true ∧ Nonempty (RowFragment high entry exit word) := by
  induction word generalizing entry with
  | nil =>
    constructor
    · intro bit
      exact ⟨entry,bit,⟨⟨[],rfl⟩⟩⟩
    · rintro ⟨exit,bit,⟨fr⟩⟩
      simpa only [scanBackward,← emptyFragment_exit fr] using bit
  | cons want tail ih =>
    rcases entry with ⟨a,b⟩
    rw [scanBackward,backwardRows_has]
    simp only [ih]
    constructor
    · rintro ⟨c,reads,exit,bit,⟨fr⟩⟩
      rw [valid want a b c,beq_iff_eq] at reads
      exact ⟨exit,bit,⟨(firstFragment high a b c want reads).attach fr⟩⟩
    · rintro ⟨exit,bit,⟨fr⟩⟩
      obtain ⟨c,after,reads,_⟩ := fr.uncons
      refine ⟨c,?_,exit,bit,⟨after⟩⟩
      rw [valid want a b c,beq_iff_eq]
      exact reads

theorem scanForward_append (edges : Row3 → EdgeTable) (start : SeamSet) (first second : List Row3) :
    scanForward edges start (first++second) = scanForward edges (scanForward edges start first) second := by
  induction first generalizing start with
  | nil => rfl
  | cons want rest ih => simp only [List.cons_append,scanForward,ih]

theorem scanBackward_append (edges : Row3 → EdgeTable) (finish : SeamSet) (first second : List Row3) :
    scanBackward edges finish (first++second) = scanBackward edges (scanBackward edges finish second) first := by
  induction first with
  | nil => rfl
  | cons want rest ih => simp only [List.cons_append,scanBackward,ih]

end CVLab.StencilCompletion

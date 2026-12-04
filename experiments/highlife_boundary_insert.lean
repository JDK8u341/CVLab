import CVLab.HighLifeBoundaryInsert

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.HighLifeRowBlocks.Clause.WitnessWindow
open CVLab.HighLifeRowBlocks.Clause.BoundaryInsertion

private def bits {k : Nat} (mask : Nat) (i : Fin k) : Bool := mask.testBit i.val

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1,.arrow 0 2,.arrow 1 0,.arrow 1 2,.arrow 2 0,.arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    fun (edge,i) => if mask.testBit i then some edge else none

private def inserts : List (Clause (Fin 3)) :=
  .reject :: ((List.finRange 3).flatMap fun u => [.pin u false,.pin u true] ++
    (List.finRange 3).map (.arrow u))

private def agreesCold (s t : Summary 3) : Bool :=
  s.consistent == t.consistent &&
  (List.finRange 3).all (fun i => s.positive.get i == t.positive.get i &&
    s.negative.get i == t.negative.get i &&
    (List.finRange 3).all (fun j => s.reaches i j == t.reaches i j)) &&
  (List.range 8).all (fun population => s.check (bits population) == t.check (bits population))

private def checkSmall : IO Unit := do
  let pins : List (List (Clause (Fin 3))) :=
    [[],[.pin 0 true],[.pin 2 false],[.pin 0 true,.pin 2 false],[.reject]]
  let batches : List (List (Clause (Fin 3))) :=
    [[],[.arrow 0 1,.arrow 1 2,.arrow 2 0],[.pin 0 true,.arrow 0 2,.pin 2 false],
      [.pin 1 false,.pin 1 false,.reject],[.arrow 2 1,.pin 1 true,.arrow 1 2],[.reject,.arrow 0 2,.pin 2 true]]
  let mut singles := 0
  let mut multi := 0
  for mask in List.range 64 do
    for seed in pins do
      let clauses := graph mask ++ seed
      let old := summarize clauses id
      let closed := summarize_closed clauses id
      for edit in inserts do
        let localEdit := insert old closed edit
        let cold := summarize (clauses++[edit]) id
        let reference := BoundaryChanges.detect old cold
        let rowChanges := ((List.finRange 3).filter fun i =>
          (List.finRange 3).any (fun j => old.reaches i j != cold.reaches i j)).length
        unless agreesCold localEdit.next cold && rowsWritten old edit == rowChanges &&
            localEdit.changes.changed.toArray == reference.changed.toArray do
          throw (IO.userError s!"single insertion failed its closure or exact mask reference at graph {mask}")
        singles := singles+1
      for edits in batches do
        let localBatch := insertBatch old closed edits
        let cold := summarize (clauses++edits) id
        let reference := BoundaryChanges.detect old cold
        unless agreesCold localBatch.next cold && localBatch.changes.changed.toArray == reference.changed.toArray &&
            localBatch.rowWrites ≤ 3*edits.length do
          throw (IO.userError s!"batch insertion failed its closure or exact mask reference at graph {mask}")
        multi := multi+1
  IO.println s!"{singles} insertions and {multi} batches matched cold closure, pin propagation, boundary values, and exact change masks."

private def starPaths (n : Nat) (i j : Fin (2*(n+1))) : Bool :=
  (i == j) || (decide (i.val ≤ n) && decide (j.val = n)) ||
    (decide (i.val = n+1) && decide (n+1 ≤ j.val))

private def splitStars (n : Nat) : Summary (2*(n+1)) :=
  ⟨false,Vector.replicate _ false,Vector.replicate _ false,Vector.ofFn fun i => Vector.ofFn (starPaths n i)⟩

private theorem starPaths_true (n : Nat) (i j : Fin (2*(n+1))) :
    (splitStars n).reaches i j = true ↔
      i = j ∨ (i.val ≤ n ∧ j.val = n) ∨ (i.val = n+1 ∧ n+1 ≤ j.val) := by
  change ((Vector.ofFn fun a => Vector.ofFn (starPaths n a)).get i).get j = true ↔ _
  simp [Vector.get,starPaths,Bool.or_eq_true_iff,Bool.and_eq_true_iff,or_assoc]

private theorem splitStars_closed (n : Nat) : (splitStars n).Closed := by
  refine ⟨fun i => (starPaths_true n i i).mpr (.inl rfl),?_,?_,?_⟩
  · intro i j k first second
    apply (starPaths_true n i k).mpr
    rcases (starPaths_true n i j).mp first with rfl | ⟨left,center⟩ | ⟨right,after⟩
    · exact (starPaths_true n i k).mp second
    · rcases (starPaths_true n j k).mp second with rfl | ⟨_,endAt⟩ | ⟨bad,_⟩
      · exact .inr (.inl ⟨left,center⟩)
      · exact .inr (.inl ⟨left,endAt⟩)
      · omega
    · rcases (starPaths_true n j k).mp second with rfl | ⟨bad,_⟩ | ⟨_,endAt⟩
      · exact .inr (.inr ⟨right,after⟩)
      · omega
      · exact .inr (.inr ⟨right,endAt⟩)
  · intro i j bad _
    simp [splitStars,Vector.get] at bad
  · intro i j bad _
    simp [splitStars,Vector.get] at bad

private theorem splitStars_bridge_rectangle (n : Nat) (i j : Fin (2*(n+1))) :
    let src : Fin (2*(n+1)) := ⟨n,by omega⟩
    let dst : Fin (2*(n+1)) := ⟨n+1,by omega⟩
    (splitStars n).reaches i j ≠ (arrow (splitStars n) src dst).reaches i j ↔ i.val ≤ n ∧ n+1 ≤ j.val := by
  intro src dst
  have fromLeft : (splitStars n).reaches i src = true ↔ i.val ≤ n := by
    rw [starPaths_true]
    refine ⟨?_,fun inLeft => .inr (.inl ⟨inLeft,rfl⟩)⟩
    rintro (same | ⟨before,_⟩ | ⟨_,after⟩)
    · have index := congrArg Fin.val same
      exact Nat.le_of_eq index
    · exact before
    · change n+1 ≤ n at after
      omega
  have toRight : (splitStars n).reaches dst j = true ↔ n+1 ≤ j.val := by
    rw [starPaths_true]
    refine ⟨?_,fun inRight => .inr (.inr ⟨rfl,inRight⟩)⟩
    rintro (same | ⟨before,_⟩ | ⟨_,after⟩)
    · have index := congrArg Fin.val same
      exact Nat.le_of_eq index
    · change n+1 ≤ n at before
      omega
    · exact after
  rw [arrow_entry_changed (splitStars n) (splitStars_closed n),fromLeft,toRight]
  refine ⟨And.right,fun ⟨inLeft,inRight⟩ => ⟨?_,inLeft,inRight⟩⟩
  apply Bool.eq_false_iff.mpr
  intro linked
  rcases (starPaths_true n i j).mp linked with same | ⟨_,final⟩ | ⟨initial,_⟩
  · have index := congrArg Fin.val same
    omega
  · omega
  · omega

private def checkRectangle : IO Unit := do
  let initial := splitStars 255
  let bridge : Clause (Fin 512) := .arrow 255 256
  let edit := insert initial (splitStars_closed 255) bridge
  let maskSize := (edit.changes.changed.toArray.filter id).size
  let changedBits := ((List.finRange 512).map fun i =>
    ((List.finRange 512).filter fun j => initial.reaches i j != edit.next.reaches i j).length).sum
  let exposed : Fin 3 → Fin 512 := fun i => if i.val = 1 then 511 else 0
  let projected := projectChanges edit.changes exposed
  unless rowsWritten initial bridge == 256 && maskSize == 256 && changedBits == 65536 &&
      projected.changed.toArray == #[true,false,true] &&
      rowsWritten edit.next bridge == 0 && edit.next.reaches 0 511 && !edit.next.reaches 511 0 do
    throw (IO.userError "the bridge rectangle or redundant-edge work count was wrong")
  IO.println "A bridge on a 512-port summary rebuilt 256 rows, changing 65,536 reachability bits. Inserting the bridge again rebuilt zero rows."

private def pairedArrows : List (Clause (Fin 10)) :=
  (List.finRange 8).map fun i => .arrow ⟨i.val+1,by omega⟩ 0

private def pairedRows : List (Row 10) :=
  (List.finRange 8).map fun i => (false,[0,⟨i.val+1,by omega⟩])

private def checkBranches : IO Unit := do
  let some basis := Program.ofRows pairedRows | throw (IO.userError "missing test index")
  let parent := summarize pairedArrows id
  let parentClosed := summarize_closed pairedArrows id
  let left := insertBatch parent parentClosed [.pin 9 false]
  let right := insertBatch parent parentClosed [.pin 9 true,.pin 8 false]
  let q := Quotient.prepare basis left.next left.closed
  let some unit := q.indexRows pairedRows | throw (IO.userError "missing compiled equivalence classes")
  let indexed := unit.repeatPow2 128
  let width := indexed.source.width
  let mask := left.changes.reverse.compose right.changes
  let warm := q.retargetAffected left.closed right.closed mask
  let cold := q.retargetAffected left.closed right.closed (BoundaryChanges.detect left.next right.next)
  if checked : warm.1.isSome = true then
    have compatible := (q.retargetAffected_isSome left.closed right.closed mask).mp checked
    let a : Fin 10 → Bool := bits 512
    let b : Fin 10 → Bool := bits 515
    if accepted : right.next.check a = true ∧ right.next.check b = true then
      let goodA := (right.next.check_exact a).mp accepted.1
      let goodB := (right.next.check_exact b).mp accepted.2
      unless warm.2 == 1 && cold.2 == 1 && cold.1.isSome && right.rowWrites == 0 &&
          left.next.check (bits 0) && !right.next.check (bits 0) && !left.next.check a &&
          indexed.firstDifference compatible goodA goodB (width-3) width == some (width-3) do
        throw (IO.userError "the composed sibling mask or indexed query changed its meaning")
      IO.println "Pin edits on incomparable sibling boundaries reused the existing matrix rows and selected one of eight cached substitutions. The remote first difference matched on 8*2^128 outputs."
    else throw (IO.userError "the new legal boundary values were rejected")
  else throw (IO.userError "valid cached equalities did not survive the sibling edit")

def main : IO Unit := do
  checkSmall
  checkRectangle
  checkBranches

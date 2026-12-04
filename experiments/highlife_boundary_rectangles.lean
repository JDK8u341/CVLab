import CVLab.HighLifeBoundaryRectangles

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
open CVLab.HighLifeRowBlocks.Clause.BoundaryInsertion (insertBatch)

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1,.arrow 0 2,.arrow 1 0,.arrow 1 2,.arrow 2 0,.arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    fun (edge,i) => if mask.testBit i then some edge else none

private def agreePorts (compact : ClosedView 3) (dense : Summary 3) : Bool :=
  (List.finRange 3).all (fun i => compact.positive i == dense.positive.get i &&
    compact.negative i == dense.negative.get i &&
    (List.finRange 3).all (fun j => compact.reaches i j == dense.reaches i j))

private def checkSmall : IO Unit := do
  let pins : List (List (Clause (Fin 3))) :=
    [[],[.pin 0 true],[.pin 2 false],[.pin 0 true,.pin 2 false],[.reject]]
  let batches : List (List (Edge 3)) :=
    [[],[(0,1)],[(0,1),(1,2)],[(0,1),(1,2),(2,0)],
      [(2,1),(2,1),(1,2)],[(0,0),(2,1),(0,2),(0,1)]]
  let mut count := 0
  for mask in List.range 64 do
    for seed in pins do
      let clauses := graph mask ++ seed
      let s := summarize clauses id
      let closed := summarize_closed clauses id
      let base := ClosedView.ofSummary s closed
      for edges in batches do
        let compact := compile base edges
        let reference := insertBatch s closed (arrowClauses edges)
        let dense := reference.next
        let cold := summarize (clauses ++ arrowClauses edges) id
        let front := compile base (edges.take 2)
        let nested := compile front.view (edges.drop 2)
        let materialized := compact.view.materialize
        let values (mask : Nat) (i : Fin 3) := mask.testBit i.val
        let accepted := (List.range 8).filter (fun population => cold.check (values population))
        let assignmentsAgree := (List.range 8).all fun mask =>
          materialized.check (values mask) == cold.check (values mask)
        let solverAgrees := match compact.choose s.consistent with
          | none => accepted.isEmpty
          | some least => cold.check least && (List.finRange 3).all fun i =>
            least i == accepted.all (fun population => values population i)
        unless agreePorts compact.view dense && agreePorts compact.view cold && agreePorts nested.view dense &&
            compact.view.conflict == dense.conflict && nested.view.conflict == dense.conflict &&
            materialized.consistent == cold.consistent && assignmentsAgree && solverAgrees do
          throw (IO.userError s!"boundary mismatch at graph {mask}, inserted arrows {repr edges}")
        for i in List.finRange 3 do
          let changed := (List.finRange 3).any (fun j => s.reaches i j != dense.reaches i j)
          let row := compact.prepareRow i
          let rowAgrees := (List.finRange 3).all (fun j => row.read j == dense.reaches i j)
          unless rowAgrees && compact.pathRowChanged i == changed &&
              compact.portChanged i == reference.changes.changed.get i do
            throw (IO.userError s!"incorrect change predicate at graph {mask}, port {i}")
        count := count + 1
  IO.println s!"{count} batches matched dense insertion and cold closure, including nested compilation, exact masks and least witnesses."

private def starPaths (n : Nat) (i j : Fin (2*(n+1))) : Bool :=
  (i == j) || (decide (i.val ≤ n) && decide (j.val = n)) ||
    (decide (i.val = n+1) && decide (n+1 ≤ j.val))

private theorem starPaths_true (n : Nat) (i j : Fin (2*(n+1))) :
    starPaths n i j = true ↔ i = j ∨ (i.val ≤ n ∧ j.val = n) ∨ (i.val = n+1 ∧ n+1 ≤ j.val) := by
  simp [starPaths,Bool.or_eq_true_iff,Bool.and_eq_true_iff,or_assoc]

private def splitStars (n : Nat) : ClosedView (2*(n+1)) where
  conflict := false
  positive := fun _ => false
  negative := fun _ => false
  reaches := starPaths n
  refl i := (starPaths_true n i i).mpr (.inl rfl)
  trans := by
    intro i j k first second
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
  propagateOn := by intro _ _ impossible _; contradiction
  propagateOff := by intro _ _ impossible _; contradiction

private def bridge (n : Nat) : Edge (2*(n+1)) := (⟨n,by omega⟩,⟨n+1,by omega⟩)

private theorem star_bridge_rectangle (n : Nat) (i j : Fin (2*(n+1))) :
    (splitStars n).reaches i j ≠ (compile (splitStars n) [bridge n]).reaches i j ↔
      i.val ≤ n ∧ n+1 ≤ j.val := by
  change starPaths n i j ≠ (compile (splitStars n) [bridge n]).reaches i j ↔ _
  have fromLeft : (splitStars n).reaches i (bridge n).1 = true ↔ i.val ≤ n := by
    change starPaths n i (bridge n).1 = true ↔ _
    rw [starPaths_true]
    refine ⟨?_,fun inLeft => .inr (.inl ⟨inLeft,rfl⟩)⟩
    rintro (same | ⟨before,_⟩ | ⟨_,after⟩)
    · exact Nat.le_of_eq (congrArg Fin.val same)
    · exact before
    · change n+1 ≤ n at after
      omega
  have toRight : (splitStars n).reaches (bridge n).2 j = true ↔ n+1 ≤ j.val := by
    change starPaths n (bridge n).2 j = true ↔ _
    rw [starPaths_true]
    refine ⟨?_,fun inRight => .inr (.inr ⟨rfl,inRight⟩)⟩
    rintro (same | ⟨before,_⟩ | ⟨_,after⟩)
    · exact Nat.le_of_eq (congrArg Fin.val same)
    · change n+1 ≤ n at before
      omega
    · exact after
  have after : (compile (splitStars n) [bridge n]).reaches i j = true ↔
      starPaths n i j = true ∨ (i.val ≤ n ∧ n+1 ≤ j.val) := by
    exact (compile_single_reaches _ (bridge n).1 (bridge n).2 i j).trans
      (or_congr Iff.rfl (and_congr fromLeft toRight))
  have disjoint (cross : i.val ≤ n ∧ n+1 ≤ j.val) : starPaths n i j = false := by
    apply Bool.eq_false_iff.mpr
    intro linked
    rcases (starPaths_true n i j).mp linked with same | ⟨_,finish⟩ | ⟨start,_⟩
    · have index := congrArg Fin.val same
      omega
    · omega
    · omega
  constructor
  · intro changed
    cases old : starPaths n i j
    · have updated : (compile (splitStars n) [bridge n]).reaches i j = true := by
        cases new : (compile (splitStars n) [bridge n]).reaches i j
        · exact (changed (old.trans new.symm)).elim
        · rfl
      exact ((after.mp updated).resolve_left (by simp [old]))
    · exact (changed (old.trans (after.mpr (.inl old)).symm)).elim
  · intro cross
    rw [disjoint cross,after.mpr (.inr cross)]
    decide

private def checkWide : IO Unit := do
  let half := 2^128
  let n := half - 1
  let base := splitStars n
  let compact := compile base [bridge n]
  let points : List (Fin (2*(n+1))) :=
    [⟨0,by decide⟩,⟨1,by decide⟩,⟨half/2,by decide⟩,(bridge n).1,
      (bridge n).2,⟨half+1,by decide⟩,⟨half+half/2,by decide⟩,⟨2*half-1,by decide⟩]
  let some least := compact.choose true | throw (IO.userError "unconstrained star closure must have a witness")
  for i in points do
    let left := i.val < half
    let row := compact.prepareRow i
    unless compact.pathRowChanged i == left && compact.portChanged i == left &&
        !least i && !compact.negative i do
      throw (IO.userError s!"incorrect half or fixed value at port {i}")
    for j in points do
      let changed := base.reaches i j != compact.reaches i j
      unless changed == (left && half ≤ j.val) && row.read j == compact.reaches i j do
        throw (IO.userError s!"incorrect rectangle entry at ({i},{j})")
  IO.println s!"One arrow represents a {half} by {half} rectangle. All 64 sampled paths and eight row predicates matched."

def main : IO Unit := do
  checkSmall
  checkWide

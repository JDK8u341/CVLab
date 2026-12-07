import CVLab.HighLifeCompactWitnessCache
import CVLab.HighLifeBoundaryIntervalTree
import CVLab.HighLifeBoundarySlidingGroups
import CVLab.HighLifeBoundaryWindowForecast
import CVLab.HighLifeBoundaryOfferErasure
import CVLab.HighLifeDeferredClosure
import CVLab.HighLifeBridgeEndpoints

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.HighLifeRowBlocks.Clause.BoundaryRectangles
open CVLab.HighLifeRowBlocks.Clause.BoundaryInsertion (insertBatch)
open CVLab.HighLifeRowBlocks.Clause.WitnessWindow (Row Quotient BoundaryChanges)
open CVLab.FiniteReachability (View SupportAppend)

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
          let cached := front.prepareRowMemo i (SourceMemo.empty (base.reaches i))
          let reused := compact.prepareRowMemo i cached.next
          let coldRow := compact.prepareRowMemo i (SourceMemo.empty (base.reaches i))
          let newKeys := ((edges.map Prod.fst).eraseDups.filter (fun j => !cached.next.contains j)).length
          let rowAgrees := (List.finRange 3).all (fun j => row.read j == dense.reaches i j)
          let reusedAgrees := (List.finRange 3).all fun j => reused.row.read j == dense.reaches i j
          unless rowAgrees && reusedAgrees && reused.reads == newKeys &&
              coldRow.reads == (edges.map Prod.fst).eraseDups.length && compact.pathRowChanged i == changed &&
              compact.portChanged i == reference.changes.changed.get i do
            throw (IO.userError s!"incorrect change predicate at graph {mask}, port {i}")
        count := count + 1
  IO.println s!"{count} batches matched dense insertion and cold closure, including nested compilation, exact masks and least witnesses."

private def checkPush : IO Unit := do
  let edits : List (List (Edge 3)) :=
    [[],[(0,1)],[(0,1),(1,2)],[(2,1),(2,1),(1,2)],[(1,0),(0,0),(1,2),(2,0)]]
  let pins : List (List (Clause (Fin 3))) := [[],[.pin 0 true,.pin 2 false],[.reject]]
  let mut cases := 0
  for mask in List.range 64 do
    for seed in pins do
      let clauses := graph mask ++ seed
      let base := ClosedView.ofSummary (summarize clauses id) (summarize_closed clauses id)
      for edges in edits do
        let old := compile base edges
        for src in List.finRange 3 do
          for dst in List.finRange 3 do
            let edge := (src,dst)
            let warm := old.push edge
            let symbolic := old.pushView edge
            let fresh := compile base (edges ++ [edge])
            let ordinal (i : Fin (edges.length+1)) : Fin (edges ++ [edge]).length := i.cast (by simp)
            let positions := List.finRange (edges.length+1)
            let linksMatch := positions.all fun i =>
              warm.edges.get i == fresh.edges.get (ordinal i) &&
                positions.all (fun j =>
                  let probe := symbolic.linkProbe i j
                  warm.link i j == fresh.link (ordinal i) (ordinal j) &&
                  symbolic.link i j == warm.link i j &&
                  probe.1 == warm.link i j && probe.2 ≤ 2)
            unless linksMatch && agreePorts warm.view fresh.view.materialize &&
                agreePorts symbolic.view fresh.view.materialize &&
                warm.view.conflict == fresh.view.conflict && warm.noNewConflict == fresh.noNewConflict &&
                warm.edges.get (Fin.last edges.length) == edge do
              throw (IO.userError s!"append disagreed with fresh closure at graph {mask} and edge {repr edge}")
            cases := cases+1
  IO.println s!"{cases} single appends matched fresh endpoint closures, all ordinals, fixed values and port paths."

private def checkSiblingCaches : IO Unit := do
  let rows : List (Row 3) := [(false,[0]),(false,[1]),(false,[2]),(false,[0,1]),(false,[0,2]),(false,[1,2])]
  let some program := WitnessWindow.Program.ofRows rows | throw (IO.userError "missing witness program")
  let pins : List (List (Clause (Fin 3))) := [[],[.pin 0 true,.pin 2 false],[.reject]]
  let batches : List (List (Edge 3)) :=
    [[],[(0,1)],[(1,0)],[(0,1),(1,2)],[(2,1),(1,2)],[(1,0),(0,1),(2,0)]]
  let mut tested := 0
  let mut rejected := 0
  let mut narrower := 0
  let mut oldChecks := 0
  let mut newChecks := 0
  for mask in List.range 64 do
    for seed in pins do
      let initial := summarize (graph mask ++ seed) id
      let closed := summarize_closed (graph mask ++ seed) id
      let base := ClosedView.ofSummary initial closed
      let prior := initial.consistent
      have known : prior = true ↔ ∃ v, base.Accepts v := closed.consistent_exact
      for before in batches do
        let old := compile base before
        let oldDense := old.view.materialize
        let compact := old.prepareCache program prior known
        let dense := Quotient.prepare program oldDense old.view.materialize_closed
        let plan := compact.projection
        let priorSample := plan.sample (old.rowBoundary prior)
        let groupedSample := old.sampleProjection plan prior
        unless compact.entryCount == dense.entryCount do
          throw (IO.userError s!"different initial dictionary for graph {mask}")
        for after in batches do
          let next := compile base after
          let nextDense := next.view.materialize
          let warm := old.retargetSibling next rfl compact prior known
          let projected := priorSample.retarget (plan.sample (next.rowBoundary prior))
            (old.rowBoundary_exact prior known) (next.rowBoundary_exact prior known)
          let grouped := groupedSample.retarget (next.sampleProjection plan prior)
            (old.rowBoundary_exact prior known) (next.rowBoundary_exact prior known)
          let all := compact.retarget nextDense next.view.materialize_closed
          let masks := (BoundaryChanges.detect base.materialize oldDense).reverse.compose
            (BoundaryChanges.detect base.materialize nextDense)
          let reference := dense.retargetAffected old.view.materialize_closed next.view.materialize_closed masks
          unless warm.1.isSome == all.isSome && warm.1.isSome == reference.1.isSome &&
              warm.2 == reference.2 && warm.1.map (·.entryCount) == reference.1.map (·.entryCount) &&
              projected.1.isSome == all.isSome && projected.2 ≤ warm.2 &&
              projected.1.map (·.entryCount) == warm.1.map (·.entryCount) &&
              grouped.1.isSome == projected.1.isSome && grouped.2 == projected.2 do
            throw (IO.userError s!"sibling cache mismatch at graph {mask}, {repr before} to {repr after}")
          tested := tested + 1
          if projected.2 < warm.2 then narrower := narrower + 1
          oldChecks := oldChecks + warm.2
          newChecks := newChecks + projected.2
          if warm.1.isNone then rejected := rejected + 1
  unless rejected > 0 && narrower > 0 do
    throw (IO.userError "sibling cases did not cover stale rewrites and unrelated changes")
  IO.println s!"{tested} sibling cache checks matched both dense references, including {rejected} rejected stale dictionaries."
  IO.println s!"Projection reduced selections in {narrower} transfers, from {oldChecks} to {newChecks} total."

private def identityPorts (k : Nat) : ClosedView k where
  conflict := false
  positive := fun _ => false
  negative := fun _ => false
  reaches := (· == ·)
  refl := by simp
  trans := by
    intro a b c ab bc
    exact beq_iff_eq.mpr ((beq_iff_eq.mp ab).trans (beq_iff_eq.mp bc))
  propagateOn := by intro _ _ bad _; contradiction
  propagateOff := by intro _ _ bad _; contradiction

private abbrev fourPortIdentity := identityPorts 4

private theorem identity_classes (k : Nat) : (identityPorts k).PreservesClasses Fin.val := by
  intro i j reach
  exact congrArg Fin.val (beq_iff_eq.mp (show (i == j) = true from reach))

private def runDirectory {base : ClosedView k} {classify : Fin k → Nat} {m : Nat}
    (p : ClassDirectory base classify m) (stays : base.PreservesClasses classify) (edges : List (Edge k)) :
    Sigma (ClassDirectory base classify) × Nat :=
  edges.foldl (fun ((state,count) : Sigma (ClassDirectory base classify) × Nat) edge =>
    (⟨state.1+1,state.2.push stays edge⟩,count+state.2.baseReads edge)) (⟨m,p⟩,0)

private def formerBatch : List (Edge 4) := [(1,2),(0,3)]

private theorem append_changes_old_row_with_no_prefix_reads :
    let old := compile fourPortIdentity formerBatch
    let next := compile fourPortIdentity (formerBatch ++ [(0,1)])
    let first := old.prepareRowMemo 0 (SourceMemo.empty (fourPortIdentity.reaches 0))
    let second := next.prepareRowMemo 0 first.next
    first.row.read 2 = false ∧ second.reads = 0 ∧ second.row.read 2 = true := by
  dsimp only
  let old := compile fourPortIdentity formerBatch
  let next := compile fourPortIdentity (formerBatch ++ [(0,1)])
  let first := old.prepareRowMemo 0 (SourceMemo.empty (fourPortIdentity.reaches 0))
  let second := next.prepareRowMemo 0 first.next
  change first.row.read 2 = false ∧ second.reads = 0 ∧ second.row.read 2 = true
  let group : Fin 4 → Bool := fun i => i == 0 || i == 3
  let allowed : Fin 4 → Fin 4 → Bool := fun i j => !group i || group j
  have means (i j : Fin 4) : allowed i j = true ↔ (group i = true → group j = true) := by
    cases hi : group i <;> cases hj : group j <;> simp [allowed,hi,hj]
  refine ⟨(first.exact 2).trans (Bool.eq_false_iff.mpr ?_), second.noReads.mpr ?_, (second.exact 2).trans ?_⟩
  · intro path
    have seen : allowed 0 2 = true := old.least allowed
      (fun {a b c} ab bc => (means a c).mpr (fun high => (means b c).mp bc ((means a b).mp ab high)))
      (fun {a b} reach => (means a b).mpr fun on => (beq_iff_eq.mp reach) ▸ on)
      (fun i => by
        change Fin 2 at i
        have cases : i = 0 ∨ i = 1 := by
          have bound := i.isLt
          omega
        rcases cases with rfl | rfl <;> decide)
      path
    exact Bool.noConfusion seen
  · intro i
    change Fin 3 at i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by
      have bound := i.isLt
      omega
    apply (first.membership _).mpr
    apply Or.inr
    rcases cases with rfl | rfl | rfl
    · exact ⟨⟨0,by decide⟩,rfl⟩
    · exact ⟨⟨1,by decide⟩,rfl⟩
    · exact ⟨⟨1,by decide⟩,rfl⟩
  · exact next.trans (next.inserted ⟨2,by decide⟩) (next.inserted ⟨0,by decide⟩)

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

private def starClass (n : Nat) (i : Fin (2*(n+1))) : Nat := if i.val ≤ n then 0 else 1

private theorem star_classes (n : Nat) : (splitStars n).PreservesClasses (starClass n) := by
  intro i j hit
  rcases (starPaths_true n i j).mp hit with rfl | ⟨both,center⟩ | ⟨center,both⟩
  · rfl
  · simp [starClass,both,center]
  · have iOut : ¬ i.val ≤ n := by omega
    have jOut : ¬ j.val ≤ n := by omega
    simp [starClass,iOut,jOut]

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

private theorem splitStars_constant (n : Nat) (b : Bool) : (splitStars n).Accepts (fun _ => b) :=
  ⟨rfl,by intro _ impossible; contradiction,by intro _ impossible; contradiction,fun _ _ _ on => on⟩

private theorem constant_after_stars {n m : Nat} (p : Index (2*(n+1)) m) (same : p.base = splitStars n) (b : Bool) :
    p.view.Accepts (fun _ => b) :=
  (p.accepts (fun _ => b)).mpr ⟨same.symm ▸ splitStars_constant n b,fun _ on => on⟩

private def checkWideCache : IO Unit := do
  let half : Nat := 2^128
  let n := half - 1
  let base := splitStars n
  let center := (bridge n).1
  let dst := (bridge n).2
  let leaf (i : Fin 10) : Fin (2*(n+1)) := ⟨i.val+1,by have bound := i.isLt; omega⟩
  let rows : List (Row (2*(n+1))) :=
    (List.finRange 8).map fun i => (false,[center,leaf ⟨i.val,by omega⟩])
  let some program := WitnessWindow.Program.ofRows rows | throw (IO.userError "missing wide witness program")
  let old := compile base [(leaf 9,dst)]
  let next := compile base [(leaf 7,dst)]
  have known : true = true ↔ ∃ v, old.base.Accepts v :=
    ⟨fun _ => ⟨fun _ => false,splitStars_constant n false⟩,fun _ => rfl⟩
  let cached := old.prepareCache program true known
  let some unit := cached.indexRows rows | throw (IO.userError "missing wide indexed dictionary")
  let repeated := unit.repeatPow2 128
  let plan := cached.projection
  let width := repeated.source.width
  let warm := old.retargetSibling next rfl cached true known
  let projected := old.retargetProjected next plan true true known known
  if success : projected.1.isSome = true then
    have compatible := (old.retargetProjected_isSome next plan true true known known).mp success
    have zero := constant_after_stars next rfl false
    have one := constant_after_stars next rfl true
    let first := repeated.firstDifference compatible zero one (width-3) width
    let visits := repeated.differenceVisits compatible zero one (width-3) width
    unless cached.entryCount == 1 && warm.1.isSome && warm.2 == 1 && projected.2 == 0 &&
        plan.portCount == 9 && plan.pathCount == 32 && plan.sourceCount == 9 &&
        width == 8*2^128 && first == some (width-3) && visits == 132 do
      throw (IO.userError s!"unexpected wide results {warm.2}, {projected.2}, {plan.portCount}, {plan.pathCount}, {first}, {visits}")
    IO.println s!"Across 2^129 ports and 8*2^128 outputs, {plan.sourceCount} prepared rows supplied {plan.pathCount} paths per revision. Projection reduced rewrites from {warm.2} of 8 to {projected.2}. Remote first difference visited {visits} nodes."
  else
    throw (IO.userError "a valid wide dictionary was rejected")

private def checkForkPrefixes : IO Unit := do
  let half : Nat := 2^128
  let n := half-1
  let base := splitStars n
  let source := (bridge n).1
  let left (i : Fin 40) : Fin (2*(n+1)) := ⟨i.val,by have bound := i.isLt; omega⟩
  let right (i : Fin 40) : Fin (2*(n+1)) := ⟨half+i.val+1,by have bound := i.isLt; omega⟩
  let shared : List (Edge (2*(n+1))) :=
    (List.finRange 24).map fun i => (right ⟨i.val,by omega⟩,left ⟨i.val,by omega⟩)
  let parent := compile base shared
  let cached := parent.prepareRowMemo source (SourceMemo.empty (base.reaches source))
  let mut warmReads := cached.reads
  let mut coldReads := 0
  for i in List.finRange 12 do
    let target := right ⟨i.val,by omega⟩
    let extra := [(source,target),(right 0,left 38)]
    let sibling := compile base (shared ++ extra)
    let warm := sibling.prepareRowMemo source cached.next
    let cold := sibling.prepareRowMemo source (SourceMemo.empty (base.reaches source))
    let localTargets := [target,left ⟨i.val,by omega⟩,right 38,left 39]
    unless warm.reads == 1 && cold.reads == 25 && warm.next.size == 25 &&
        localTargets.all (fun j => warm.row.read j == sibling.reaches source j) &&
        warm.row.read (left ⟨i.val,by omega⟩) && !cached.row.read target do
      throw (IO.userError s!"invalid shared preparation for branch {i}")
    warmReads := warmReads + warm.reads
    coldReads := coldReads + cold.reads
  unless cached.next.size == 24 && warmReads == 36 && coldReads == 300 do
    throw (IO.userError "unexpected prefix cache counts")
  IO.println s!"Twelve symbolic sibling rows used {warmReads} base prefix reads including their shared setup, versus {coldReads} independently."

private def checkWidePush : IO Unit := do
  let half : Nat := 2^128
  let n := half-1
  let base := splitStars n
  let left (i : Fin 64) : Fin (2*(n+1)) := ⟨i.val,by have bound := i.isLt; omega⟩
  let right (i : Fin 64) : Fin (2*(n+1)) := ⟨half+i.val+1,by have bound := i.isLt; omega⟩
  let edges : List (Edge (2*(n+1))) := (List.finRange 64).map fun i => (right i,left i)
  let old := compile base edges
  let edge := bridge n
  let warm := old.push edge
  let symbolic := old.pushView edge
  let cold := compile base (edges ++ [edge])
  let (directory,setupReads) := runDirectory (ClassDirectory.empty base (starClass n)) (star_classes n) edges
  let appended := directory.2.push (star_classes n) edge
  let stream := appended.index
  let width := edges.length+1
  let ordinal (i : Fin width) : Fin (edges ++ [edge]).length := i.cast (by simp [width])
  let keys := List.finRange width
  let keep := List.finRange edges.length
  let changed := (keep.map fun i =>
    (keep.filter fun j => old.link i j != warm.link i.castSucc j.castSucc).length).sum
  unless changed == 64*63 && keys.all (fun i => keys.all fun j =>
      warm.link i j && symbolic.link i j && warm.link i j == cold.link (ordinal i) (ordinal j)) &&
      keep.all (fun i => warm.edges.get i.castSucc == old.edges.get i) &&
      warm.edges.get (Fin.last edges.length) == edge &&
      symbolic.linkBits == 64^2+128 && symbolic.linkProbe ⟨0,by decide⟩ ⟨1,by decide⟩ == (true,1) &&
      directory.1+1 == width && stream.linkDepth == 2 && (List.finRange (directory.1+1)).all (fun i =>
        (List.finRange (directory.1+1)).all (fun j => stream.link i j)) &&
      setupReads == 0 && directory.2.classCounts == (1,1) && directory.2.index.linkBits == 0 &&
      directory.2.baseReads edge == 128 && stream.linkBits == 128 &&
      stream.reaches edge.1 edge.2 &&
      !old.reaches edge.1 edge.2 && warm.reaches edge.1 edge.2 do
    throw (IO.userError s!"one new arrow did not connect the whole auxiliary matrix, changed {changed} old cells")
  IO.println s!"One append changed {changed} old auxiliary bits across 2^129 ports. The update schedules {2*edges.length} base reads and {width^2} output cells. Fresh compilation schedules {width^2} base reads and {width^3} pivot cells."
  IO.println "The symbolic update retained the old matrix and stored 128 new bits. The newly connected pair was found at the first node."
  IO.println "The class directory skipped both directions of the first 64 arrows. The bridge used the full 128 base reads and retained 128 link bits."

private def checkHistory : IO Unit := do
  let base := identityPorts (2^129)
  let arrows : List (Edge (2^129)) := (List.finRange 96).map fun i =>
    let port : Fin (2^129) := ⟨i.val+2,by have bound := i.isLt; omega⟩
    (port,port)
  let root := compile base [(0,0),(1,1)]
  let chain := root.pushViews arrows
  let bounded := (arrows.take 15).foldl (fun (state : Sigma (Index (2^129))) edge =>
    ⟨state.1+1,state.2.pushBounded edge 8⟩) ⟨2,root⟩
  let capped := root.pushBounded (2,2) 0
  let sample {m : Nat} (index : Index (2^129) m) : Bool × Nat :=
    if h : 1 < m then
      index.linkProbe ⟨0,Nat.lt_trans (by decide) h⟩ ⟨1,h⟩
    else (true,0)
  let endpoint {m : Nat} (index : Index (2^129) m) : Bool :=
    let ids := [0,1,2,m/2,m-1].filterMap fun i => if h : i < m then some (⟨i,h⟩ : Fin m) else none
    ids.all fun i => ids.all (fun j => index.link i j == (i == j))
  let denseHistory := ((List.range 97).map fun j => (j+2)^2).sum
  unless chain.1 == 98 && bounded.1 == 17 && chain.2.linkBits == 4 && denseHistory == 318548 &&
      chain.2.linkDepth == 1 && bounded.2.linkDepth == 1 && capped.linkDepth == 0 &&
      endpoint chain.2 && endpoint bounded.2 && endpoint capped &&
      sample chain.2 == (false,2) && sample bounded.2 == (false,2) && sample capped == (false,1) do
    throw (IO.userError "an isolated chain had the wrong read, depth, or storage count")
  IO.println s!"The 96 isolated appends retained {chain.2.linkBits} link bits and coalesced into one node. The negative query used 2 visits instead of 97. Keeping each dense prefix would retain {denseHistory} link bits."

private def checkIsolatedInterval : IO Unit := do
  let root : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val ≤ j.val))
  let extra := 2^128-1
  let giant := root.isolated extra
  let left : Fin (2+extra+1) := ⟨0,by decide⟩
  let second : Fin (2+extra+1) := ⟨1,by decide⟩
  let firstTail : Fin (2+extra+1) := ⟨2,by decide⟩
  let last := Fin.last (2+extra)
  let grown := giant.addIsolated
  let newest := Fin.last (2+extra+1)
  let separate := giant.node .zero .zero
  unless giant.depth == 1 && giant.bits == 4 && grown.depth == 1 && grown.bits == 4 &&
      giant.probe left second == (true,2) && giant.probe second left == (false,2) &&
      giant.probe left firstTail == (false,1) && giant.probe firstTail left == (false,1) &&
      giant.probe firstTail last == (false,1) && giant.probe last last == (true,1) &&
      grown.probe last.castSucc last.castSucc == (true,1) &&
      grown.probe last.castSucc newest == (false,1) &&
      separate.probe left.castSucc second.castSucc == (true,3) &&
      separate.probe firstTail.castSucc newest == (false,1) &&
      separate.probe newest left.castSucc == (false,1) &&
      separate.probe newest newest == (true,1) do
    throw (IO.userError "wrong ordinal identity or visit count in a symbolic isolated interval")
  let finite := root.isolated 3
  let nested := (root.isolated 1).isolated 1
  let seed : Vector Bool 6 := Vector.ofFn fun i => i.val == 1 || i.val == 4
  unless (List.finRange 6).all (fun i => (List.finRange 6).all fun j => finite.read i j == nested.read i j) do
    throw (IO.userError "coalescing two isolated intervals changed an ordinal")
  unless (finite.act false seed).toArray == #[true,true,false,false,true,false] &&
      (finite.act true seed).toArray == #[false,true,false,false,true,false] do
    throw (IO.userError "the isolated interval changed either direction of Boolean propagation")
  IO.println "A single node denotes 2^128 distinct isolated ordinals. Tail and crossing queries used one visit and old-prefix queries used two."
  IO.println "The ordinary append node over that symbolic width classified old and fresh ordinals by direct comparisons."

private def checkSparseAppend : IO Unit := do
  let root : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val ≤ j.val))
  let extra := 2^128-1
  let old := root.isolated extra
  let left : Fin (2+extra+1) := 0
  let right : Fin (2+extra+1) := 1
  let firstTail : Fin (2+extra+1) := 2
  let lastTail := Fin.last (2+extra)
  let fresh := Fin.last (2+extra+1)
  let edit : SupportAppend (2+extra+1) := ⟨old,[right],[lastTail]⟩
  let first := old.probeSupport false left [right,lastTail]
  let late := old.probeSupport true lastTail [left,lastTail]
  let absent := old.probeSupport false firstTail edit.enter
  unless edit.enter.length == 1 && edit.leave.length == 1 &&
      first.value && first.pairs == 1 && first.visits == 2 &&
      late.value && late.pairs == 2 && late.visits == 2 &&
      !absent.value && absent.pairs == 1 && absent.visits == 1 &&
      edit.read left.castSucc fresh && edit.read fresh lastTail.castSucc &&
      edit.read left.castSucc lastTail.castSucc && !old.read left lastTail &&
      !edit.read firstTail.castSucc fresh && !edit.read fresh firstTail.castSucc &&
      !edit.read lastTail.castSucc left.castSucc && edit.read fresh fresh do
    throw (IO.userError "sparse append lost a support ordinal or used the wrong probe count")
  let full : View 64 := .dense (Vector.replicate 64 (Vector.replicate 64 true))
  let fan : SupportAppend 64 := ⟨full,[0],[0]⟩
  let fullBorders := (List.finRange 64).all fun i =>
    fan.read i.castSucc (Fin.last 64) && fan.read (Fin.last 64) i.castSucc
  unless fullBorders do
    throw (IO.userError "a singleton support did not reach all 64 ordinals")
  IO.println "Two hit ordinals described an append over 2^128 isolated ordinals and a two-ordinal prefix. Support reads used one or two old pair probes."
  IO.println "In a fully connected reference each singleton support gave a 64-entry closed border."

private def checkClassDirectory : IO Unit := do
  let base := identityPorts (2^129)
  let stays := identity_classes (2^129)
  let arrows : List (Edge (2^129)) := (List.finRange 512).map fun i =>
    let port : Fin (2^129) := ⟨i.val,by have bound := i.isLt; omega⟩
    (port,port)
  let (built,reads) := runDirectory (ClassDirectory.empty base Fin.val) stays arrows
  let state := built.2
  let oneSide : Edge (2^129) := (512,0)
  let duplicate : Edge (2^129) := (0,0)
  let branch := state.push stays oneSide
  let repeated := state.push stays duplicate
  unless built.1 == 512 && reads == 0 && state.index.linkBits == 0 && state.index.linkDepth == 1 &&
      state.classCounts == (512,512) && branch.index.linkDepth == 2 && repeated.index.linkDepth == 2 &&
      state.skipIncoming oneSide && !state.skipOutgoing oneSide &&
      state.baseReads oneSide == 1 && branch.index.linkBits == 512 &&
      state.baseReads duplicate == 2 && repeated.index.linkBits == 1024 &&
      !state.index.reaches oneSide.1 oneSide.2 && branch.index.reaches oneSide.1 oneSide.2 do
    throw (IO.userError "class directory missed a shared endpoint or scheduled extra reads")
  if h : 0 < built.1 then
    let first : Fin built.1 := ⟨0,h⟩
    let last := Fin.last built.1
    unless !branch.index.link first.castSucc last && branch.index.link last first.castSucc &&
        repeated.index.link first.castSucc last && repeated.index.link last first.castSucc do
      throw (IO.userError "class directory changed the direction of a link")
  IO.println "512 distinct self-loops used zero base path reads and zero link bits, versus 261632 scheduled reads without the directory."
  IO.println "A one-direction branch used 1 base read and retained 512 link bits. A duplicate in a sibling used 2 base reads and retained 1024 link bits."

private def checkClassOccurrences : IO Unit := do
  let base := identityPorts 6
  let tag (i : Fin 6) := i.val/3
  let stays : base.PreservesClasses tag := by
    intro i j path
    have same : i = j := by simpa [base,identityPorts] using path
    exact congrArg tag same
  let start := ClassDirectory.empty base tag
  let twice := ((start.push stays (0,3)).push stays (0,3)).push stays (0,1)
  let edge : Edge 6 := (3,5)
  let miss : Edge 6 := (4,5)
  let hits := twice.push stays edge
  let isolated := twice.push stays miss
  let deferred := twice.deferPush stays edge
  let deferredMiss := twice.deferPush stays miss
  let committed := twice.commitPush edge deferred
  let committedMiss := twice.commitPush miss deferredMiss
  let sharedHits := twice.pushMemo stays edge (SourceMemo.empty _) (SourceMemo.empty _)
  let sharedMiss := twice.pushMemo stays miss (SourceMemo.empty _) (SourceMemo.empty _)
  let cold := compile base [(0,3),(0,3),(0,1),(3,5)]
  let coldMiss := compile base [(0,3),(0,3),(0,1),(4,5)]
  let sameLinks (warm cold : Index 6 4) := (List.finRange 4).all fun i =>
    (List.finRange 4).all fun j => warm.link i j == cold.link i j
  let sameDeferred {next : Edge 6} (edit : twice.index.DeferredAppend next) (reference : Index 6 4) :=
    (List.finRange 4).all fun i => edit.edgeAt i == reference.edges.get i &&
      (List.finRange 4).all fun j => edit.link i j == reference.link i j
  let tail := committed.deferPush stays (5,2)
  let planned := tail.schedule (deferred.schedule (.start deferred.closure.old))
  let afterMiss := committedMiss.deferPush stays (5,1)
  let mixedPlan := afterMiss.schedule (deferredMiss.schedule (.start deferredMiss.closure.old))
  let coldChain := compile base [(0,3),(0,3),(0,1),(3,5),(5,2)]
  let coldMixed : Index 6 5 := compile base [(0,3),(0,3),(0,1),(4,5),(5,1)]
  let allPairs := (List.finRange 5).flatMap fun i => (List.finRange 5).map fun j => (i,j)
  let memoRun := (DeferredClosure.Session.empty planned).queryManyMemo allPairs
  let mixedRun := (DeferredClosure.Session.empty mixedPlan).queryManyMemo allPairs
  unless memoRun.values == allPairs.map (fun (i,j) => coldChain.link i j) &&
      mixedRun.values == allPairs.map (fun (i,j) => coldMixed.link i j) &&
      coldMixed.link 3 4 && !coldMixed.link 2 4 &&
      memoRun.next.entries == memoRun.work.misses && memoRun.work.pairHits > 0 do
    throw (IO.userError "the parent pair cache changed a certified cold-compiled path")
  let mut cache := DeferredClosure.Session.empty planned
  for i in List.finRange 5 do
    for j in List.finRange 5 do
      let answer := cache.query i j
      unless answer.value == coldChain.link i j && answer.next.entries == cache.entries+answer.work.misses do
        throw (IO.userError "nested deferred boundary paths differed from cold compilation")
      cache := answer.next
  unless (twice.incomingCandidates edge).map Fin.val == [1,0] &&
      (twice.incomingCandidates miss).map Fin.val == [1,0] &&
      twice.baseReads edge == 2 && twice.baseReads miss == 2 &&
      hits.index.link 0 3 && hits.index.link 1 3 && !hits.index.link 2 3 &&
      hits.index.reaches 0 5 && !twice.index.reaches 0 5 &&
      isolated.index.linkBits == twice.index.linkBits &&
      isolated.index.linkDepth == twice.index.linkDepth &&
      sharedHits.incomingReads == 1 && sharedHits.outgoingReads == 0 &&
      sharedMiss.incomingReads == 1 && sharedMiss.outgoingReads == 0 &&
      sharedMiss.directory.index.linkBits == twice.index.linkBits &&
      deferred.enter.map Fin.val == [1,0] && deferred.leave.isEmpty &&
      deferredMiss.enter.isEmpty && deferredMiss.leave.isEmpty &&
      sameDeferred deferred cold && sameDeferred deferredMiss coldMiss &&
      sameLinks deferred.commit cold && (deferred.commit.pushView (5,2)).reaches 0 2 &&
      sameLinks committed.index cold && sameLinks committedMiss.index coldMiss &&
      committedMiss.index.linkBits == twice.index.linkBits &&
      (committed.push stays (5,2)).index.reaches 0 2 &&
      sameLinks hits.index cold && sameLinks isolated.index coldMiss &&
      sameLinks sharedHits.directory.index cold && sameLinks sharedMiss.directory.index coldMiss do
    throw (IO.userError "class bucket lost a duplicate occurrence, changed a path, or stored an all-zero seed")
  IO.println "Two repeated arrows retained ordinals [1, 0] in their bucket. Both reached the new arrow on one branch. The all-miss sibling performed the same two probes and added no link bits."

private def checkMemoAppend : IO Unit := do
  let base := identityPorts (2^129)
  let tag (i : Fin (2^129)) := i.val/8
  let stays : base.PreservesClasses tag := by
    intro i j path
    exact congrArg tag (beq_iff_eq.mp (show (i == j) = true from path))
  let old : List (Edge (2^129)) := List.replicate 128 (0,8) ++
    List.replicate 96 (1,9) ++ List.replicate 32 (0,10)
  let (built,setupReads) := runDirectory (ClassDirectory.empty base tag) stays old
  let p := built.2
  let bridge : Edge (2^129) := (8,0)
  let result := p.pushMemo stays bridge (SourceMemo.empty _) (SourceMemo.empty _)
  let sibling := p.pushMemo stays (8,1) result.incomingNext (SourceMemo.empty _)
  let grown := (p.push stays (0,11)).pushMemo stays bridge result.incomingNext result.outgoingNext
  let keys := List.finRange (built.1+1)
  let ordinary := (p.push stays bridge).index
  let shared := result.directory.index
  unless built.1 == 256 && setupReads == 0 && p.baseReads bridge == 512 &&
      result.incomingReads == 3 && result.outgoingReads == 2 &&
      result.incomingNext.size == 3 && result.outgoingNext.size == 2 &&
      result.incomingNext.contains 10 && result.outgoingNext.contains 1 &&
      keys.all (fun i => shared.edges.get i == ordinary.edges.get i &&
        keys.all (fun j => shared.link i j == ordinary.link i j)) &&
      shared.linkBits == 512 && shared.reaches 8 10 && !shared.reaches 0 9 &&
      sibling.incomingReads == 0 && sibling.outgoingReads == 2 &&
      sibling.directory.index.reaches 0 9 && !sibling.directory.index.reaches 8 10 &&
      grown.incomingReads == 1 && grown.outgoingReads == 0 &&
      grown.incomingNext.size == 4 && grown.outgoingNext.size == 2 &&
      grown.incomingNext.contains 11 && !result.incomingNext.contains 11 &&
      grown.directory.index.reaches 8 11 && !shared.reaches 8 11 do
    throw (IO.userError "memo append merged occurrences or reused an incorrect directed base read")
  IO.println "256 old arrows used 5 distinct base reads instead of 512 occurrence reads. Every ordinal and link matched ordinary append."
  IO.println "A sibling reused its whole incoming cache. Adding a distinct endpoint caused exactly one new base read while the extended closure gained a new path."

private def checkDeferredSession : IO Unit := do
  let extra := 2^128-1
  let root : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val ≤ j.val))
  let base : DeferredClosure (2+extra+1) := .start (root.isolated extra)
  let a : Fin (2+extra+1) := 0
  let b : Fin (2+extra+1) := 1
  let firstTail : Fin (2+extra+1) := 2
  let lastTail := Fin.last (2+extra)
  let parent := base.append [b] [lastTail]
  let newest := Fin.last (2+extra+1+1)
  let middle := Fin.last (2+extra+1)
  let first := (DeferredClosure.Session.empty parent).query a.castSucc middle
  let main := parent.append [middle] [firstTail.castSucc]
  let warm := (first.next.extend [middle] [firstTail.castSucc]).query a.castSucc.castSucc newest
  let sibling := (first.next.extend [firstTail.castSucc] []).query a.castSucc.castSucc newest
  unless first.value && first.work.rootPairs == 1 && first.work.misses == 1 &&
      warm.value && warm.work.rootPairs == 0 && warm.work.hits == 1 && warm.work.misses == 1 &&
      !sibling.value && sibling.work.rootPairs == 2 && sibling.work.hits == 1 && sibling.work.misses == 2 &&
      first.next.entries == 1 && warm.next.entries == 2 && sibling.next.entries == 3 do
    throw (IO.userError "deferred siblings did not preserve parent values or their own support identity")
  let queries := (List.replicate 64 [(a.castSucc.castSucc,newest),(firstTail.castSucc.castSucc,newest)]).flatten
  let cold := queries.map fun (i,j) =>
    let result := (DeferredClosure.Session.empty main).query i j
    (result.value,result.work.rootPairs)
  let batch := (DeferredClosure.Session.empty main).queryMany queries
  let distinctTail := (List.finRange 16).map fun i =>
    let old : Fin (2+extra+1) := ⟨i.val+2,by
      have enough : 18 < 2+extra+1 := by decide
      have bound := i.isLt
      omega⟩
    (old.castSucc.castSucc,newest)
  let distinct := (DeferredClosure.Session.empty main).queryMany distinctTail
  let emptySide := (first.next.extend [] []).query a.castSucc.castSucc newest
  unless batch.values == (List.replicate 64 [true,false]).flatten &&
      batch.values == cold.map Prod.fst && (cold.map Prod.snd).sum == 128 &&
      batch.work.rootPairs == 2 && batch.work.hits == 126 && batch.work.misses == 4 && batch.next.entries == 4 &&
      distinct.values == List.replicate 16 false && distinct.work.rootPairs == 16 &&
      distinct.work.hits == 0 && distinct.work.misses == 32 && distinct.next.entries == 32 &&
      !emptySide.value && emptySide.work.rootPairs == 0 && emptySide.work.hits == 0 &&
      emptySide.work.misses == 0 && emptySide.next.entries == first.next.entries do
    throw (IO.userError "unexpected counts in the two-layer deferred session")
  IO.println "Two deferred layers over 2^128 isolated ordinals answered 128 mixed queries with 2 root pair probes instead of 128. They saved four entries and recorded 126 cache hits."
  IO.println "A warmed parent supplied a true prefix read to two siblings. The differing supports gave different answers."
  IO.println "Sixteen distinct tail queries still used 16 root pair probes. Their 32 cache entries had no hits."

private def appendEmpty (p : DeferredClosure n) : (depth : Nat) → DeferredClosure (n+depth)
  | 0 => p
  | depth+1 => (appendEmpty p depth).append [] []

private def appendLocalPath (p : DeferredClosure (n+1)) : (depth : Nat) → DeferredClosure (n+1+depth)
  | 0 => p
  | depth+1 => (appendLocalPath p depth).append [⟨n+depth,by omega⟩] []

private def checkSeparatedHistory : IO Unit := do
  let root : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val ≤ j.val))
  let left : DeferredClosure 2 := .start root
  let right : DeferredClosure 2 := .start root
  let localTail := appendLocalPath right 64
  let baseline := appendLocalPath (n := 3) (left.separated right) 64
  let routed := left.separated localTail
  let warm := DeferredClosure.Session.withPairLimit (some 2) routed
  let flat := (DeferredClosure.Session.withPairLimit (some 2) baseline).queryMemo 0 1
  let skip := warm.queryMemo 0 1
  let cross := warm.queryMemo 0 67
  unless flat.value && skip.value && flat.work.layerVisits ≥ 65 && skip.work.layerVisits == 1 &&
      skip.work.rootPairs == 1 && skip.next.entries == 0 &&
      !cross.value && cross.work.layerVisits == 1 && cross.work.rootPairs == 0 &&
      (warm.queryMemo 2 67).value && !(warm.queryMemo 67 2).value do
    throw (IO.userError "separated history changed a path or entered the wrong block")
  let small := left.separated (appendLocalPath right 4)
  let ref := (appendLocalPath (n := 3) (left.separated right) 4).toView
  let queries := (List.finRange 8).flatMap fun i => (List.finRange 8).map fun j => (i,j)
  let all := (DeferredClosure.Session.empty small).queryManyMemo queries
  unless all.values == queries.map (fun (i,j) => ref.read i j) do
    throw (IO.userError "separated and unpartitioned histories differed")
  let extra := 2^128-1
  let giant := left.isolated extra
  let l := DeferredClosure.Session.empty giant
  let r := DeferredClosure.Session.empty right
  let i : Fin (2+extra+1) := 0
  let last : Fin 2 := 1
  let localJump := l.extendSeparated r [last.natAdd (2+extra+1)] []
  let bridge := l.extendSeparated r [i.castAdd 2] [(0 : Fin 2).natAdd (2+extra+1)]
  let j : Fin (2+extra+1+2+1) := last.castSucc.natAdd (2+extra+1)
  unless (localJump.queryMemo (i.castAdd 3) (i.castAdd 3)).work.layerVisits == 2 &&
      (localJump.queryMemo (last.castSucc.natAdd (2+extra+1)) (Fin.last (2+extra+1+2))).value &&
      !(localJump.queryMemo (i.castAdd 3) j).value &&
      (bridge.queryMemo (i.castAdd 3) j).value && !(bridge.queryMemo j (i.castAdd 3)).value do
    throw (IO.userError "an offset support or a crossing bridge was misrouted")
  IO.println s!"Left queries skipped 64 nonempty layers on the right. Actual visits fell from {flat.work.layerVisits} to {skip.work.layerVisits}. A crossing query stopped at the split."
  IO.println "The right-local append and a directed bridge both worked past a 2^128-ordinal isolated interval."

private def checkCertifiedSeparation : IO Unit := do
  let base := identityPorts 6
  let stays := identity_classes 6
  let directory := ClassDirectory.empty base Fin.val
  let prior := (((directory.push stays (0,1)).push stays (2,3)).push stays (3,4))
  let left : DeferredClosure 1 := .start (compile base [(0,1)]).linkView
  let right : DeferredClosure 2 := .start (compile base [(2,3),(3,4)]).linkView
  let arrow : Edge 6 := (4,5)
  let extension := prior.deferPush stays arrow
  let plan := extension.scheduleSeparated (n := 1) (m := 2) left right
  let rightNext := right.push [1] []
  let bridge := (prior.commitPush arrow extension).deferPush stays (1,2)
  let joined := bridge.scheduleSeparated (n := 1) (m := 3) left rightNext
  let coldBefore : Index 6 4 := compile base [(0,1),(2,3),(3,4),(4,5)]
  let coldAfter : Index 6 5 := compile base [(0,1),(2,3),(3,4),(4,5),(1,2)]
  let before := DeferredClosure.Session.empty plan
  let after := DeferredClosure.Session.empty joined
  unless (extension.enter.map Fin.val) == [2] && extension.leave.isEmpty &&
      (bridge.enter.map Fin.val) == [0] && (bridge.leave.map Fin.val) == [1] &&
      (before.queryMemo 0 0).work.layerVisits == 1 &&
      !(before.queryMemo 0 3).value && (after.queryMemo 0 3).value &&
      (List.finRange 4).all (fun i => (List.finRange 4).all fun j => (before.queryMemo i j).value == coldBefore.link i j) &&
      (List.finRange 5).all (fun i => (List.finRange 5).all fun j => (after.queryMemo i j).value == coldAfter.link i j) do
    throw (IO.userError "the certified local change or bridge disagreed with a fresh boundary compilation")
  IO.println "The certified right-local append and later crossing bridge matched all 41 cold-compiled path entries."

private def repeatBridge (p : DeferredClosure n) (src outlet : Fin n) :
    (depth : Nat) → DeferredClosure (n+depth)
  | 0 => p
  | depth+1 => (repeatBridge p src outlet depth).append [src.castAdd depth] [outlet.castAdd depth]

private def repeatRightExit (p : DeferredClosure n) (outlet : Fin n) :
    (depth : Nat) → DeferredClosure (n+depth)
  | 0 => p
  | depth+1 => (repeatRightExit p outlet depth).append [] [outlet.castAdd depth]

private def checkOneWayHistory : IO Unit := do
  let root : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val ≤ j.val))
  let left : DeferredClosure 2 := .start root
  let right : DeferredClosure 2 := .start root
  let flat := repeatBridge (left.separated right) 0 2 8
  let shortBridges : List (Fin 2 × Fin 10) := (List.finRange 8).map fun i =>
    (0,⟨2+i.val,by have bound := i.isLt; omega⟩)
  let short := left.oneWay (repeatRightExit right 0 8) shortBridges
  let rightTail := repeatRightExit right 0 24
  let bridges : List (Fin 2 × Fin 26) := (List.finRange 24).map fun i =>
    (0,⟨2+i.val,by have bound := i.isLt; omega⟩)
  let routed := left.oneWay rightTail bridges
  let ordinary := (DeferredClosure.Session.empty flat).queryMemo 1 1
  let warm := DeferredClosure.Session.empty routed
  let fast := (DeferredClosure.Session.empty short).queryMemo 1 1
  let rightOnly := warm.queryMemo 2 3
  let miss := warm.queryMemo 1 3
  let hit := warm.queryMemo 0 3
  let reverse := warm.queryMemo 3 0
  unless ordinary.value && fast.value && ordinary.work.layerVisits > 8 &&
      fast.work.layerVisits == 1 && fast.work.rootPairs == 1 && fast.next.entries == 0 &&
      rightOnly.value && rightOnly.work.layerVisits == 25 && rightOnly.work.rootPairs == 1 &&
      !miss.value && miss.work.layerVisits == 1 && miss.work.rootPairs == 1 &&
      hit.value && !reverse.value && reverse.work.rootPairs == 0 && reverse.work.layerVisits == 1 do
    throw (IO.userError "the directed cut entered an unrelated block or changed a cached path")
  let small := left.oneWay (repeatRightExit right 0 3) [(0,2),(0,3),(0,4)]
  let reference := (repeatBridge (left.separated right) 0 2 3).toView
  let pairs := (List.finRange 7).flatMap fun i => (List.finRange 7).map fun j => (i,j)
  let compared := (DeferredClosure.Session.empty small).queryManyMemo pairs
  unless compared.values == pairs.map (fun (i,j) => reference.read i j) do
    throw (IO.userError "one-way bridge list disagreed with the unpartitioned reference")
  let simple : DeferredClosure 2 := .start (.dense (Vector.ofFn fun i => Vector.ofFn fun j => i == j))
  let interleaved := simple.oneWay simple [(0,0),(1,0),(0,1)]
  let reused := (DeferredClosure.Session.empty interleaved).queryMemo 0 3
  unless reused.value && reused.work.rootPairs == 4 && reused.next.entries == 0 do
    throw (IO.userError "an intervening distinct entrance lost the earlier entrance or skipped an exit")
  IO.println s!"Eight forward bridges reduced a left query from {ordinary.work.layerVisits} visits to {fast.work.layerVisits}."
  IO.println s!"The 24 repeated failed entrances used {miss.work.rootPairs} root probe, with no right-block read. An interleaved repeat used {reused.work.rootPairs} of the five uncached probes."

private def checkCertifiedOneWay : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let dir := ClassDirectory.empty base Fin.val
  let p := ((((dir.push stays (0,1)).push stays (6,7)).push stays (2,3)).push stays (3,4))
  let left : DeferredClosure 2 := .start (compile base [(0,1),(6,7)]).linkView
  let right : DeferredClosure 2 := .start (compile base [(2,3),(3,4)]).linkView
  let first := p.deferPush stays (1,2)
  let plan1 := first.scheduleOneWay (n := 2) (m := 2) left right []
  let right1 := right.push [] [0]
  let p1 := p.commitPush (1,2) first
  let second := p1.deferPush stays (7,3)
  let plan2 := second.scheduleOneWay (n := 2) (m := 3) left right1 [(0,2)]
  let right2 := right1.push [] [1]
  let p2 := p1.commitPush (7,3) second
  let back := p2.deferPush stays (4,6)
  let plan3 := back.scheduleOneWay (n := 2) (m := 4) left right2 [(0,2),(1,3)]
  let ref1 : Index 8 5 := compile base [(0,1),(6,7),(2,3),(3,4),(1,2)]
  let ref2 : Index 8 6 := compile base [(0,1),(6,7),(2,3),(3,4),(1,2),(7,3)]
  let ref3 : Index 8 7 := compile base [(0,1),(6,7),(2,3),(3,4),(1,2),(7,3),(4,6)]
  let correct {w : Nat} (p : DeferredClosure w) (cold : Index 8 w) : Bool :=
    let pairs := (List.finRange w).flatMap fun i => (List.finRange w).map fun j => (i,j)
    let outcome := (DeferredClosure.Session.empty p).queryManyMemo pairs
    outcome.values == pairs.map (fun (i,j) => cold.link i j)
  let l := DeferredClosure.Session.empty left
  let r := DeferredClosure.Session.empty right
  let live := l.extendOneWay r [] [0] [2]
  unless correct plan1 ref1 && correct plan2 ref2 && correct plan3 ref3 &&
      (first.enter.map Fin.val) == [0] && (first.leave.map Fin.val) == [2] &&
      (second.enter.map Fin.val) == [1] && (second.leave.map Fin.val) == [3] &&
      (back.enter.map Fin.val) == [3] && (back.leave.map Fin.val) == [1] &&
      (live.queryMemo 0 3).value && (live.queryMemo 0 0).work.layerVisits == 1 &&
      !plan2.read 0 1 && plan3.read 0 1 do
    throw (IO.userError "the two forward bridges or the reverse fallback changed a certified path")
  IO.println "Two certified forward updates and a reverse fallback matched all 110 cold-compiled paths. The reverse bridge connected two old left ordinals."

private def checkMixedBridges : IO Unit := do
  let base := identityPorts 8
  let leftEdges : List (Edge 8) := [(0,1),(4,5),(6,7)]
  let rightEdges : List (Edge 8) := [(1,2),(2,4)]
  let left : Index 8 3 := compile base leftEdges
  let right : Index 8 2 := compile base rightEdges
  let cold : Index 8 5 := compile base (leftEdges ++ rightEdges)
  let bridges : BridgeList 3 2 := ⟨[(0,0),(0,0)],[(1,1)]⟩
  let joined := bridges.compile left.linkBoundary right.linkBoundary
  let boundaryMatches := (List.finRange 5).all fun i =>
    (List.finRange 5).all fun j => joined.guardedReach i j == cold.link i j
  unless boundaryMatches && !left.link 0 1 && joined.guardedReach 0 1 &&
      !joined.guardedReach 1 0 && joined.edges.size == 3 && joined.linkBits == 9 do
    throw (IO.userError "the mixed bridges failed to account for a path returning to the left")
  let leftClauses : List (Clause (Fin 2)) := [.pin 0 true]
  let rightClauses : List (Clause (Fin 2)) := [.pin 1 false,.arrow 0 1]
  let localLeft : ClosedView 2 := .ofSummary (summarize leftClauses id) (summarize_closed leftClauses id)
  let localRight : ClosedView 2 := .ofSummary (summarize rightClauses id) (summarize_closed rightClauses id)
  let crossing : BridgeList 2 2 := ⟨[(0,0)],[(1,1)]⟩
  let pinned := crossing.compile localLeft localRight
  let dense := summarize ([.pin 0 true,.pin 3 false,.arrow 2 3,.arrow 0 2,.arrow 3 1] :
    List (Clause (Fin 4))) id
  let splitFeasible := localLeft.materialize.consistent && localRight.materialize.consistent
  unless splitFeasible && !dense.consistent && (pinned.choose splitFeasible).isNone &&
      (splitFeasible && pinned.noNewConflict) == dense.consistent && (List.finRange 4).all (fun i =>
        pinned.positive i == dense.positive.get i && pinned.negative i == dense.negative.get i &&
        (List.finRange 4).all (fun j => pinned.guardedReach i j == dense.reaches i j)) do
    throw (IO.userError "mixed bridges disagreed on paths, pinned bits or conflict")
  let wide : ClosedView (2^128) := identityPorts (2^128)
  let wideBridges : BridgeList (2^128) (2^128) := ⟨[(0,0),(0,0)],[(0,1)]⟩
  let wideJoined := wideBridges.compile wide wide
  let last := Fin.last (2^128 + 2^128 - 1)
  unless wideJoined.linkBits == 9 && wideJoined.guardedReach 0 1 &&
      !wideJoined.guardedReach 1 0 && !wideJoined.guardedReach last 1 &&
      wideJoined.guardedReach last last do
    throw (IO.userError "mixed closure unexpectedly changed a distant symbolic ordinal")
  match wideJoined.choose true with
  | none => throw (IO.userError "the wide unpinned bridge list should admit the all-false assignment")
  | some least =>
    unless !least 0 && !least last do
      throw (IO.userError "the wide decoder returned an unexpected true port")
  IO.println "Mixed bridges matched 25 cold occurrence paths and 16 dense boundary paths, with pin and conflict checks."
  IO.println "Three bridge occurrences closed two symbolic blocks of 2^128 ports each with nine auxiliary bits."

private def checkBridgeDiscovery : IO Unit := do
  let base := identityPorts 8
  let tag (i : Fin 8) := i.val/4
  let stays : base.PreservesClasses tag := by
    intro i j path
    have same : i = j := by simpa [base,identityPorts] using path
    exact congrArg tag same
  let empty := ClassDirectory.empty base tag
  let leftEdges : List (Edge 8) := [(0,1),(0,1),(2,3),(4,5)]
  let rightEdges : List (Edge 8) := [(1,2),(1,2),(3,0),(0,1),(6,7)]
  let left := (((empty.push stays (0,1)).push stays (0,1)).push stays (2,3)).push stays (4,5)
  let right := ((((empty.push stays (1,2)).push stays (1,2)).push stays (3,0)).push stays (0,1)).push stays (6,7)
  let memo : BridgeMemo base := SourceMemo.empty _
  let joined := left.scanBridges right stays memo
  let packed := joined.bridges.compile left.index.linkBoundary right.index.linkBoundary
  let cold : Index 8 9 := compile base (leftEdges ++ rightEdges)
  let agreesWith {n : Nat} (read reference : Fin n → Fin n → Bool) :=
    (List.finRange n).all fun i => (List.finRange n).all fun j => read i j == reference i j
  unless (left.crossCandidates right).length == 13 && (right.crossCandidates left).length == 13 &&
      joined.forwardReads == 7 && joined.backwardReads == 6 && joined.next.size == 13 &&
      joined.bridges.forward == [(0,1),(0,0),(1,1),(1,0),(2,2)] &&
      joined.bridges.backward == [(0,2),(1,2),(2,1),(2,0)] &&
      agreesWith packed.guardedReach cold.link do
    throw (IO.userError "bridge discovery lost an occurrence, probed an extra key or changed a path")
  let sibling := left.push stays (0,1)
  let warm := sibling.scanBridges right stays joined.next
  let warmPacked := warm.bridges.compile sibling.index.linkBoundary right.index.linkBoundary
  let warmCold : Index 8 10 := compile base (leftEdges ++ ((0,1) :: rightEdges))
  unless warm.forwardReads == 0 && warm.backwardReads == 0 && warm.next.size == 13 &&
      warm.bridges.forward.length == 7 && warm.bridges.backward.length == 5 &&
      memo.size == 0 && agreesWith warmPacked.guardedReach warmCold.link do
    throw (IO.userError "a changed split reused stale occurrence pairs or reread warm ports")
  let wide := identityPorts (2^129)
  let wideStays := identity_classes (2^129)
  let initial := ClassDirectory.empty wide Fin.val
  let leftLoops : List (Edge (2^129)) := (List.finRange 128).map fun i =>
    let port : Fin (2^129) := ⟨i.val,by have bound := i.isLt; omega⟩
    (port,port)
  let rightLoops : List (Edge (2^129)) := (List.finRange 128).map fun i =>
    let port : Fin (2^129) := ⟨127+i.val,by have bound := i.isLt; omega⟩
    (port,port)
  let (wLeft,_) := runDirectory initial wideStays leftLoops
  let (wRight,_) := runDirectory initial wideStays rightLoops
  let wideJoined := wLeft.2.scanBridges wRight.2 wideStays (SourceMemo.empty _)
  let widePacked := wideJoined.bridges.compile wLeft.2.index.linkBoundary wRight.2.index.linkBoundary
  unless wLeft.1 == 128 && wRight.1 == 128 &&
      (wLeft.2.crossCandidates wRight.2).length == 1 && (wRight.2.crossCandidates wLeft.2).length == 1 &&
      wideJoined.forwardReads == 1 && wideJoined.backwardReads == 0 && widePacked.linkBits == 4 do
    throw (IO.userError "a shared class at symbolic width should require one physical read and two bridges")
  let directedClauses : List (Clause (Fin 2)) := [.arrow 0 1]
  let directed := ClosedView.ofSummary (summarize directedClauses id) (summarize_closed directedClauses id)
  let oneClass := ClassDirectory.empty directed (fun _ => 0)
  let preserves : directed.PreservesClasses (fun _ => 0) := fun _ _ _ => rfl
  let before := oneClass.push preserves (0,0)
  let after := oneClass.push preserves (1,1)
  let ordered := before.scanBridges after preserves (SourceMemo.empty _)
  unless ordered.forwardReads == 1 && ordered.backwardReads == 1 &&
      ordered.bridges.forward == [(0,0)] && ordered.bridges.backward.isEmpty do
    throw (IO.userError "cross-cut memoization identified the two directions of a physical key")
  let (repeated,_) := runDirectory (ClassDirectory.empty base Fin.val) (identity_classes 8)
    (List.replicate 12 ((0,0) : Edge 8))
  let denseBridges := repeated.2.scanBridges repeated.2 (identity_classes 8) (SourceMemo.empty _)
  unless denseBridges.forwardReads == 1 && denseBridges.backwardReads == 0 &&
      denseBridges.bridges.forward.length == 144 && denseBridges.bridges.backward.length == 144 do
    throw (IO.userError "the repeated pair should produce all 288 distinct occurrence pairs")
  IO.println "A uniform repeated port produced 288 bridge occurrences from one physical read. The dense bridge compiler would allocate 82944 Boolean entries."
  IO.println "Of 26 shortlisted occurrence pairs, 13 ordered physical reads sufficed. A warm extension inserted three new bridge pairs with zero new reads. All 181 path comparisons agreed."
  IO.println "Across two 128-occurrence lists at 2^129 physical ports, the directory shortlisted two of 32768 candidate pairs. Both shared one physical read, and the bridge matrix kept four Boolean entries."

private theorem productNeedsAllPairs :
    let base := identityPorts 2
    let links : BridgeList 2 2 := ⟨[(0,0),(1,1)],[]⟩
    let product : BridgeProducts 2 2 := ⟨[⟨[0,1],[0,1]⟩],[]⟩
    (links.compile base base).reaches 0 3 = false ∧
      (product.compile base base).reaches 0 3 = true := by
  decide

private def checkBridgeProducts : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let empty := ClassDirectory.empty base Fin.val
  let leftEdges : List (Edge 8) := [(0,1),(0,1),(4,5),(6,7)]
  let rightEdges : List (Edge 8) := [(1,2),(1,2),(2,4)]
  let left := (((empty.push stays (0,1)).push stays (0,1)).push stays (4,5)).push stays (6,7)
  let right := ((empty.push stays (1,2)).push stays (1,2)).push stays (2,4)
  let memo : BridgeMemo base := SourceMemo.empty _
  let scan := left.scanProducts right stays memo
  let product := scan.bridges.compile left.index.linkBoundary right.index.linkBoundary
  let plain : Index 8 7 := compile base (leftEdges ++ rightEdges)
  let agrees {w : Nat} (read expected : Fin w → Fin w → Bool) :=
    (List.finRange w).all fun i => (List.finRange w).all fun j => read i j == expected i j
  unless scan.reads == 2 && scan.next.size == 2 && scan.bridges.forward.length == 1 &&
      scan.bridges.backward.length == 1 && product.linkBits == 4 &&
      !left.index.link 0 2 && product.reaches 0 2 && !product.reaches 2 0 && !product.reaches 3 2 &&
      agrees product.reaches plain.link do
    throw (IO.userError "grouping cross edges lost a duplicate occurrence or a round trip")
  let explicit := left.scanBridges right stays memo
  let replay := left.scanProducts right stays explicit.next
  unless replay.reads == 0 && replay.next.size == explicit.next.size do
    throw (IO.userError "product discovery did not accept the existing physical memo")
  let wide := identityPorts (2^129)
  let wideStays := identity_classes (2^129)
  let loops : List (Edge (2^129)) := List.replicate 12 (0,0)
  let (repeated,_) := runDirectory (ClassDirectory.empty wide Fin.val) wideStays loops
  let mixed := repeated.2.scanProducts repeated.2 wideStays (SourceMemo.empty _)
  let closed := mixed.bridges.compile repeated.2.index.linkBoundary repeated.2.index.linkBoundary
  let explicitWide := repeated.2.scanBridges repeated.2 wideStays (SourceMemo.empty _)
  let reference := explicitWide.bridges.compile repeated.2.index.linkBoundary repeated.2.index.linkBoundary
  let memberships := (closed.groups.toList.map fun r => r.sources.length+r.targets.length).sum
  unless repeated.1 == 12 && mixed.reads == 1 &&
      mixed.bridges.forward.length == 1 && mixed.bridges.backward.length == 1 &&
      memberships == 48 && closed.linkBits == 4 && reference.linkBits == 82944 &&
      agrees closed.reaches reference.guardedReach do
    throw (IO.userError "the two products did not reproduce all pairs of the 288-edge expansion")
  let enormous := identityPorts (2^128)
  let far := Fin.last (2^128-1)
  let withEmpty : BridgeProducts (2^128) (2^128) := ⟨
    [⟨[0,1],[far]⟩,⟨[2],[]⟩,⟨[],[2]⟩], [⟨[far],[3]⟩]⟩
  let huge := withEmpty.compile enormous enormous
  unless huge.reaches 0 3 && huge.reaches 1 3 && !huge.reaches 2 3 && !huge.reaches 3 0 do
    throw (IO.userError "empty products introduced a route or the wide round trip was lost")
  let roots := identityPorts 6
  let first : List (BridgeProduct 6 6) := [⟨[0,1],[2]⟩,⟨[2],[3,4]⟩]
  let added : List (BridgeProduct 6 6) := [⟨[4],[5]⟩]
  let existing := ProductIndex.build roots first
  let nested := ProductIndex.build existing.pathBoundary added
  let flat := ProductIndex.build roots (first ++ added)
  unless !existing.reaches 0 5 && nested.reaches 0 5 && agrees nested.reaches flat.reaches do
    throw (IO.userError "the nested extension changed the flat closure")
  IO.println "Grouped discovery matched all 49 mixed occurrence paths and reused the existing physical memo."
  IO.println "Two products with 48 ordinal memberships replaced 288 explicit cross edges. Four auxiliary entries matched 82944 in the expanded matrix, with agreement on all 576 original path reads."
  IO.println "A nested product extension matched all 36 reads of its flat counterpart."

private def checkProductResegmentation : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let empty := ClassDirectory.empty base Fin.val
  let pair := (empty.push stays (0,1)).push stays (1,0)
  let first := pair
  let longer := ((pair.push stays (0,1)).push stays (2,2)).push stays (1,0)
  let suffix := (pair.push stays (0,1)).push stays (1,0)
  let smallTail := ((empty.push stays (0,1)).push stays (2,2)).push stays (1,0)
  let longTail := ((((smallTail.push stays (0,1)).push stays (1,0)).push stays (0,1)).push stays (1,0))
  let cold : Index 8 9 := compile base [(0,1),(1,0),(0,1),(2,2),(1,0),(0,1),(1,0),(0,1),(1,0)]
  let emptyMemo : BridgeMemo base := SourceMemo.empty _
  let before := first.scanProducts longTail stays emptyMemo
  let after := longer.scanProducts suffix stays before.next
  let r1 := before.bridges.compile first.index.linkBoundary longTail.index.linkBoundary
  let r2 := after.bridges.compile longer.index.linkBoundary suffix.index.linkBoundary
  let matchesReference (read : Fin 9 → Fin 9 → Bool) : Bool :=
    (List.finRange 9).all fun i => (List.finRange 9).all fun j => read i j == cold.link i j
  unless before.reads == 2 && before.next.size == 2 && after.reads == 0 && after.next.size == 2 &&
      (first.startsAt 0).map Fin.val == [0] && (longer.startsAt 0).map Fin.val == [2,0] &&
      (suffix.startsAt 0).map Fin.val == [2,0] &&
      (longTail.endsAt 0).map Fin.val == [6,4,2] && (suffix.endsAt 0).map Fin.val == [3,1] &&
      (longer.startsAt 2).map Fin.val == [3] && (suffix.startsAt 2).isEmpty &&
      matchesReference r1.reaches && matchesReference r2.reaches do
    throw (IO.userError "moving a cut changed an ordinal, invalidated a warm key, or altered a path")
  let zeroPair := (empty.push stays (0,0)).push stays (0,0)
  let one := empty.push stays (1,1)
  let earlier := zeroPair.scanProducts (one.push stays (1,1)) stays emptyMemo
  let later := (zeroPair.push stays (1,1)).scanProducts one stays earlier.next
  unless earlier.reads == 0 && later.reads == 1 &&
      later.bridges.forward.length == 1 && later.bridges.backward.length == 1 do
    throw (IO.userError "moving a cut failed to query an ordered key that was not previously crossed")
  let wide := identityPorts (2^129)
  let wideStays := identity_classes (2^129)
  let initial := ClassDirectory.empty wide Fin.val
  let loops (offset : Fin 257) : List (Edge (2^129)) := (List.finRange 256).map fun i =>
    let port : Fin (2^129) := ⟨offset.val+i.val,by have ho := offset.isLt; have hi := i.isLt; omega⟩
    (port,port)
  let (a,_) := runDirectory initial wideStays (loops 0)
  let (b,_) := runDirectory initial wideStays (loops 255)
  let (c,_) := runDirectory initial wideStays (loops 256)
  let cross := a.2.scanProducts b.2 wideStays (SourceMemo.empty _)
  let separate := a.2.scanProducts c.2 wideStays cross.next
  let oneClass (_ : Fin (2^129)) := 0
  let splitClass (port : Fin (2^129)) := port.val/256
  let countAll := a.2.occurrencePorts.productProbeCount oneClass c.2.occurrencePorts +
    c.2.occurrencePorts.productProbeCount oneClass a.2.occurrencePorts
  let countSeparate := a.2.occurrencePorts.productProbeCount splitClass c.2.occurrencePorts +
    c.2.occurrencePorts.productProbeCount splitClass a.2.occurrencePorts
  unless a.2.endPorts.length == 256 && b.2.startPorts.length == 256 &&
      countAll == 131072 && countSeparate == 0 &&
      a.2.productProbeKeys b.2 == [(255,255)] && b.2.productProbeKeys a.2 == [(255,255)] &&
      cross.reads == 1 && cross.bridges.forward.length == 1 && cross.bridges.backward.length == 1 &&
      (a.2.productProbeKeys c.2).isEmpty && (c.2.productProbeKeys a.2).isEmpty &&
      separate.reads == 0 && separate.bridges.forward.isEmpty && separate.bridges.backward.isEmpty do
    throw (IO.userError "class buckets failed to skip unrelated physical keys")
  IO.println "Moving the cut from 2 to 5 kept 162 original path reads exact. The new cut rebuilt its supports with zero new physical reads."
  IO.println "Across two 256-port histories, the class buckets looked up 512 source classes and proposed two of 131072 potential directed keys. Disjoint classes proposed no keys or ordinal buckets."
  IO.println "Class cardinalities counted all 131072 directed candidates for one class and zero for separated classes without listing either candidate set."

private def checkBridgeForecast : IO Unit := do
  let base := identityPorts 4
  let stays := identity_classes 4
  let empty := ClassDirectory.empty base Fin.val
  let zero := empty.push stays (0,0)
  let one := empty.push stays (1,1)
  let left := ((zero.push stays (0,0)).push stays (1,1)).occurrenceBlock
  let right := ((one.push stays (2,2)).push stays (2,2)).occurrenceBlock
  let tag (_ : Fin 4) := 0
  have preserves : base.PreservesClasses tag := fun _ _ _ => rfl
  let memo : BridgeMemo base := SourceMemo.empty _
  let cold := left.join right preserves memo
  let plain : Index 4 6 := compile base [(0,0),(0,0),(1,1),(1,1),(2,2),(2,2)]
  let prewarmed := (memo.batch [(1,1),(0,1)]).next
  for (cache,reads,lower,upper) in [(memo,7,0,64),(prewarmed,5,4,49),(cold.scan.next,0,4,4)] do
    let forecast := left.ports.forecastBridge right.ports tag cache
    let actual := left.join right preserves cache
    unless forecast.candidates == 8 && forecast.baseReads == reads &&
        forecast.minBits == lower && forecast.maxBits == upper &&
        actual.scan.reads == forecast.baseReads && actual.scan.bridges.groups.length == 2 &&
        actual.linkBits == 4 &&
        (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
          actual.block.closure.reaches i j == plain.link i j) do
      throw (IO.userError "the bridge forecast or measured closure changed with cached true and false keys")
  let forward := left.ports.productProbeKeys tag right.ports
  let backward := right.ports.productProbeKeys tag left.ports
  let afterForward := (memo.batch forward).next
  unless memo.forecastReads forward == 4 && memo.forecastReads backward == 4 &&
      memo.forecastReads (forward ++ backward) == 7 && memo.forecastReads (backward ++ forward) == 7 &&
      afterForward.forecastReads backward == 3 &&
      prewarmed.forecastReads (forward ++ backward) ==
        prewarmed.forecastReads forward+prewarmed.forecastReads backward do
    throw (IO.userError "cold forecasts lost a shared physical key or treated two scans as independent")
  let warmZero := (memo.batch [(0,0)]).next
  let warmOne := (memo.batch [(1,1)]).next
  let zeroCost (cache : BridgeMemo base) := (zero.occurrencePorts.forecastBridge zero.occurrencePorts tag cache).baseReads
  let oneCost (cache : BridgeMemo base) := (one.occurrencePorts.forecastBridge one.occurrencePorts tag cache).baseReads
  unless zeroCost warmZero == 0 && oneCost warmZero == 1 && zeroCost warmOne == 1 && oneCost warmOne == 0 do
    throw (IO.userError "warming one key did not reverse the preferred single-key join")
  IO.println "Eight directional candidates needed seven physical reads when cold, five after warming a true and a false key, and zero when fully warm. The matrix-size bounds were [0,64], [4,49], and [4,4], with every execution building four entries and matching all 36 reference paths."
  IO.println "Two directions each predicted four cold reads. Shared memo propagation charged only seven total, in either order. Warming either of two singleton keys flipped which join needed a new read."

private def runAppendHistory {base : ClosedView k} {classify : Fin k → Nat} {w : Nat}
    (p : ClassDirectory.History base classify w) (stays : base.PreservesClasses classify) (edges : List (Edge k)) :
    Sigma (ClassDirectory.History base classify) :=
  edges.foldl (fun state edge => ⟨state.1+1,state.2.push stays edge⟩) ⟨w,p⟩

private def checkIndexedHistory : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let start := ClassDirectory.History.empty base Fin.val
  let two := (start.push stays (0,1)).push stays (1,0)
  let six := (((two.push stays (0,1)).push stays (2,2)).push stays (1,0)).push stays (0,1)
  let full := ((six.push stays (1,0)).push stays (0,1)).push stays (1,0)
  let cold : Index 8 9 := compile base [(0,1),(1,0),(0,1),(2,2),(1,0),(0,1),(1,0),(0,1),(1,0)]
  let memo : BridgeMemo base := SourceMemo.empty _
  let mut next := memo
  let mut session := ClassDirectory.History.Session.empty full
  for cut in List.finRange 10 do
    let access := session.cutAt cut stays next
    let parts := access.parts
    let joined := parts.connect stays
    let hit := access.next.cutAt cut stays memo
    unless hit.appends == 0 && hit.parts.suffix.scheduled == 0 &&
        (List.finRange (9-cut.val)).all (fun i => (List.finRange (9-cut.val)).all fun j =>
          hit.parts.suffix.directory.index.link i j == parts.suffix.directory.index.link i j) do
      throw (IO.userError "repeating one of the ten cuts changed the local suffix reader")
    unless (List.finRange cut.val).all (fun i =>
        parts.left.index.edges.get i == cold.edges.get ⟨i.val,by have h := i.isLt; have b := cut.isLt; omega⟩) &&
        (List.finRange (9-cut.val)).all (fun j =>
          parts.suffix.directory.index.edges.get j ==
            cold.edges.get ⟨cut.val+j.val,by have h := j.isLt; omega⟩) &&
        (List.finRange 9).all (fun i => (List.finRange 9).all fun j => joined.read i j == cold.link i j) do
      throw (IO.userError "indexed cut changed a physical endpoint or the original occurrence path")
    if cut.val == 0 then
      unless parts.suffix.reads == 2 && joined.scan.reads == 0 do
        throw (IO.userError "the all-right cut should read each physical key once")
    else
      unless parts.suffix.reads == 0 && joined.scan.reads == 0 do
        throw (IO.userError "a warm re-cut did not reuse all relevant physical keys")
    next := joined.scan.next
    session := hit.next
  unless session.size == 10 do
    throw (IO.userError "the session should have one entry per distinct cut")
  let wide := identityPorts (2^129)
  let wideStays := identity_classes (2^129)
  let wideStart := ClassDirectory.History.empty wide Fin.val
  let loops : List (Edge (2^129)) := (List.finRange 256).map fun j =>
    let port : Fin (2^129) := ⟨j.val,by have h := j.isLt; omega⟩
    (port,port)
  let long := runAppendHistory wideStart wideStays (loops ++ List.replicate 12 (0,0))
  if h : long.1 = 268 then
    let full := cast (congrArg (ClassDirectory.History wide Fin.val) h) long.2
    let cut := full.cutAt 256 wideStays (SourceMemo.empty _)
    let linked := cut.connect wideStays
    let shifted := full.cutAt 262 wideStays linked.scan.next
    let relinked := shifted.connect wideStays
    unless cut.suffix.scheduled == 132 && cut.suffix.reads == 1 && linked.scan.reads == 0 &&
        shifted.suffix.scheduled == 30 && shifted.suffix.reads == 0 && relinked.scan.reads == 0 &&
        linked.linkBits == 4 && relinked.linkBits == 4 &&
        linked.read 0 267 && linked.read 267 0 && !linked.read 1 267 &&
        relinked.read 0 267 && relinked.read 267 0 && !relinked.read 1 267 do
      throw (IO.userError "late cuts replayed the wrong suffix or failed to share its physical reads")
    let store := ClassDirectory.History.Session.empty full
    let saved := store.cutAt 256 wideStays (SourceMemo.empty _)
    let hit := saved.next.cutAt 256 wideStays (SourceMemo.empty _)
    unless saved.appends == 12 && saved.parts.suffix.reads == 1 &&
        hit.reused == 12 && hit.appends == 0 && hit.parts.suffix.scheduled == 0 &&
        hit.parts.suffix.reads == 0 && hit.parts.suffix.next.size == 0 && hit.next.size == 1 do
      throw (IO.userError "a complete interval cache hit replayed edges or required warm base reads")
    let warm := saved.parts.suffix.next
    let secondStart := hit.next.cutAt 262 wideStays warm
    let trimmed := secondStart.next.drop 262
    let rebuilt := trimmed.cutAt 262 wideStays warm
    unless secondStart.reused == 0 && secondStart.appends == 6 &&
        secondStart.next.size == 2 && secondStart.next.retainedWidth 256 == some 12 &&
        secondStart.next.retainedWidth 262 == some 6 && trimmed.size == 1 &&
        trimmed.retainedWidth 262 == none && rebuilt.appends == 6 &&
        secondStart.next.retainedWidth 262 == some 6 do
      throw (IO.userError "an independent cached start was overwritten or an eviction escaped its snapshot")
    let leftBranch := secondStart.next.advance wideStays (0,0)
    let rightBranch := secondStart.next.advance wideStays (1,0)
    let afterLeft := leftBranch.cutAt 256 wideStays warm
    let afterRight := rightBranch.cutAt 256 wideStays warm
    let leftView := afterLeft.parts.connect wideStays
    let rightView := afterRight.parts.connect wideStays
    let oldView := hit.parts.connect wideStays
    let caughtUp := (leftBranch.advance wideStays (0,0)).cutAt 256 wideStays warm
    unless caughtUp.reused == 12 && caughtUp.appends == 2 &&
        caughtUp.parts.suffix.scheduled == 50 && caughtUp.parts.suffix.reads == 0 do
      throw (IO.userError "catch-up should replay only the two missing edges")
    unless afterLeft.appends == 1 && afterRight.appends == 1 &&
        afterLeft.parts.suffix.scheduled == 24 && afterRight.parts.suffix.scheduled == 12 &&
        afterLeft.parts.suffix.reads == 0 && afterRight.parts.suffix.reads == 0 &&
        leftView.scan.reads == 0 && rightView.scan.reads == 1 &&
        afterLeft.next.retainedWidth 256 == some 13 && afterRight.next.retainedWidth 256 == some 13 &&
        secondStart.next.retainedWidth 256 == some 12 &&
        !oldView.read 1 267 && !leftView.read 1 268 && rightView.read 1 268 &&
        leftView.read 268 0 && rightView.read 268 0 do
      throw (IO.userError "sibling extensions failed to reuse the interval or confused their newest edges")
    let retainedCommon := secondStart.next.cutAt 262 wideStays warm
    let common := ClassDirectory.History.Cut.rightInterval (p := full) retainedCommon.parts
    let near := full.compileInterval 260 2 (by decide) wideStays warm
    let newer := full.compileInterval 261 1 (by decide) wideStays near.next
    let assembled := near.interval.join common wideStays newer.next
    let assembledNew := newer.interval.join common wideStays assembled.next
    let flat := full.compileInterval 260 8 (by decide) wideStays warm
    let flatNew := full.compileInterval 261 7 (by decide) wideStays flat.next
    unless retainedCommon.appends == 0 && retainedCommon.parts.suffix.scheduled == 0 &&
        near.scheduled == 2 && newer.scheduled == 0 && flat.scheduled == 56 && flatNew.scheduled == 42 &&
        assembled.reads == 0 && assembledNew.reads == 0 &&
        assembled.linkBits == 4 && assembledNew.linkBits == 4 &&
        (List.finRange 8).all (fun i => (List.finRange 8).all fun j =>
          assembled.interval.block.closure.reaches i j == flat.interval.block.closure.reaches i j) &&
        (List.finRange 7).all (fun i => (List.finRange 7).all fun j =>
          assembledNew.interval.block.closure.reaches i j == flatNew.interval.block.closure.reaches i j) do
      throw (IO.userError "overlapping suffixes did not reuse the common retained interval")
    let hierarchy := ClassDirectory.History.IntervalTree.build full 4 wideStays 192 64 (by decide) warm
    let selected := hierarchy.tree.query wideStays 5 50 (by decide) hierarchy.next
    let reference := full.compileInterval 197 50 (by decide) wideStays hierarchy.next
    unless hierarchy.tree.height == 4 && hierarchy.work.replayed == 64 && hierarchy.work.joins == 15 &&
        selected.work.replayed == 6 && selected.work.reusedOccurrences == 44 &&
        selected.work.visits ≤ 17 && selected.work.baseReads == 0 && selected.work.bridgeBits == 0 &&
        (List.finRange 50).all (fun i => (List.finRange 50).all fun j =>
          selected.interval.block.closure.reaches i j == reference.interval.block.closure.reaches i j) do
      throw (IO.userError "the balanced interval query did not restore the requested range")
    IO.println s!"A 50-edge request visited {selected.work.visits} nodes of a cached 64-edge hierarchy. It reused 44 occurrences, replayed six, and matched all 2500 direct path reads."
    IO.println "Two overlapping suffixes shared one retained six-occurrence block. Local replay used three appends instead of fifteen and 2 scheduled local probes instead of 98, with all 113 path reads matching."
    IO.println "A complete interval cache hit avoided all 12 appends and all 132 scheduled probes even with an empty physical memo."
    IO.println "Two sibling histories each resumed the cached interval with one append. A delayed refresh replayed exactly two edges. The siblings kept their distinct paths and unchanged ancestor snapshot."
    IO.println "A 268-occurrence history restored its 256-occurrence prefix by index. The 12-occurrence replay served 132 scheduled probes with one cold read, and bridge compilation needed no further reads."
    IO.println "Moving this cut six steps reused every physical read from the first cut."
  else
    throw (IO.userError "history stored the wrong number of prefix snapshots")
  IO.println "All ten cuts of an ordered history matched 90 cold endpoint reads and 810 cold path reads. The warm cuts needed no new physical reads."

private def checkIntervalReassociation : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let memo : BridgeMemo base := SourceMemo.empty _
  let root := ClassDirectory.History.empty base Fin.val
  let a := (root.push stays (0,1)).push stays (6,7)
  let b := (a.push stays (1,2)).push stays (5,6)
  let full := (((b.push stays (2,3)).push stays (3,5)).push stays (3,5)).push stays (7,0)
  let a := full.compileInterval 0 2 (by decide) stays memo
  let b := full.compileInterval 2 2 (by decide) stays a.next
  let saved := (ClassDirectory.History.Session.empty full).cutAt 4 stays b.next
  let c := ClassDirectory.History.Cut.rightInterval (p := full) saved.parts
  let ab := a.interval.join b.interval stays saved.parts.suffix.next
  let left := ab.interval.join c stays ab.next
  let bc := b.interval.join c stays left.next
  let right := a.interval.join bc.interval stays bc.next
  let fullCold : Index 8 8 := compile base [(0,1),(6,7),(1,2),(5,6),(2,3),(3,5),(3,5),(7,0)]
  let tailCold : Index 8 6 := compile base [(1,2),(5,6),(2,3),(3,5),(3,5),(7,0)]
  let agrees {w : Nat} (actual expected : Fin w → Fin w → Bool) : Bool :=
    (List.finRange w).all fun i => (List.finRange w).all fun j => actual i j == expected i j
  unless !a.interval.block.closure.reaches 0 1 && left.interval.block.closure.reaches 0 1 &&
      left.interval.block.closure.reaches 1 0 && bc.interval.block.closure.reaches 0 1 &&
      !bc.interval.block.closure.reaches 1 0 && bc.reads == 0 &&
      agrees left.interval.block.closure.reaches fullCold.link &&
      agrees right.interval.block.closure.reaches fullCold.link &&
      agrees bc.interval.block.closure.reaches tailCold.link do
    throw (IO.userError "rebracketing or sharing a compiled tail altered a directed round trip")
  let extended := full.push stays (5,0)
  let newEdge := extended.compileInterval 8 1 (by decide) stays right.next
  let advanced := (right.interval.advance stays (5,0)).join newEdge.interval stays newEdge.next
  unless agrees advanced.interval.block.closure.reaches extended.current.index.link do
    throw (IO.userError "advancing an already composite interval must preserve its old edges")
  IO.println "Two bracketings matched 128 cold full-range paths, and the shared-tail join matched 36 standalone paths. A route left the first interval and returned to a different original ordinal."

private def checkIntervalTree : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let memo : BridgeMemo base := SourceMemo.empty _
  let root := ClassDirectory.History.empty base Fin.val
  let a := (root.push stays (0,1)).push stays (6,7)
  let b := (a.push stays (1,2)).push stays (5,6)
  let full := (((b.push stays (2,3)).push stays (3,5)).push stays (3,5)).push stays (7,0)
  let odd := ClassDirectory.History.IntervalTree.build full 0 stays 0 7 (by decide) memo
  let hierarchy := ClassDirectory.History.IntervalTree.build full 2 stays 0 8 (by decide) memo
  let cached := hierarchy.tree.query stays 0 8 (by decide) (SourceMemo.empty _)
  let shifted := hierarchy.tree.query stays 1 6 (by decide) hierarchy.next
  unless odd.tree.height == 3 && odd.work.replayed == 7 && odd.work.joins == 6 &&
      hierarchy.tree.height == 2 && hierarchy.work.replayed == 8 && hierarchy.work.joins == 3 &&
      cached.work.visits == 1 && cached.work.reusedNodes == 1 &&
      cached.work.baseReads == 0 && cached.work.joins == 0 && cached.next.size == 0 &&
      shifted.work.bridgeBits > 0 do
    throw (IO.userError "preparation or range lookup reported surprising replay or bridge work")
  let mut checked := 0
  let mut pairs := 0
  for offset in List.finRange 9 do
    for count in List.finRange (9-offset.val) do
      let bound : offset.val+count.val ≤ 8 := by have lo := offset.isLt; have hi := count.isLt; omega
      let found := hierarchy.tree.query stays offset.val count.val bound hierarchy.next
      let ref := full.compileInterval offset.val count.val bound stays hierarchy.next
      unless found.work.reusedOccurrences+found.work.replayed == count.val &&
          found.work.visits ≤ 1+4*hierarchy.tree.height && found.work.replayed ≤ 4 &&
          (List.finRange count.val).all (fun i =>
            found.interval.block.ports.edge i == ref.interval.block.ports.edge i &&
            (List.finRange count.val).all fun j =>
              found.interval.block.closure.reaches i j == ref.interval.block.closure.reaches i j) do
        throw (IO.userError "the automatic range cover changed an endpoint or a path")
      checked := checked+1
      pairs := pairs+count.val*count.val
  IO.println s!"The hierarchy matched {checked} ranges, including empty ranges, and all {pairs} direct path reads. A shifted range compiled {shifted.work.bridgeBits} additional bridge bits."

private structure ForestRun (base : ClosedView k) where
  result : Sigma (OccurrenceForest base)
  memo : BridgeMemo base
  joins : Nat

private def runForest (base : ClosedView k) {tag : Fin k → Nat} (stays : base.PreservesClasses tag)
    (edges : List (Edge k)) : ForestRun base :=
  edges.foldl (fun state edge =>
    let added := state.result.2.push edge stays state.memo
    ⟨⟨state.result.1+1,added.forestNext⟩,added.next,state.joins+added.work.joins⟩)
    ⟨⟨0,OccurrenceForest.empty base⟩,SourceMemo.empty _,0⟩

private def checkForestWindows {k n : Nat} {base : ClosedView k} (forest : OccurrenceForest base n)
    (reference : Vector (Edge k) n) {tag : Fin k → Nat} (stays : base.PreservesClasses tag)
    (memo : BridgeMemo base) : IO (Nat × Nat) := do
  let mut tested := 0
  let mut pairs := 0
  for offset in List.finRange (n+1) do
    for count in List.finRange (n+1-offset.val) do
      let bound : offset.val+count.val ≤ n := by have lo := offset.isLt; have hi := count.isLt; omega
      let directory := forest.windowPorts offset.val count.val bound
      let selected := forest.compileWindow offset.val count.val bound stays memo
      let raw := List.ofFn (fun j : Fin count.val =>
        reference.get ⟨offset.val+j.val,by have slot := j.isLt; omega⟩)
      let coldIndex : Index k count.val := cast (congrArg (Index k) (by simp [raw])) (compile base raw)
      let window := selected.result.aligned.block
      unless decide (directory.work = selected.result.work.geometry) &&
          directory.aligned.ports.startPorts == window.ports.startPorts &&
          directory.aligned.ports.endPorts == window.ports.endPorts &&
          selected.result.work.rootVisits ≤ forest.rootCount &&
          selected.result.work.treeVisits ≤ forest.rootCount+4*n.log2 &&
          selected.result.work.joins+(if count.val == 0 then 0 else 1) == selected.result.work.reusedBlocks &&
          (List.finRange count.val).all (fun i =>
            directory.aligned.ports.edge i == coldIndex.edges.get i && window.ports.edge i == coldIndex.edges.get i &&
            (List.finRange count.val).all fun j => window.closure.reaches i j == coldIndex.link i j) do
        throw (IO.userError s!"forest window changed a path or occurrence at [{offset.val}, {offset.val+count.val})")
      tested := tested+1
      pairs := pairs+count.val*count.val
  pure (tested,pairs)

private def checkIntervalForest : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let original : List (Edge 8) := [(0,1),(6,7),(1,2),(5,6),(2,3),(3,5),(3,5)]
  let grown := runForest base stays original
  if h : grown.result.1 = 7 then
    let old := cast (congrArg (OccurrenceForest base) h) grown.result.2
    let last := old.push (7,0) stays grown.memo
    let before := old.compileWhole stays grown.memo
    let after := last.forestNext.compileWhole stays last.next
    let ref : Index 8 7 := compile base original
    let newRef : Index 8 8 := by
      simpa [original] using (compile base (original ++ [(7,0)]))
    let agrees {w : Nat} (read expected : Fin w → Fin w → Bool) :=
      (List.finRange w).all fun i => (List.finRange w).all fun j => read i j == expected i j
    unless old.edges == original && last.forestNext.edges == original ++ [(7,0)] &&
        old.ranks == [0,1,2] && last.forestNext.ranks == [3] &&
        grown.joins == 4 && last.work.joins == 3 && before.work.joins == 2 && after.work.joins == 0 &&
        agrees before.block.closure.reaches ref.link && agrees after.block.closure.reaches newRef.link &&
        !before.block.closure.reaches 1 0 && after.block.closure.reaches 1 0 do
      throw (IO.userError "online carries changed the original occurrence order or directed closure")
    let (oldRanges,oldPairs) ← checkForestWindows old ref.edges stays grown.memo
    let (newRanges,newPairs) ← checkForestWindows last.forestNext newRef.edges stays last.next
    let middle := old.compileWindow 1 6 (by decide) stays grown.memo
    let cropped := last.forestNext.compileWindow 0 7 (by decide) stays last.next
    unless middle.result.work.bridgeBits > 0 && middle.result.work.reusedBlocks == 4 &&
        !cropped.result.aligned.block.closure.reaches 1 0 &&
        after.block.closure.reaches 1 0 do
      throw (IO.userError "cross-root windows missed their bridges or took paths through discarded occurrences")
    let retained := old.compileWindowCached 1 6 (by decide) stays grown.memo old.emptyWindowCache
    let advanced := last.advanceCache retained.cache
    let replay := last.forestNext.compileWindowCached 1 6 (by decide) stays last.next advanced
    let oldFull := last.forestNext.compileWindow 0 8 (by decide) stays last.next
    let withCycle := advanced.record oldFull.result.aligned
    let noCycle := last.forestNext.compileWindowCached 0 7 (by decide) stays last.next withCycle
    unless retained.cache.contains 1 6 && advanced.contains 1 6 &&
        replay.window.result.work.joinCacheHits == 1 && replay.window.result.work.joins == 0 &&
        agrees replay.window.result.aligned.block.closure.reaches middle.result.aligned.block.closure.reaches &&
        withCycle.contains 0 8 && !withCycle.contains 0 7 &&
        !noCycle.window.result.aligned.block.closure.reaches 1 0 &&
        oldFull.result.aligned.block.closure.reaches 1 0 do
      throw (IO.userError "the window cache disagreed after a carry or reused an out-of-window cycle")
    IO.println s!"Directory-only windows matched {oldRanges+newRanges} compiled ranges and structural counts. The compiled windows matched {oldPairs+newPairs} cold path reads, including empty windows. One crossing query rebuilt {middle.result.work.bridgeBits} bridge bits."
  else
    throw (IO.userError "the seven-occurrence forest has the wrong width")
  let wide := identityPorts (2^129)
  let wideStays := identity_classes (2^129)
  let loops : List (Edge (2^129)) := (List.finRange 255).map fun i =>
    let port : Fin (2^129) := ⟨i.val,by have bound := i.isLt; omega⟩
    (port,port)
  let built := runForest wide wideStays loops
  if h : built.result.1 = 255 then
    let old := cast (congrArg (OccurrenceForest wide) h) built.result.2
    let distinct := old.push (255,255) wideStays built.memo
    let repeated := old.push (0,0) wideStays built.memo
    let left := distinct.forestNext.compileWhole wideStays distinct.next
    let right := repeated.forestNext.compileWhole wideStays repeated.next
    let earlier := old.findAligned 0 128 (by decide)
    let later := repeated.forestNext.findAligned 0 128 (by decide)
    unless old.ranks == List.range 8 && built.joins == 247 &&
        distinct.forestNext.ranks == [8] && repeated.forestNext.ranks == [8] &&
        distinct.work.joins == 8 && repeated.work.joins == 8 &&
        distinct.work.baseReads == 0 && distinct.work.bridgeBits == 0 &&
        repeated.work.baseReads == 1 && repeated.work.bridgeBits == 4 &&
        built.memo.size == 0 && left.work.joins == 0 && right.work.joins == 0 &&
        !left.block.closure.reaches 0 255 && right.block.closure.reaches 0 255 &&
        right.block.closure.reaches 255 0 &&
        (old.findAligned 127 2 (by decide)).isNone do
      throw (IO.userError "the carry at 255 confused the sibling histories or their bridge costs")
    match earlier,later with
    | some a,some b =>
      unless a.block.ports.edge 127 == b.block.ports.edge 127 &&
          (b.block.ports.edge 127).1 == 127 && !b.block.closure.reaches 0 1 do
        throw (IO.userError "a retained child block changed after the carry")
    | _,_ => throw (IO.userError "the retained 128-occurrence subtree was not located")
    let directory := old.windowPorts 5 230 (by decide)
    let spanning := old.compileWindow 5 230 (by decide) wideStays built.memo
    let window := spanning.result.aligned.block
    let allPorts := (List.finRange 230).all fun i => (window.ports.edge i).1.val == 5+i.val
    unless decide (directory.work = spanning.result.work.geometry) &&
        directory.aligned.ports.startPorts == window.ports.startPorts &&
        directory.aligned.ports.endPorts == window.ports.endPorts &&
        spanning.result.work.rootVisits == 8 && spanning.result.work.reusedBlocks == 11 &&
        spanning.result.work.joins == 10 && spanning.result.work.baseReads == 0 &&
        spanning.result.work.bridgeBits == 0 && allPorts &&
        window.closure.reaches 0 0 && window.closure.reaches 229 229 &&
        !window.closure.reaches 0 229 && !window.closure.reaches 229 0 do
      throw (IO.userError "the wide window did not reuse the canonical forest fragments")
    IO.println s!"A 230-occurrence window in the 255-occurrence forest visited {spanning.result.work.rootVisits} roots and {spanning.result.work.treeVisits} tree nodes. It reused {spanning.result.work.reusedBlocks} blocks without replaying occurrences."
  else
    throw (IO.userError "the wide forest has the wrong width")
  IO.println "Two online histories matched 113 cold path reads through a carry. At width 255 both sibling appends made eight merges. Distinct ports needed no reads or bridge bits, while a repeated port needed one read and four bits."
  IO.println "The original 128-occurrence subtree remained available by aligned lookup in the extended history."

private def checkForecastedCut {k n offset a b : Nat} {base : ClosedView k}
    {forest : OccurrenceForest base n} (cut : forest.WindowSplit offset a b) (fits : offset+a+b ≤ n)
    {classify : Fin k → Nat} (stays : base.PreservesClasses classify) (memo : BridgeMemo base)
    (expectedReads expectedBits : Nat) : IO Unit := do
  let forecast := cut.forecast classify memo
  let left := (forest.compileWindow offset a (by omega) stays memo).result.aligned
  let right := (forest.compileWindow (offset+a) b fits stays memo).result.aligned
  let joined := left.block.join right.block stays memo
  let reference := forest.compileWindow offset (a+b) (by omega) stays memo
  let expected := reference.result.aligned.block
  let actual := (left.stitch right joined).block
  unless forecast.baseReads == expectedReads && joined.scan.reads == expectedReads &&
      joined.linkBits == expectedBits && forecast.minBits ≤ joined.linkBits && joined.linkBits ≤ forecast.maxBits &&
      (List.finRange (a+b)).all (fun i => actual.ports.edge i == expected.ports.edge i &&
        (List.finRange (a+b)).all fun j => actual.closure.reaches i j == expected.closure.reaches i j) do
    throw (IO.userError s!"the forecast or final paths disagree at cut {offset+a}")

private def checkDirectoryCut : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let built := runForest base stays [(2,2),(0,0),(0,0),(0,0),(1,1),(1,1),(1,1),(3,3),(3,3),(4,4)]
  if h : built.result.1 = 10 then
    let forest := cast (congrArg (OccurrenceForest base) h) built.result.2
    let memo : BridgeMemo base := SourceMemo.empty _
    let first := forest.windowSplit 1 3 5 (by decide)
    let second := forest.windowSplit 1 4 4 (by decide)
    let predictedFirst := first.forecast Fin.val memo
    let predictedSecond := second.forecast Fin.val memo
    unless first.left.aligned.ports.startPorts == [0] && first.right.aligned.ports.startPorts == [1,3] &&
        second.left.aligned.ports.startPorts == [0,1] && second.right.aligned.ports.startPorts == [1,3] &&
        predictedFirst.candidates == 0 && predictedSecond.candidates == 2 &&
        predictedFirst.maxBits == 0 && predictedSecond.maxBits == 4 do
      throw (IO.userError "directory-only forecasts did not distinguish the two cuts")
    checkForecastedCut first (by decide) stays memo 0 0
    checkForecastedCut second (by decide) stays memo 1 4
    IO.println "Two directory-only cuts of the same eight-occurrence window forecast zero versus one physical read and zero versus four maximum matrix entries. Their 128 path reads agreed."
  else
    throw (IO.userError "the directory cut fixture has the wrong width")

private theorem matrixBits_depend_on_bracketing :
    let base := identityPorts 2
    let stays := identity_classes 2
    let empty := ClassDirectory.empty base Fin.val
    let left := empty.push stays (0,0)
    let right := empty.push stays (1,1)
    let a := JoinPlan.leaf (left.push stays (1,1)).occurrenceBlock
    let b := JoinPlan.leaf left.occurrenceBlock
    let c := JoinPlan.leaf right.occurrenceBlock
    ((a.join b).join c).matrixBits Fin.val = 8 ∧ (a.join (b.join c)).matrixBits Fin.val = 16 := by
  decide

private theorem forcing_cached_pair_can_increase_minimum :
    let base := identityPorts 2
    let stays := identity_classes 2
    let empty := ClassDirectory.empty base Fin.val
    let left := empty.push stays (0,0)
    let right := empty.push stays (1,1)
    let a := (left.push stays (1,1)).occurrenceBlock
    let b := left.occurrenceBlock
    let c := right.occurrenceBlock
    let bc := (b.join c stays (SourceMemo.empty _)).block
    let fine := JoinPlan.minimizeMatrices (#v[⟨2,a⟩,⟨1,b⟩,⟨1,c⟩] : Vector (JoinPlan.Leaf base) 3) Fin.val
    let coarse := JoinPlan.minimizeMatrices (#v[⟨2,a⟩,⟨2,bc⟩] : Vector (JoinPlan.Leaf base) 2) Fin.val
    fine.value ≤ 8 ∧ coarse.value = 16 := by
  intro base stays empty left right a b c bc fine coarse
  let challenger := ((JoinPlan.leaf a).join (.leaf b)).join (.leaf c)
  let forced := (JoinPlan.leaf a).join (.leaf bc)
  have cheap : challenger.matrixBits Fin.val = 8 := by decide
  have expensive : forced.matrixBits Fin.val = 16 := by decide
  have forcedOrder : forced.inventory = coarse.plan.inventory := by
    rw [coarse.ordered]
    rfl
  constructor
  · exact cheap ▸ fine.minimal challenger rfl
  · exact coarse.exactCost.trans ((forced.matrixBits_two_slots coarse.plan forcedOrder rfl).symm.trans expensive)

private def enumerateBracketingCosts (price : Nat → Nat → Nat → Nat) (available : Nat → Nat → Bool)
    (start : Nat) : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | size+2 =>
    (if available start (size+2) then [0] else []) ++
      ((List.finRange (size+1)).flatMap fun cut =>
        let left := cut.val+1
        let right := size+1-cut.val
        (enumerateBracketingCosts price available start left).flatMap fun a =>
          (enumerateBracketingCosts price available (start+left) right).map fun b => a+b+price start left right)
termination_by total => total
decreasing_by all_goals have := cut.isLt; omega

private def checkBracketingMinimum : IO Unit := do
  for size in List.finRange 8 do
    for seed in List.finRange 7 do
      let price (offset left right : Nat) := (offset*13 + left^2*7 + right^2*11 + seed.val*10) % (7+seed.val)
      let available (start count : Nat) := (start+2*count+seed.val) % 5 == 0
      let chosen := IntervalBracketing.minimize price size.val
      let mixed := IntervalCover.minimize (allowed := fun start count => available start count = true) price
        (fun _ _ => inferInstance) size.val
      unless (enumerateBracketingCosts price (fun _ _ => false) 0 (size.val+1)).min? == some chosen.value &&
          (enumerateBracketingCosts price available 0 (size.val+1)).min? == some mixed.value do
        throw (IO.userError s!"interval bracketing disagreed with enumeration for {size.val+1} slots")
  IO.println "All 56 small price tables agreed with exhaustive ordered bracketing, both with and without optional cached spans."

private def checkJoinPlan : IO Unit := do
  checkBracketingMinimum
  let base := identityPorts (2^129)
  let stays := identity_classes (2^129)
  let built := runForest base stays [(0,0),(1,1),(2,2),(2,2),(0,0),(2,2),(1,1),(2,2)]
  if h : built.result.1 = 8 then
    let forest := cast (congrArg (OccurrenceForest base) h) built.result.2
    match forest.findAligned 0 4 (by decide),forest.findAligned 4 2 (by decide),forest.findAligned 6 2 (by decide) with
    | some first,some middle,some last =>
      let a := JoinPlan.leaf first.block
      let b := JoinPlan.leaf middle.block
      let c := JoinPlan.leaf last.block
      let left := (a.join b).join c
      let right := a.join (b.join c)
      let leaves : Vector (JoinPlan.Leaf base) 3 := #v[⟨4,first.block⟩,⟨2,middle.block⟩,⟨2,last.block⟩]
      let keys : List (Edge (2^129)) := [(0,0),(1,1),(2,2)]
      unless (left.footprint Fin.val).toList == keys && (right.footprint Fin.val).toList == keys &&
          (left.probeKeys Fin.val).length == 8 && (right.probeKeys Fin.val).length == 8 do
        throw (IO.userError "one association lost a requested key or counted a direction twice")
      let memo : BridgeMemo base := SourceMemo.empty _
      let full := (forest.compileWindow 0 8 (by decide) stays built.memo).result.aligned
      let reference := full.block
      let aDir := JoinPlan.Aligned.ofBlock (whole := fun _ => forest.edges) first
      let bDir := JoinPlan.Aligned.ofBlock (whole := fun _ => forest.edges) middle
      let cDir := JoinPlan.Aligned.ofBlock (whole := fun _ => forest.edges) last
      let leftDir := (aDir.stitch bDir).stitch cDir
      let rightDir := aDir.stitch (bDir.stitch cDir)
      let before := (forest.compileWindow 0 6 (by decide) stays built.memo).result.aligned
      let after := (forest.compileWindow 4 4 (by decide) stays built.memo).result.aligned
      let cache := forest.emptyWindowCache
      let leftReused := leftDir.reuseCached (cache.record before)
      let rightReused := rightDir.reuseCached (cache.record after)
      let allReused := leftDir.reuseCached ((cache.record before).record full)
      let noneReused := leftDir.reuseCached cache
      unless leftReused.visits == 2 && leftReused.hits == 1 &&
          rightReused.visits == 2 && rightReused.hits == 1 &&
          allReused.visits == 1 && allReused.hits == 1 &&
          noneReused.visits == 2 && noneReused.hits == 0 do
        throw (IO.userError "cache pruning visited the wrong joins")
      unless (leftReused.reduced.footprint Fin.val).toList == [(1,1),(2,2)] &&
          (rightReused.reduced.footprint Fin.val).toList == keys &&
          (allReused.reduced.footprint Fin.val).isEmpty do
        throw (IO.userError "cache pruning removed a shared surviving key or retained an unused key")
      for (candidate,joins,reads,bits) in
          [(leftReused.reduced,1,2,16),(rightReused.reduced,1,3,36),
            (allReused.reduced,0,0,0),(noneReused.reduced,2,3,32)] do
        let reused := candidate.compile stays memo
        unless reused.work.joins == joins && reused.work.baseReads == reads && reused.work.bridgeBits == bits &&
            (List.finRange 8).all (fun i => reused.block.ports.edge i == reference.ports.edge i &&
              (List.finRange 8).all fun j => reused.block.closure.reaches i j == reference.closure.reaches i j) do
          throw (IO.userError "a reused join plan changed work, endpoint order, or reachability")
      IO.println "Exact subtree hits removed one of three cold keys on the left. On the right the removed join's key was still requested above it. A cached root took one lookup and no joins. All 256 path reads matched."
      let empty := JoinPlan.CacheOffers.empty leaves
      let same : right.inventory = leaves.toList := rfl
      let leftOffer : Option (JoinPlan.CacheOffer leaves 0 2) :=
        JoinPlan.CacheOffer.fromCache (aDir.stitch bDir) (by rfl) (cache.record before)
      let rightOffer : Option (JoinPlan.CacheOffer leaves 1 2) :=
        JoinPlan.CacheOffer.fromCache (bDir.stitch cDir) (by rfl) (cache.record after)
      let rootOffer : Option (JoinPlan.CacheOffer leaves 0 3) :=
        JoinPlan.CacheOffer.fromCache rightDir (by rfl) (cache.record full)
      unless leftOffer.isSome && rightOffer.isSome && rootOffer.isSome do
        throw (IO.userError "a recorded aligned offer was unavailable")
      for (offers,bits,selectedReads,pricingReads) in
          [(empty,32,3,3),(empty.withEntry 1 2 rightOffer,32,3,3),(empty.withEntry 0 2 leftOffer,16,2,3),
            ((empty.withEntry 1 2 rightOffer).withEntry 0 2 leftOffer,16,2,3),
            (empty.withEntry 0 3 rootOffer,0,0,0)] do
        let prepared := JoinPlan.prepareMixed leaves Fin.val offers right same memo
        let chosen := prepared.minimum.result.plan
        let compiled := chosen.compile stays prepared.next
        unless prepared.reads == pricingReads && chosen.forecastReads Fin.val memo == selectedReads &&
            prepared.minimum.value == bits && compiled.work.bridgeBits == bits && compiled.work.baseReads == 0 do
          throw (IO.userError s!"mixed planning selected the wrong matrix or read budget for expected {bits} entries")
        if width : prepared.minimum.result.width = 8 then
          let actual := cast (congrArg (OccurrenceBlock base) width) compiled.block
          unless (List.finRange 8).all (fun i => actual.ports.edge i == reference.ports.edge i &&
              (List.finRange 8).all fun j => actual.closure.reaches i j == reference.closure.reaches i j) do
            throw (IO.userError "mixed planning displaced an edge or altered a path")
        else
          throw (IO.userError "mixed planning changed the width")
      IO.println "Five cache snapshots chose 32, 32, 16, 16, and zero matrix entries. The right-only offer was declined. All 320 path reads matched. The exact selected cold budgets were 3, 3, 2, 2, and zero. Common prewarming used three reads per root miss and zero on a root hit."
      for (starting,reads) in [(memo,3),((memo.batch [(2,2)]).next,2),((memo.batch keys).next,0)] do
        let older := left.compile stays starting
        let newer := right.compile stays starting
        unless left.forecastReads Fin.val starting == reads && right.forecastReads Fin.val starting == reads &&
            older.work.baseReads == reads && newer.work.baseReads == reads &&
            older.work.joins == 2 && newer.work.joins == 2 &&
            older.work.bridgeBits == 32 && newer.work.bridgeBits == 40 &&
            (List.finRange 8).all (fun i => older.block.ports.edge i == reference.ports.edge i &&
              newer.block.ports.edge i == reference.ports.edge i &&
              (List.finRange 8).all fun j => older.block.closure.reaches i j == reference.closure.reaches i j &&
                newer.block.closure.reaches i j == reference.closure.reaches i j) do
          throw (IO.userError "join plan execution disagreed with the key forecast, matrix count, or reference")
        let optimized := right.optimizeMatrices leaves (by
          simp only [right,a,b,c,leaves,JoinPlan.inventory,List.cons_append,List.nil_append]) Fin.val starting
        let prepared := optimized.1.plan.compile stays optimized.2.1
        unless optimized.1.value == min older.work.bridgeBits newer.work.bridgeBits &&
            optimized.2.2 == reads && prepared.work.baseReads == 0 && prepared.work.bridgeBits == 32 do
          throw (IO.userError "optimizing the parentheses changed the cold budget or missed the matrix minimum")
        if hWidth : optimized.1.width = 8 then
          let block := cast (congrArg (OccurrenceBlock base) hWidth) prepared.block
          unless (List.finRange 8).all (fun i => block.ports.edge i == reference.ports.edge i &&
              (List.finRange 8).all fun j => block.closure.reaches i j == reference.closure.reaches i j) do
            throw (IO.userError "optimizing the parentheses changed the original order or a path")
        else
          throw (IO.userError "optimizing the parentheses changed the width")
      IO.println "Three retained windows used eight directional probes in two associations. Both footprints had three distinct keys and predicted three, two, and zero physical reads. The compiled matrices used 32 versus 40 entries and all 384 path reads matched."
      IO.println "The dynamic program selected 32 entries over the 40-entry baseline in every cache state. It paid for each missing key during pricing, and the chosen execution used zero new physical reads. All 192 optimized path reads matched."
    | _,_,_ => throw (IO.userError "the expected aligned leaves were unavailable")
  else
    throw (IO.userError "the join plan fixture has the wrong width")

private def checkBoundedPricing : IO Unit := do
  let base := identityPorts (2^129)
  let stays := identity_classes (2^129)
  let fixture := [(1,1),(2,2),(0,0),(2,2),(0,0),(1,1),(2,2),(2,2)]
  let built := runForest base stays fixture
  if h : built.result.1 = 8 then
    let forest := cast (congrArg (OccurrenceForest base) h) built.result.2
    match forest.findAligned 0 2 (by decide),forest.findAligned 2 2 (by decide),forest.findAligned 4 4 (by decide) with
    | some a,some b,some c =>
      let first := JoinPlan.Aligned.ofBlock (whole := fun _ => forest.edges) a
      let second := JoinPlan.Aligned.ofBlock (whole := fun _ => forest.edges) b
      let third := JoinPlan.Aligned.ofBlock (whole := fun _ => forest.edges) c
      let baseline := ((first.stitch second).stitch third).plan
      let leaves : Vector (JoinPlan.Leaf base) 3 := #v[⟨2,a.block⟩,⟨2,b.block⟩,⟨4,c.block⟩]
      let same : baseline.inventory = leaves.toList := rfl
      let cached := (forest.compileWindow 2 6 (by decide) stays built.memo).result.aligned
      let entry : Option (JoinPlan.CacheOffer leaves 1 2) :=
        JoinPlan.CacheOffer.fromCache (second.stitch third) (by rfl) (forest.emptyWindowCache.record cached)
      let offers := (JoinPlan.CacheOffers.empty leaves).withEntry 1 2 entry
      let cold : BridgeMemo base := SourceMemo.empty _
      let warm := (cold.batch [(1,1),(2,2)]).next
      let ref := (forest.compileWindow 0 8 (by decide) stays built.memo).result.aligned.block
      let table := JoinPlan.spanProbeTable leaves Fin.val
      let prices := JoinPlan.matrixPrices leaves Fin.val
      let coldBounds := JoinPlan.mixedBounds table prices offers cold
      let warmBounds := JoinPlan.mixedBounds table prices offers warm
      unless entry.isSome && coldBounds.lower == 0 && coldBounds.upper == 16 &&
          warmBounds.lower == 16 && warmBounds.upper == 16 do
        throw (IO.userError "pricing bounds did not close after the two relevant keys were known")
      let full := JoinPlan.prepareMixed leaves Fin.val offers baseline same cold
      unless full.reads == 3 && full.minimum.value == 16 do
        throw (IO.userError "the full prewarm fixture had the wrong budget or optimal matrix")
      for (memo,fuel,pricing,steps,fallback) in
          [(cold,0,3,0,true),(cold,1,3,1,true),(cold,2,2,2,false),(warm,0,0,0,false)] do
        let prepared := JoinPlan.prepareBoundedMixed leaves Fin.val offers baseline same fuel memo
        let result := prepared.minimum.result
        let actual := result.plan.compile stays prepared.next
        unless prepared.pricedReads == pricing && prepared.refinements == steps && prepared.fallback == fallback &&
            prepared.remainingReads == 0 && actual.work.baseReads == 0 && actual.work.bridgeBits == full.minimum.value do
          throw (IO.userError s!"bounded pricing reported an unexpected result at limit {fuel} and cache size {memo.size}")
        let (reused,refreshed,splits,early) := [(0,0,0,0),(5,1,1,1),(8,4,4,1)][steps]!
        unless prepared.patchWork.reused == reused && prepared.patchWork.refreshed == refreshed &&
            prepared.patchWork.splitPrices == splits && prepared.patchWork.visited == refreshed && prepared.patchWork.early == early do
          throw (IO.userError s!"unexpected work at limit {fuel}: {repr prepared.patchWork}")
        if width : result.width = 8 then
          let block := cast (congrArg (OccurrenceBlock base) width) actual.block
          unless (List.finRange 8).all (fun i => block.ports.edge i == ref.ports.edge i &&
              (List.finRange 8).all fun j => block.closure.reaches i j == ref.closure.reaches i j) do
            throw (IO.userError "bounded pricing changed an occurrence or path")
        else
          throw (IO.userError "bounded pricing changed the width")
      IO.println "Adaptive pricing closed [0,16] after two physical reads and avoided the remaining baseline key. The two sparse updates evaluated four split prices across the lower chart. A warm input closed [16,16] with zero reads. Two forced fallbacks kept the baseline total of three reads. All 256 paths matched."
    | _,_,_ => throw (IO.userError "bounded pricing could not locate its aligned leaf slots")
  else
    throw (IO.userError "the bounded pricing fixture has the wrong width")

private def checkSparsePricePatch : IO Unit := do
  let base := identityPorts (2^129)
  let classify (_ : Fin (2^129)) : Nat := 0
  let directory := ClassDirectory.empty base classify
  have stays : base.PreservesClasses classify := fun _ _ _ => rfl
  let leaves : Vector (JoinPlan.Leaf base) 8 := Vector.ofFn fun i =>
    let port : Fin (2^129) := ⟨i.val,by have small := i.isLt; omega⟩
    ⟨1,(directory.push stays (port,port)).occurrenceBlock⟩
  let offers := JoinPlan.CacheOffers.empty leaves
  let table := JoinPlan.spanProbeTable leaves classify
  let prices := JoinPlan.matrixPrices leaves classify
  let cold : BridgeMemo base := SourceMemo.empty _
  let charts := JoinPlan.BoundCharts.build table offers cold
  let key : Edge (2^129) := (0,7)
  let probe := cold.batch [key]
  let (updated,work) := charts.advance key probe rfl
  let incremental := updated.bounds prices
  let rebuilt := JoinPlan.BoundCharts.buildDirect table offers probe.next
  let fresh := rebuilt.bounds prices
  let sameCells := (List.finRange 8).all fun d =>
    (List.finRange (8-d.val)).all fun s =>
      (updated.lower.get d s).value == (rebuilt.lower.get d s).value &&
      (updated.upper.get d s).value == (rebuilt.upper.get d s).value
  unless probe.values == [false] && work.reused == 35 && work.refreshed == 1 && work.splitPrices == 7 &&
      work.visited == 1 && sameCells && incremental.lower == fresh.lower && incremental.upper == fresh.upper &&
      charts.lower.root.value == updated.lower.root.value do
    throw (IO.userError "the sparse false-key update disagreed with a fresh chart or visited extra cells")
  let loop : Edge (2^129) := (3,3)
  let loopProbe := probe.next.batch [loop]
  let (loopCharts,loopWork) := updated.advance loop loopProbe rfl
  let loopFresh := JoinPlan.BoundCharts.buildDirect table offers loopProbe.next
  unless loopProbe.values == [true] && loopWork.reused == 36 && loopWork.visited == 0 &&
      loopWork.refreshed == 0 && loopWork.splitPrices == 0 &&
      loopCharts.lower.root.value == loopFresh.lower.root.value &&
      loopCharts.upper.root.value == loopFresh.upper.root.value do
    throw (IO.userError "a physical endpoint pair confined to one slot should affect no cut")
  IO.println "The (0,7) update scheduled one of 36 interval cells and evaluated seven root cuts. Every cell in both charts agreed with rebuilding. The (3,3) true read was confined to one slot and scheduled no cells."

private def checkRisingPriceShortcut : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let empty := ClassDirectory.empty base Fin.val
  let leaf (p : Fin 8) : JoinPlan.Leaf base := ⟨1,(empty.push stays (p,p)).occurrenceBlock⟩
  let leaves : Vector (JoinPlan.Leaf base) 8 := #v[leaf 0,leaf 1,leaf 2,leaf 3,leaf 4,leaf 5,leaf 6,leaf 1]
  let first := (((empty.push stays (1,1)).push stays (2,2)).push stays (3,3)).push stays (4,4)
  let cached := ((first.push stays (5,5)).push stays (6,6)).push stays (1,1)
  let offer : JoinPlan.CacheOffer leaves 1 7 := ⟨7,cached.occurrenceBlock,rfl⟩
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let original := JoinPlan.CacheOffers.empty leaves
  let cachedOffers := original.withEntry 1 7 (some offer)
  let cold : BridgeMemo base := SourceMemo.empty _
  let key : Edge 8 := (1,1)
  let probe := cold.batch [key]
  let opaqueOffers := JoinPlan.CacheOffers.ofFn original.lookup
  for (offers,early,priced,expected) in [(cachedOffers,1,1,0),(original,2,2,4),(opaqueOffers,0,13,4)] do
    let old := JoinPlan.BoundCharts.build table offers cold
    let (next,work) := old.advance key probe rfl
    let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
    unless work.early == early && work.splitPrices == priced && work.visited == 2 &&
        next.lower.root.value == expected &&
        (List.finRange 8).all (fun d => (List.finRange (8-d.val)).all fun s =>
          (next.lower.get d s).value == (reference.lower.get d s).value &&
          (next.upper.get d s).value == (reference.upper.get d s).value) do
      throw (IO.userError s!"old cut witness failed to match the rebuilt chart: {repr work}")
  IO.println "The old root cut certified the unchanged minimum after one pricing with a cached right child. With no cached child and capacity one, the proved premium made both affected cells stop after one cut even though the root rose to four. An arbitrary lookup used the full-width capacity and evaluated all thirteen cuts."

private def checkRisingPricePremium : IO Unit := do
  let diagonal := identityPorts 1
  let stays := identity_classes 1
  let leaf := (ClassDirectory.empty diagonal Fin.val |>.push stays (0,0)).occurrenceBlock
  let leaves : Vector (JoinPlan.Leaf diagonal) 16 := Vector.replicate 16 ⟨1,leaf⟩
  let offers := JoinPlan.CacheOffers.empty leaves
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let cold : BridgeMemo diagonal := SourceMemo.empty _
  let charts := JoinPlan.BoundCharts.build table offers cold
  let probe := cold.batch [(0,0)]
  let (next,work) := charts.advance (0,0) probe rfl
  let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
  unless work.visited == 120 && work.early == 105 && work.splitPrices == 120 && next.lower.root.value == 60 &&
      (List.finRange 16).all (fun d => (List.finRange (16-d.val)).all fun s =>
        (next.lower.get d s).value == 4*d.val &&
        (next.lower.get d s).value == (reference.lower.get d s).value) do
    throw (IO.userError s!"the repeated-pair premium did not certify every eligible cut: {repr work}")
  let leaves : Vector (JoinPlan.Leaf diagonal) 4 := Vector.replicate 4 ⟨1,leaf⟩
  let pair := ((ClassDirectory.empty diagonal Fin.val |>.push stays (0,0)).push stays (0,0)).occurrenceBlock
  let leftOffer : JoinPlan.CacheOffer leaves 0 2 := ⟨2,pair,rfl⟩
  let rightOffer : JoinPlan.CacheOffer leaves 2 2 := ⟨2,pair,rfl⟩
  let offers := ((JoinPlan.CacheOffers.empty leaves).withEntry 0 2 (some leftOffer)).withEntry 2 2 (some rightOffer)
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let charts := JoinPlan.BoundCharts.build table offers cold
  let (next,work) := charts.advance (0,0) probe rfl
  let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
  unless offers.atomCap == 2 && work.visited == 6 && work.early == 1 && work.splitPrices == 7 &&
      next.lower.root.value == 4 &&
      (List.finRange 4).all (fun d => (List.finRange (4-d.val)).all fun s =>
        (next.lower.get d s).value == (reference.lower.get d s).value) do
    throw (IO.userError s!"the capacity-two chart failed to find the better split: {repr work}")
  let ordered : ClosedView 2 :=
    { identityPorts 2 with
      reaches := fun x y => decide (x.val ≤ y.val)
      refl := fun _ => by simp
      trans := fun ab bc => decide_eq_true (Nat.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
      propagateOn := by intro _ _ bad _; contradiction
      propagateOff := by intro _ _ bad _; contradiction }
  let classify (_ : Fin 2) : Nat := 0
  have stays : ordered.PreservesClasses classify := fun _ _ _ => rfl
  let leaves : Vector (JoinPlan.Leaf ordered) 8 := Vector.ofFn fun i =>
    let p : Fin 2 := if i.val = 0 then 0 else 1
    ⟨1,((ClassDirectory.empty ordered classify).push stays (p,p)).occurrenceBlock⟩
  let table := JoinPlan.spanProbeTable leaves classify
  let offers := JoinPlan.CacheOffers.empty leaves
  let cold : BridgeMemo ordered := SourceMemo.empty _
  let charts := JoinPlan.BoundCharts.build table offers cold
  let probe := cold.batch [(0,1)]
  let (next,work) := charts.advance (0,1) probe rfl
  let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
  unless work.visited == 7 && work.early == 6 && work.splitPrices == 7 && next.lower.root.value == 1 &&
      (List.finRange 8).all (fun d => (List.finRange (8-d.val)).all fun s =>
        (next.lower.get d s).value == (reference.lower.get d s).value) do
    throw (IO.userError s!"the one-directional premium disagreed with the rebuilt chart: {repr work}")
  IO.println "A sixteen-slot repeated loop lowered the split count from 680 to 120, and an eight-slot directional key lowered it from 28 to 7. A capacity-two chart fell back at the root and chose the better cut. Every new lower cell matched direct reconstruction."

private def checkCachedLayoutPremium : IO Unit := do
  let spans := [(0,4),(2,6),(6,9),(8,9),(9,9)]
  let layout := IntervalCacheLayout.build spans 11
  let marked (i : Nat) := ([1,3,5,6,8,10] : List Nat).contains i
  let representatives := layout.representatives marked
  unless layout.groups.toList == [0,0,0,0,0,0,6,6,6,9,10] &&
      representatives.mask.toList == [false,true,false,false,false,false,true,false,false,false,true] &&
      (List.finRange 11).all (fun i => (layout.groups.get i == i.val) ==
        !(spans.any fun (s,e) => s < i.val && i.val < e)) do
    throw (IO.userError "overlapping cache spans joined the wrong boundary groups")

  let base := identityPorts 2
  let stays := identity_classes 2
  let empty := ClassDirectory.empty base Fin.val
  let leaf (p : Fin 2) : JoinPlan.Leaf base := ⟨1,(empty.push stays (p,p)).occurrenceBlock⟩
  let leaves : Vector (JoinPlan.Leaf base) 10 :=
    #v[leaf 0,leaf 0,leaf 0,leaf 0,leaf 0,leaf 0,leaf 1,leaf 1,leaf 1,leaf 1]
  let two := (empty.push stays (0,0)).push stays (0,0)
  let four := (two.push stays (0,0)).push stays (0,0)
  let beforeMarkers := ((four.push stays (0,0)).push stays (0,0)).occurrenceBlock
  let acrossMarkers := ((((two.push stays (1,1)).push stays (1,1)).push stays (1,1)).push stays (1,1)).occurrenceBlock
  let first : JoinPlan.CacheOffer leaves 0 6 := ⟨6,beforeMarkers,rfl⟩
  let second : JoinPlan.CacheOffer leaves 4 6 := ⟨6,acrossMarkers,rfl⟩
  let original := JoinPlan.CacheOffers.empty leaves
  let localOffers := original.withEntry 0 6 (some first)
  let enclosingOffers := original.withEntry 4 6 (some second)
  let coarseOffers := localOffers.forgetPositions
  let cold : BridgeMemo base := SourceMemo.empty _
  let key : Edge 2 := (1,1)
  let probe := cold.batch [key]
  let table := JoinPlan.spanProbeTable leaves Fin.val
  for (offers,root,counts) in [(localOffers,12,some (21,24)),(coarseOffers,12,some (0,109)),(enclosingOffers,0,none)] do
    let charts := JoinPlan.BoundCharts.build table offers cold
    let (next,work) := charts.advance key probe rfl
    let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
    unless offers.atomCap == 6 && next.lower.root.value == root &&
        (counts.map (fun (early,priced) => work.early == early && work.splitPrices == priced)).getD true &&
        (List.finRange 10).all (fun d => (List.finRange (10-d.val)).all fun s =>
          (next.lower.get d s).value == (reference.lower.get d s).value &&
          (next.upper.get d s).value == (reference.upper.get d s).value) do
      throw (IO.userError s!"cache layout pricing disagreed with reconstruction: {repr work}")
  IO.println "The cache layout distinguished two width-six offers before versus around the four relevant slots. Position reduced pricing from 109 cuts to 24 at the same capacity and with the same offers. Every lower and upper entry matched direct reconstruction."

private def checkWindowGroupCounts : IO Unit := do
  let layouts := ([[],[(0,6)],[(0,3),(3,6)],[(0,3),(2,5)],[(1,4),(4,6)],[(0,2),(3,5)]] : List (List (Nat × Nat)))
  for spans in layouts do
    let layout := IntervalCacheLayout.build spans 6
    let reach := WindowCacheReach.build spans 6
    for left in List.range 7 do
      for mark in List.range 6 do
        for stop in List.range 7 do
          let expected := spans.foldl (fun best (s,e) =>
            if left ≤ s && s ≤ mark && e ≤ stop then max best e else best) 0
          unless reach.query left mark stop == expected do
            throw (IO.userError s!"range maximum disagreed with direct interval logging: {repr spans}")
    for mask in List.range 64 do
      let mark := mask.testBit
      let index := layout.windowMarks mark
      for s in List.range 7 do
        for width in List.range (7-s) do
          let occupied := Std.TreeSet.ofList ((List.finRange 6).filterMap fun i =>
            if s ≤ i.val && i.val < s+width && mark i.val then some (layout.groups.get i) else none)
          let marked := (List.finRange 6).filter fun i =>
            s ≤ i.val && i.val < s+width && mark i.val
          let somePair := marked.any fun a => marked.any fun b =>
            a.val < b.val && !(spans.any fun (lo,hi) => lo ≤ a.val && b.val < hi)
          let insidePair := marked.any fun a => marked.any fun b =>
            a.val < b.val && !(spans.any fun (lo,hi) => s ≤ lo && lo ≤ a.val && b.val < hi && hi ≤ s+width)
          unless index.query s width == occupied.size && (index.unhiddenPair s width).isSome == somePair &&
              (index.unhiddenPairWithin reach s width).isSome == insidePair do
            throw (IO.userError s!"incorrect occupied-group count for {repr spans}, mask {mask}, span ({s},{width})")
  let layout := IntervalCacheLayout.build [(0,6)] 8
  let index := layout.windowMarks (fun i => ([0,1,7] : List Nat).contains i)
  unless index.prefixCounts.query 1 7 == 1 && index.query 1 7 == 2 do
    throw (IO.userError "the window lost its first occupied group after excluding the global representative")
  IO.println "The persistent reach index matched 1764 direct maxima. Group counts and both unhidden-pair searches matched 10752 explicit window checks. A partial first group added its local mark when the global representative was outside the window."

private def checkEditableWindowReach : IO Unit := do
  let keys := (List.range 7).flatMap fun e => (List.range (e+1)).map fun s => (s,e)
  let edits := keys.map (fun key => (key,true)) ++
    [((1,6),true),((0,6),false),((0,6),false),((0,6),true)] ++
    keys.reverse.map (fun key => (key,false))
  let mut active := []
  let mut reach := EditableWindowReach.empty 6
  let mut snapshots := [(active,reach)]
  for ((s,e),present) in edits do
    active := if present then if active.contains (s,e) then active else (s,e) :: active else active.erase (s,e)
    reach := reach.edit s e present
    snapshots := (active,reach) :: snapshots
  for (spans,snapshot) in snapshots do
    let sweep := WindowCacheReach.build spans 6
    for left in List.range 7 do
      for mark in List.range 6 do
        for stop in List.range 7 do
          let expected := spans.foldl (fun best (s,e) =>
            if left ≤ s && s ≤ mark && e ≤ stop then max best e else best) 0
          unless snapshot.query left mark stop == expected && sweep.query left mark stop == expected do
            throw (IO.userError s!"editable reach disagreed with the reference at ({left},{mark},{stop}): {repr spans}")
  let huge := 2^80
  let first := (EditableWindowReach.empty huge).edit 1 huge true
  let both := first.edit (huge-1) huge true
  let second := both.edit 1 huge false
  unless first.query 0 1 huge == huge && second.query 0 1 huge == 0 &&
      second.query 0 (huge-1) huge == huge && second.query 0 (huge-1) (huge-1) == 0 &&
      (second.edit (huge-1) huge false).query 0 (huge-1) huge == 0 do
    throw (IO.userError "sparse large-coordinate snapshots lost one of the shared right endpoints")
  IO.println "61 editable snapshots matched 17934 direct and sweep queries. Two registrations at the same right endpoint remained independent even at the 2^80 boundary."

private def checkOverlappingCacheGroupLimit : IO Unit := do
  let base := identityPorts 2
  let stays := identity_classes 2
  let empty := ClassDirectory.empty base Fin.val
  let leaf (p : Fin 2) : JoinPlan.Leaf base := ⟨1,(empty.push stays (p,p)).occurrenceBlock⟩
  let leaves : Vector (JoinPlan.Leaf base) 5 := #v[leaf 1,leaf 0,leaf 0,leaf 0,leaf 1]
  let left := (((empty.push stays (1,1)).push stays (0,0)).push stays (0,0)).occurrenceBlock
  let right := (((empty.push stays (0,0)).push stays (0,0)).push stays (1,1)).occurrenceBlock
  let a : JoinPlan.CacheOffer leaves 0 3 := ⟨3,left,rfl⟩
  let b : JoinPlan.CacheOffer leaves 2 3 := ⟨3,right,rfl⟩
  let offers := ((JoinPlan.CacheOffers.empty leaves).withEntry 0 3 (some a)).withEntry 2 3 (some b)
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let cold : BridgeMemo base := SourceMemo.empty _
  let charts := JoinPlan.BoundCharts.build table offers cold
  let key : Edge 2 := (1,1)
  let probe := cold.batch [key]
  let (next,work) := charts.advance key probe rfl
  let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
  let index := charts.layout.windowMarks (JoinPlan.keyMark leaves key)
  unless offers.atomCap == 3 && index.query 0 5 == 1 && (index.unhiddenPair 0 5).isSome &&
      work.visited == 1 && work.early == 1 && work.splitPrices == 1 && next.lower.root.value == 4 && reference.lower.root.value == 4 do
    throw (IO.userError s!"overlapping offers unexpectedly hid the marked pair: {repr work}")
  IO.println "Two overlapping cache spans joined all five slots into one group. Neither could hide both marked endpoints, and one pricing of the old cut certified the rebuilt premium of four."

private def checkWindowScopedPremium : IO Unit := do
  let base := identityPorts 2
  let stays := identity_classes 2
  let empty := ClassDirectory.empty base Fin.val
  let leaf (p : Fin 2) : JoinPlan.Leaf base := ⟨1,(empty.push stays (p,p)).occurrenceBlock⟩
  let leaves : Vector (JoinPlan.Leaf base) 8 :=
    #v[leaf 0,leaf 0,leaf 1,leaf 0,leaf 0,leaf 0,leaf 1,leaf 0]
  let first := (((empty.push stays (0,0)).push stays (0,0)).push stays (1,1)).push stays (0,0)
  let all := (((first.push stays (0,0)).push stays (0,0)).push stays (1,1)).push stays (0,0)
  let offer : JoinPlan.CacheOffer leaves 0 8 := ⟨8,all.occurrenceBlock,rfl⟩
  let indexed := (JoinPlan.CacheOffers.empty leaves).withEntry 0 8 (some offer)
  let opaqueOffers := JoinPlan.CacheOffers.ofFn indexed.lookup
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let cold : BridgeMemo base := SourceMemo.empty _
  let key : Edge 2 := (1,1)
  let probe := cold.batch [key]
  let initial := JoinPlan.BoundCharts.build table indexed cold
  let index := initial.layout.windowMarks (JoinPlan.keyMark leaves key)
  let reach := WindowCacheReach.build indexed.spans 8
  unless !(index.unhiddenPair 1 7).isSome && (index.unhiddenPairWithin reach 1 7).isSome &&
      !(index.unhiddenPairWithin reach 0 8).isSome do
    throw (IO.userError "a whole-window cache was considered admissible for its strict subwindow")
  for (offers,early,priced) in [(indexed,5,5),(opaqueOffers,0,26)] do
    let chart := JoinPlan.BoundCharts.build table offers cold
    let (next,work) := chart.advance key probe rfl
    let rebuilt := JoinPlan.BoundCharts.buildDirect table offers probe.next
    unless work.visited == 6 && work.early == early && work.splitPrices == priced && next.lower.root.value == 0 &&
        (List.finRange 8).all (fun d => (List.finRange (8-d.val)).all fun s =>
          (next.lower.get d s).value == (rebuilt.lower.get d s).value &&
          (next.upper.get d s).value == (rebuilt.upper.get d s).value) do
      throw (IO.userError s!"window eligibility lost a cache or changed the optimum: {repr work}")
  IO.println "The whole-window cache remained usable at the root. Its five affected strict subwindows needed 5 cut prices with the scoped index versus 26 with the conservative lookup, with identical rebuilt entries."

  let smallBlock := (((empty.push stays (0,0)).push stays (0,0)).push stays (1,1)).occurrenceBlock
  let small : JoinPlan.CacheOffer leaves 0 3 := ⟨3,smallBlock,rfl⟩
  let both := indexed.withEntry 0 3 (some small)
  let replaced := both.withEntry 0 8 (some offer)
  let removed := replaced.withEntry 0 8 none
  let removedTwice := removed.withEntry 0 8 none
  let restored := removed.withEntry 0 8 (some offer)
  let unregistered := replaced.forgetPositions.withEntry 0 8 none
  let oldReach := WindowCacheReach.build replaced.spans 8
  let newReach := WindowCacheReach.build removed.spans 8
  let some oldEditable := replaced.windowReader | throw (IO.userError "the old snapshot lost its window reader")
  let some newEditable := removed.windowReader | throw (IO.userError "the new snapshot lost its window reader")
  unless replaced.recordsExact && replaced.spans.length == 2 && replaced.atomCap == 8 &&
      (replaced.lookup 0 8).isSome && removed.recordsExact && (removed.lookup 0 8).isNone &&
      (removed.lookup 0 3).isSome && removed.spans == [(0,3)] && removed.atomCap == 3 &&
      removedTwice.spans == removed.spans && removedTwice.atomCap == 3 &&
      restored.spans == replaced.spans && restored.atomCap == 8 &&
      (restored.lookup 0 8).isSome && (unregistered.lookup 0 8).isNone && (unregistered.lookup 0 3).isSome &&
      oldReach.query 0 2 8 == 8 && newReach.query 0 2 8 == 3 &&
      oldEditable.val.query 0 2 8 == 8 && newEditable.val.query 0 2 8 == 3 &&
      unregistered.windowReader.isNone do
    throw (IO.userError "editing exact cache offers lost a key, left a stale span, or changed an old snapshot")
  for (offers,early,priced) in [(removed,6,6),(removed.forgetPositions,0,33)] do
    let chart := JoinPlan.BoundCharts.build table offers cold
    let (next,work) := chart.advance key probe rfl
    let rebuilt := JoinPlan.BoundCharts.buildDirect table offers probe.next
    unless work.visited == 6 && work.early == early && work.splitPrices == priced &&
        next.lower.root.value == 4 &&
        (List.finRange 8).all (fun d => (List.finRange (8-d.val)).all fun s =>
          (next.lower.get d s).value == (rebuilt.lower.get d s).value &&
          (next.upper.get d s).value == (rebuilt.upper.get d s).value) do
      throw (IO.userError s!"erasing the cache offer gave an incorrect chart or bound: {repr work}")
  IO.println "Replacement kept two exact registrations. Deletion dropped the capacity from eight to three, and the old reach index still reached eight. The edited chart evaluated six cut prices versus 33 with the same surviving lookup and capacity but without the exact positions."

  let prepared := JoinPlan.BoundCharts.build table replaced probe.next
  let unused := prepared.rootValuesAfterErase 0 3
  let selected := prepared.rootValuesAfterErase 0 8
  let reference := JoinPlan.BoundCharts.buildDirect table removed probe.next
  let opaquePrepared := JoinPlan.BoundCharts.build table replaced.forgetPositions probe.next
  let opaqueSelected := opaquePrepared.rootValuesAfterErase 0 8
  unless unused.lowerReused && unused.upperReused && unused.lower.value == 0 && unused.upper.value == 0 &&
      unused.lowerWork.checkedCells == 0 && unused.upperWork.checkedCells == 0 &&
      !unused.lowerWork.rebuilt && !unused.upperWork.rebuilt &&
      !selected.lowerReused && !selected.upperReused && selected.lower.value == 4 &&
      selected.lowerWork.checkedCells == 1 && selected.upperWork.checkedCells == 1 &&
      selected.lowerWork.rebuilt && selected.upperWork.rebuilt &&
      selected.lower.value == reference.lower.root.value && selected.upper.value == reference.upper.root.value &&
      opaqueSelected.lower.value == selected.lower.value && opaqueSelected.upper.value == selected.upper.value &&
      prepared.lower.root.value == 0 && (replaced.lookup 0 8).isSome do
    throw (IO.userError "querying an erased offer changed the original snapshot or certified a wrong bound")
  IO.println "The typed root query reused both bounds when erasing an unused offer. Erasing the selected root offer rebuilt both bounds, matched reconstruction for exact and opaque snapshots, and left the source available."

private def coverPrices (available : Nat → Nat → Bool) (price : Nat → Nat → Nat → Nat)
    (s : Nat) : (w : Nat) → List Nat
  | 0 => []
  | 1 => [0]
  | n+2 =>
    let cached := if available s (n+2) then [0] else []
    cached ++ (List.finRange (n+1)).flatMap fun cut =>
      let l := cut.val+1
      let r := n+1-cut.val
      (coverPrices available price s l).flatMap fun a =>
        (coverPrices available price (s+l) r).map fun b => a+b+price s l r
termination_by w => w
decreasing_by all_goals have cutBound := cut.isLt; omega

private def checkCoverErasure : IO Unit := do
  let keys : List (Nat × Nat) := [(0,2),(1,2),(2,2),(0,3),(1,3),(0,4)]
  let indexed := keys.zipIdx
  let prices : List (Nat → Nat → Nat → Nat) :=
    [fun _ _ _ => 0,fun s l r => s+l*r,fun s l r => ((s+1)*(l+2)*(r+3))%7]
  for mask in List.range 64 do
    let hasOffer (s w : Nat) := indexed.any fun (key,i) => mask.testBit i && key == (s,w)
    for price in prices do
      let available (s w : Nat) := inferInstanceAs (Decidable (hasOffer s w = true))
      let chart := IntervalCover.Chart.build price available 3
      let before := chart.root
      for (s,w) in keys do
        let rule (i j : Nat) : (hasOffer i j = true ∧ (i,j) ≠ (s,w)) ↔
            hasOffer i j = true ∧ (i,j) ≠ (s,w) := Iff.rfl
        let rebuild := fun _ : Unit => IntervalCover.minimize price
          (fun i j => inferInstanceAs (Decidable (hasOffer i j = true ∧ (i,j) ≠ (s,w)))) 3
        let (minimum,work) := chart.valueAfterCheckingErasure available s w rule rebuild
        let enumerated := coverPrices (fun i j => hasOffer i j && (i,j) != (s,w)) price 0 4
        let selected := before.tree.cacheLeaves.contains (s,w)
        let corridor := (List.range 4).foldl (fun count i =>
          count+((List.range (4-i)).filter fun d => i ≤ s && s+w ≤ i+(d+1)).length) 0
        unless minimum.value == (rebuild ()).value && before.value ≤ minimum.value &&
            enumerated.contains minimum.value && enumerated.all (fun value => minimum.value ≤ value) &&
            work.chosenReused == !selected && work.checkedCells == (if selected then corridor else 0) &&
            work.rebuilt == !(enumerated.contains before.value) do
          throw (IO.userError s!"erasure certificate disagreed with direct minimization at ({s},{w}) in mask {mask}")
      for erasedMask in List.range 64 do
        let erased := indexed.filterMap fun (key,i) => if erasedMask.testBit i then some key else none
        let batch := IntervalCover.ErasureBatch.build erased 4
        let rule (i j : Nat) : (hasOffer i j = true ∧ batch.reject i j = false) ↔
            hasOffer i j = true ∧ batch.reject i j = false := Iff.rfl
        let rebuild := fun _ : Unit => IntervalCover.minimize price
          (fun i j => inferInstanceAs (Decidable (hasOffer i j = true ∧ batch.reject i j = false))) 3
        let after (i j : Nat) := hasOffer i j && !(erased.contains (i,j))
        let (reference,referenceWork) := chart.valueAfterErasingBatch available batch rule rebuild
        let (minimum,work) := chart.valueAfterUpdatingBatch available batch rule
        let enumerated := coverPrices after price 0 4
        let selected := before.tree.cacheLeaves.any erased.contains
        let covered := (List.range 4).foldl (fun count i =>
          count+((List.range (4-i)).filter fun d =>
            erased.any fun (x,y) => i ≤ x && x+y ≤ i+(d+1)).length) 0
        let grows := !(enumerated.contains before.value)
        let mut repriced := 0
        let mut splits := 0
        if grows then
          for i in List.range 4 do
            for d in List.range (4-i) do
              let oldValue := (coverPrices hasOffer price i (d+1)).min?.getD 0
              let newValue := (coverPrices after price i (d+1)).min?.getD 0
              if oldValue < newValue then
                repriced := repriced+1
                splits := splits+d
        unless enumerated.contains minimum.value && enumerated.all (fun value => minimum.value ≤ value) &&
            reference.value == minimum.value && referenceWork.rebuilt == grows &&
            work.chosenReused == !selected && work.checkedCells == (if selected then covered else 0) &&
            !work.rebuilt && work.repairedCells == repriced && work.splitPrices == splits do
          throw (IO.userError s!"joint erasure or its cost disagreed with enumeration in masks {mask} and {erasedMask}")
  IO.println "1152 candidate erasures agreed with direct minimization and explicit cover enumeration. The rebuild flag matched strict increases, and the visited cells matched independent containment counts."
  IO.println "12288 batch repairs agreed with explicit cover enumeration and the earlier fallback. The checked cells, repriced cells and split counts matched independent counts."

  let wideAvailable (s w : Nat) := inferInstanceAs (Decidable (s = 0 ∧ w = 64))
  let wide := IntervalCover.Chart.build (fun _ _ _ => 0) wideAvailable 63
  let wideCheck := wide.checkErasure wideAvailable 0 64
  unless !wideCheck.chosenAvoids && wideCheck.avoids && wideCheck.cells == 1 do
    throw (IO.userError "the full-width erasure should only need the root interval to find a tied split")
  IO.println "Erasing the 64-slot root cache found a tied split by checking one cell of the 2080-cell chart."

  let strictWide := IntervalCover.Chart.build (fun _ _ _ => 1) wideAvailable 63
  let eraseRoot := IntervalCover.ErasureBatch.build [(0,64)] 64
  let rootRule (s w : Nat) : ((s = 0 ∧ w = 64) ∧ eraseRoot.reject s w = false) ↔
      (s = 0 ∧ w = 64) ∧ eraseRoot.reject s w = false := Iff.rfl
  let (strictValue,strictWork) := strictWide.valueAfterUpdatingBatch wideAvailable eraseRoot rootRule
  unless strictValue.value == 63 && strictWork.checkedCells == 1 && strictWork.repairedCells == 1 &&
      strictWork.splitPrices == 63 && !strictWork.rebuilt do
    throw (IO.userError "strict full-width erasure should repair only the original root")
  IO.println "The strict 64-slot erasure raised the cost from zero to 63. The numeric repair used 63 split prices in one cell. An all-cuts cold chart has 43680 split prices."

  let separatedAvailable (s w : Nat) := inferInstanceAs (Decidable ((s = 0 ∨ s = 4) ∧ w = 2))
  let separated := IntervalCover.Chart.build (fun _ _ _ => 1) separatedAvailable 5
  let erased : List (Nat × Nat) := [(4,2),(0,2),(4,2),(99,2),(0,0)]
  let separatedCheck := separated.checkErasingBatch separatedAvailable (IntervalCover.ErasureBatch.build erased 6)
  let reversed := separated.checkErasingBatch separatedAvailable (IntervalCover.ErasureBatch.build erased.reverse 6)
  unless !separatedCheck.chosenAvoids && !separatedCheck.avoids && separatedCheck.cells == 9 &&
      separatedCheck.avoids == reversed.avoids && separatedCheck.cells == reversed.cells do
    throw (IO.userError "the two separated erasures should share exactly one affected interval")
  IO.println "Two separated erasures checked nine of 21 cells. Their common ancestor was counted once, with identical results after reversing the repeated and out-of-range keys."

  let base := identityPorts 2
  let stays := identity_classes 2
  let empty := ClassDirectory.empty base Fin.val
  let zero := empty.push stays (0,0)
  let one := empty.push stays (1,1)
  let both := zero.push stays (1,1)
  let leaves : Vector (JoinPlan.Leaf base) 3 :=
    #v[⟨2,both.occurrenceBlock⟩,⟨1,zero.occurrenceBlock⟩,⟨1,one.occurrenceBlock⟩]
  let offer : JoinPlan.CacheOffer leaves 1 2 := ⟨2,both.occurrenceBlock,rfl⟩
  let offers := (JoinPlan.CacheOffers.empty leaves).withEntry 1 2 (some offer)
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let cold : BridgeMemo base := SourceMemo.empty _
  let charts := JoinPlan.BoundCharts.build table offers cold
  let result := charts.rootValuesAfterErase 1 2
  unless !result.lowerReused && result.upperReused &&
      result.lowerWork.checkedCells == 2 && result.upperWork.checkedCells == 0 &&
      !result.lowerWork.rebuilt && !result.upperWork.rebuilt &&
      charts.lower.root.value == 0 && result.lower.value == 0 &&
      charts.upper.root.value == 8 && result.upper.value == 8 do
    throw (IO.userError "the tied lower optimum and the chosen upper optimum should both survive erasure")
  IO.println "A three-slot cold HighLife cover checked two cells to certify the tied lower bound of zero. The upper bound of eight reused its chosen bracketing. Neither table was rebuilt."

  let repeatZero := zero.push stays (0,0)
  let leaf : JoinPlan.Leaf base := ⟨1,zero.occurrenceBlock⟩
  let leaves : Vector (JoinPlan.Leaf base) 3 := #v[leaf,leaf,leaf]
  let first : JoinPlan.CacheOffer leaves 0 2 := ⟨2,repeatZero.occurrenceBlock,rfl⟩
  let last : JoinPlan.CacheOffer leaves 1 2 := ⟨2,repeatZero.occurrenceBlock,rfl⟩
  let offers := ((JoinPlan.CacheOffers.empty leaves).withEntry 0 2 (some first)).withEntry 1 2 (some last)
  let table := JoinPlan.spanProbeTable leaves Fin.val
  let known := (cold.batch ([(0,0)] : List (Edge 2))).next
  let charts := JoinPlan.BoundCharts.build table offers known
  let omitFirst := charts.rootValuesAfterEraseMany [(0,2)]
  let omitLast := charts.rootValuesAfterEraseMany [(1,2)]
  let joint := charts.rootValuesAfterEraseMany [(0,2),(1,2)]
  let rebuilt := JoinPlan.BoundCharts.buildDirect table (offers.withoutEntries [(0,2),(1,2)]) known
  unless charts.lower.root.value == 4 && omitFirst.lower.value == 4 && omitLast.lower.value == 4 &&
      !omitFirst.lowerWork.rebuilt && !omitLast.lowerWork.rebuilt &&
      !joint.lowerWork.rebuilt && !joint.upperWork.rebuilt && joint.lowerWork.checkedCells == 3 &&
      joint.lowerWork.repairedCells == 3 && joint.upperWork.repairedCells == 3 &&
      joint.lowerWork.splitPrices == 4 && joint.upperWork.splitPrices == 4 &&
      joint.lower.value == 8 && joint.upper.value == 8 && joint.lower.value == rebuilt.lower.root.value &&
      joint.upper.value == rebuilt.upper.root.value &&
      (offers.lookup 0 2).isSome && (offers.lookup 1 2).isSome do
    throw (IO.userError "two individually avoidable HighLife caches incorrectly shared a minimum")
  IO.println "The three-slot HighLife overlap held the minimum at four under either single erasure. The joint erasure repaired three cells using four split prices per bound and correctly required cost eight."

  let source := charts.valueSnapshot
  let left := (source.eraseBatch [(0,2)]).snapshot
  let right := (source.eraseBatch [(1,2)]).snapshot
  let both := (left.eraseBatch [(1,2)]).snapshot
  let reversed := (right.eraseBatch [(0,2)]).snapshot
  let repeated := both.eraseBatch [(0,2),(1,2),(0,2)]
  let asOne := (source.eraseBatch [(0,2),(1,2)]).snapshot
  let witnesses := (source.lower.get 0 3 (by decide) (by decide)).value == 4 &&
    (left.lower.get 0 2 (by decide) (by decide)).value == 4 &&
    (left.lower.get 1 2 (by decide) (by decide)).value == 0 &&
    (right.lower.get 0 2 (by decide) (by decide)).value == 0 &&
    (right.lower.get 1 2 (by decide) (by decide)).value == 4
  unless witnesses && source.lower.overrideCount == 0 && left.lower.overrideCount == 1 &&
      right.lower.overrideCount == 1 && both.lower.overrideCount == 3 &&
      repeated.snapshot.lower.overrideCount == 3 && repeated.lowerWork.repairedCells == 0 &&
      repeated.upperWork.repairedCells == 0 && repeated.lowerWork.splitPrices == 0 &&
      (both.lower.get 0 3 (by decide) (by decide)).value == 8 do
    throw (IO.userError "a chained HighLife erasure corrupted a retained branch or wrote unchanged values")
  for result in [both,reversed,asOne,repeated.snapshot] do
    for d in List.finRange 3 do
      for s in List.finRange (3-d.val) do
        have fits : s.val+(d.val+1) ≤ 3 := by have := s.isLt; omega
        unless (result.lower.get s.val (d.val+1) (by omega) fits).value == (rebuilt.lower.get d s).value &&
            (result.upper.get s.val (d.val+1) (by omega) fits).value == (rebuilt.upper.get d s).value do
          throw (IO.userError "persistent HighLife prices disagreed with direct reconstruction")
  IO.println "Two physical cache-erasure branches kept different one-cell revisions. Both orders and the combined deletion produced the same six certified intervals, with three overrides and no writes under repeated deletion."

private def checkPersistentErasure : IO Unit := do
  let indexed : List ((Nat × Nat) × Nat) := [(0,2),(1,2),(2,2),(1,3)].zipIdx
  let price (s l r : Nat) := 1+s+l*r
  for knownMask in List.range 16 do
    let hasOffer (s w : Nat) := indexed.any fun (key,i) => knownMask.testBit i && key == (s,w)
    let baseAvailable (s w : Nat) := inferInstanceAs (Decidable (hasOffer s w = true))
    let base := (IntervalCover.Chart.build price baseAvailable 3).valueSnapshot
    for firstMask in List.range 16 do
      let first := indexed.filterMap fun (key,i) => if firstMask.testBit i then some key else none
      let firstBatch := IntervalCover.ErasureBatch.build first 4
      let allowedFirst (s w : Nat) := hasOffer s w = true ∧ firstBatch.reject s w = false
      let firstAvailable (s w : Nat) := inferInstanceAs (Decidable (allowedFirst s w))
      let left := (base.eraseBatch baseAvailable firstBatch
        (fun s w => (Iff.rfl : allowedFirst s w ↔ _))).1
      for secondMask in List.range 16 do
        let second := indexed.filterMap fun (key,i) => if secondMask.testBit i then some key else none
        let secondBatch := IntervalCover.ErasureBatch.build second 4
        let allowedSecond (s w : Nat) := allowedFirst s w ∧ secondBatch.reject s w = false
        let (later,work) := left.eraseBatch firstAvailable secondBatch
          (fun s w => (Iff.rfl : allowedSecond s w ↔ _))
        let removed (s w : Nat) := hasOffer s w && !(first.contains (s,w)) && !(second.contains (s,w))
        let firstOnly (s w : Nat) := hasOffer s w && !(first.contains (s,w))
        let mut changed := 0
        let mut repriced := 0
        let mut cuts := 0
        for d in List.finRange 4 do
          for s in List.finRange (4-d.val) do
            let w := d.val+1
            have fits : s.val+w ≤ 4 := by dsimp [w]; have := s.isLt; omega
            let initialValue := (coverPrices hasOffer price s.val w).min?.getD 0
            let priorValue := (coverPrices firstOnly price s.val w).min?.getD 0
            let newValue := (coverPrices removed price s.val w).min?.getD 0
            unless (base.get s.val w (by dsimp [w]; omega) fits).value == initialValue &&
                (left.get s.val w (by dsimp [w]; omega) fits).value == priorValue &&
                (later.get s.val w (by dsimp [w]; omega) fits).value == newValue do
              throw (IO.userError "a persistent price lookup disagreed with independent enumeration")
            if initialValue < newValue then changed := changed+1
            if priorValue < newValue then
              repriced := repriced+1
              cuts := cuts+d.val
        unless later.overrideCount == changed && work.repairedCells == repriced && work.splitPrices == cuts do
          throw (IO.userError "the persistent table saved or computed an unnecessary revision")
  IO.println "4096 two-stage edits checked 122880 historical and current prices against cover enumeration. Override counts matched accumulated strict changes, with no duplicate entries for a repriced coordinate."

  let baseAllowed (s w : Nat) := s = 0 ∧ w = 4
  let baseAvailable (s w : Nat) := inferInstanceAs (Decidable (baseAllowed s w))
  let base := (IntervalCover.Chart.build (fun _ _ _ => 1) baseAvailable 3).valueSnapshot
  let batch := IntervalCover.ErasureBatch.build [(0,4)] 4
  let survivor (s w : Nat) := baseAllowed s w ∧ batch.reject s w = false
  let erased := (base.eraseBatch baseAvailable batch (fun s w => (Iff.rfl : survivor s w ↔ _))).1
  let available (s w : Nat) := inferInstanceAs (Decidable (survivor s w))
  let rule (s w : Nat) : survivor s w ↔ survivor s w ∧ batch.reject s w = false :=
    ⟨fun keep => ⟨keep,keep.2⟩,And.left⟩
  let mut latest := erased
  for _ in List.range 1024 do
    let (next,work) := latest.eraseBatch available batch rule
    unless work.repairedCells == 0 && work.splitPrices == 0 && next.overrideCount == 1 do
      throw (IO.userError "an idempotent erasure added storage or repriced a value")
    latest := next
  unless (base.get 0 4 (by decide) (by decide)).value == 0 &&
      (erased.get 0 4 (by decide) (by decide)).value == 3 &&
      (latest.get 0 4 (by decide) (by decide)).value == 3 &&
      (latest.get 1 2 (by decide) (by decide)).value == 1 do
    throw (IO.userError "the long edit history lost either the original reader or the updated root")
  IO.println "1024 repeated deletions kept one override and zero repricing. Reads of both the original base and the retained root agreed after the long history."

private def checkKeyEndDirectory : IO Unit := do
  let base := identityPorts 3
  let classify (_ : Fin 3) : Nat := 0
  let directory := ClassDirectory.empty base classify
  have stays : base.PreservesClasses classify := fun _ _ _ => rfl
  let ports : Vector (Fin 3) 6 := #v[0,1,0,2,1,0]
  let leaves : Vector (JoinPlan.Leaf base) 6 := Vector.ofFn fun i =>
    let p := ports.get i
    ⟨1,(directory.push stays (p,p)).occurrenceBlock⟩
  for classify in [classify,Fin.val] do
    let table := JoinPlan.spanProbeTable leaves classify
    for x in List.finRange 3 do
      for y in List.finRange 3 do
        let key : Edge 3 := (x,y)
        let ends := JoinPlan.keyEndDirectory leaves classify key
        for start in List.finRange 6 do
          for width in List.range (6-start.val+1) do
            let exposed := (List.range (width+1)).any fun left =>
              (table.keys start.val left (width-left)).contains key
            unless decide (ends.get start.rev ≤ start.val+width) == exposed do
              throw (IO.userError "the right boundary disagreed with explicit cut candidates")
  let table := JoinPlan.spanProbeTable leaves classify
  let offers := JoinPlan.CacheOffers.empty leaves
  let rec checkUpdates (keys : List (Edge 3)) (memo : BridgeMemo base) (charts : JoinPlan.BoundCharts table offers memo) :
      IO Unit := do
    match keys with
    | [] => pure ()
    | key :: rest =>
      let probe := memo.batch [key]
      let (next,work) := charts.advance key probe rfl
      let reference := JoinPlan.BoundCharts.buildDirect table offers probe.next
      let ends := JoinPlan.keyEndDirectory leaves classify key
      let dirty := (List.finRange 6).foldl (fun sum s =>
        sum + ((List.range (6-s.val)).filter fun d =>
          0 < d && ends.get s.rev ≤ s.val+d+1).length) 0
      unless work.visited == dirty && work.refreshed == dirty && work.reused + work.visited == 21 &&
          (List.finRange 6).all (fun d => (List.finRange (6-d.val)).all fun s =>
            (next.lower.get d s).value == (reference.lower.get d s).value &&
            (next.upper.get d s).value == (reference.upper.get d s).value) do
        throw (IO.userError "successive overlays disagreed with full rebuilding or the affected cell count")
      checkUpdates rest probe.next next
  let empty : BridgeMemo base := SourceMemo.empty _
  let keys := (List.finRange 3).flatMap fun x => (List.finRange 3).map fun y => (x,y)
  checkUpdates keys empty (JoinPlan.BoundCharts.build table offers empty)
  IO.println "The endpoint directory matched 486 explicit span/key checks, including repeated endpoints, both cut orders and incompatible classes. Nine cumulative updates matched all 378 rebuilt chart entries."

private def checkCutCounting : IO Unit := do
  let base := identityPorts 256
  let initial := ClassDirectory.empty base Fin.val
  let (built,_) := runDirectory initial (identity_classes 256) ((List.finRange 256).map fun p => (p,p))
  let leaves : Vector (JoinPlan.Leaf base) 2 := #v[⟨built.1,built.2.occurrenceBlock⟩,⟨built.1,built.2.occurrenceBlock⟩]
  let classify (_ : Fin 256) : Nat := 0
  let dense := JoinPlan.spanProbeTable leaves classify
  let separated := JoinPlan.spanProbeTable leaves Fin.val
  let offers := JoinPlan.CacheOffers.empty leaves
  let cold : BridgeMemo base := SourceMemo.empty _
  let initialCharts := JoinPlan.BoundCharts.build dense offers cold
  let hit : Edge 256 := (0,0)
  let miss : Edge 256 := (0,1)
  let one := cold.batch [hit]
  let (first,_) := initialCharts.advance hit one rfl
  let two := one.next.batch [miss]
  let (second,_) := first.advance miss two rfl
  let again := two.next.batch [hit]
  let (third,_) := second.advance hit again rfl
  let lower := third.lowerTerms.evaluate dense 0 1 1
  let upper := third.upperTerms.evaluate dense 0 1 1
  let sparse := third.lowerTerms.evaluate separated 0 1 1
  let empty := third.upperTerms.evaluate dense 0 0 1
  let withProducts := JoinPlan.BoundCharts.buildDirect dense offers again.next
  let keys := dense.keys 0 1 1
  unless keys.length == 131072 && keys.count hit == 2 && keys.count miss == 2 &&
      lower.groups == 2 && upper.groups == 131070 &&
      !lower.enumerated && !upper.enumerated &&
      sparse.enumerated && sparse.groups == 2 && !empty.enumerated && empty.groups == 0 &&
      third.lowerTerms.size == 1 && third.upperTerms.size == 1 && again.reads == 0 &&
      third.lower.root.value == withProducts.lower.root.value &&
      third.upper.root.value == withProducts.upper.root.value do
    throw (IO.userError "factored cut pricing lost a directional copy, expanded a dense cut, or failed to share known keys")
  IO.println "Factored pricing skipped 131072 candidate copies in each bound on a cut with one observed true key and one observed false key. Each observation contributed twice. The direct counts and optima matched, and the smaller separated cut used direct enumeration."

private def checkWindowJoinCache : IO Unit := do
  let base := identityPorts 2
  let stays := identity_classes 2
  let grown := runForest base stays (List.replicate 7 (0,0))
  if h : grown.result.1 = 7 then
    let forest := cast (congrArg (OccurrenceForest base) h) grown.result.2
    let first := forest.compileWindowCached 1 5 (by decide) stays grown.memo forest.emptyWindowCache
    let cold := forest.compileWindow 1 6 (by decide) stays grown.memo
    let warm := forest.compileWindowCached 1 6 (by decide) stays first.window.result.next first.cache
    let identical := forest.compileWindowCached 1 6 (by decide) stays warm.window.result.next warm.cache
    let slidingCold := forest.compileWindow 2 5 (by decide) stays grown.memo
    let sliding := forest.compileWindowCached 2 5 (by decide) stays warm.window.result.next warm.cache
    let paths := warm.window.result.aligned.block.closure.reaches
    unless first.cache.size == 2 && first.cache.contains 1 5 &&
        (forest.windowGeometry 1 6).joins == 3 &&
        cold.result.work.joins == 3 && cold.result.work.bridgeBits == 12 &&
        warm.window.result.work.joins == 1 && warm.window.result.work.bridgeBits == 4 &&
        warm.window.result.work.joinCacheHits == 1 && warm.window.result.work.baseReads == 0 &&
        identical.window.result.work.joins == 0 && identical.window.result.work.bridgeBits == 0 &&
        identical.window.result.work.joinCacheHits == 1 && identical.cache.size == warm.cache.size &&
        sliding.window.result.work.joinCacheHits == 0 &&
        sliding.window.result.work.joins == slidingCold.result.work.joins &&
        (List.finRange 6).all (fun i => (List.finRange 6).all fun j =>
          paths i j == cold.result.aligned.block.closure.reaches i j &&
          paths i j == identical.window.result.aligned.block.closure.reaches i j) do
      throw (IO.userError "exact-span caching did not reuse the shared join, or reused an unrelated span")
    IO.println "Extending the right end reused a cached crossing span. Joins fell from three to one and bridge entries from 12 to 4. Repeating the extended request did no new joins. A one-position fixed-width slide found no cached crossing span in this fixture."
  else
    throw (IO.userError "the repeated-endpoint window fixture has the wrong width")

private structure SlidingCost where
  joins : Nat := 0
  bridgeBits : Nat := 0
  reads : Nat := 0
  visits : Nat := 0

private def SlidingCost.addSelection (total : SlidingCost) (work : ForestWindowWork) : SlidingCost :=
  ⟨total.joins+work.joins,total.bridgeBits+work.bridgeBits,total.reads+work.baseReads,
    total.visits+work.rootVisits+work.treeVisits⟩

private def SlidingCost.addOuter (total : SlidingCost) (work : ForestWork) : SlidingCost :=
  ⟨total.joins+work.joins,total.bridgeBits+work.bridgeBits,total.reads+work.baseReads,total.visits⟩

private def compareSlidingRun {k n : Nat} {base : ClosedView k} (forest : OccurrenceForest base n)
    {tag : Fin k → Nat} (stays : base.PreservesClasses tag) (memo : BridgeMemo base)
    (start width moves : Nat) (fits : start+width+moves ≤ n) (common : moves < width) :
    IO (SlidingCost × SlidingCost) := do
  let prepared := forest.prepareOverlap start width moves fits common stays memo forest.emptyWindowCache
  let mut sharedCost := ({} : SlidingCost).addSelection prepared.work
  let mut directCost : SlidingCost := {}
  let mut sharedMemo := prepared.next
  let mut sharedCache := prepared.cache
  let mut directMemo := memo
  let mut directCache := forest.emptyWindowCache
  for shift in List.finRange (moves+1) do
    let bound : start+shift.val+width ≤ n := by have slot := shift.isLt; omega
    let independent := forest.compileWindowCached (start+shift.val) width bound stays directMemo directCache
    let shared := prepared.plan.windowAt shift stays sharedMemo sharedCache
    let old := independent.window.result.aligned.block
    let new := shared.aligned.block
    unless (List.finRange width).all (fun i => new.ports.edge i == old.ports.edge i &&
        (List.finRange width).all fun j => new.closure.reaches i j == old.closure.reaches i j) do
      throw (IO.userError s!"shared overlap changed an edge or path at offset {start+shift.val}")
    sharedCost := ((sharedCost.addSelection shared.leftWork).addSelection shared.rightWork).addOuter shared.outer
    directCost := directCost.addSelection independent.window.result.work
    sharedMemo := shared.next
    sharedCache := shared.cache
    directMemo := independent.window.result.next
    directCache := independent.cache
  pure (directCost,sharedCost)

private def checkScheduledRun {k n : Nat} {base : ClosedView k} (forest : OccurrenceForest base n)
    {tag : Fin k → Nat} (stays : base.PreservesClasses tag) (memo : BridgeMemo base)
    (start width moves : Nat) (fits : start+width+moves ≤ n) (common : moves < width)
    (prices : WindowPrices) (expectedShared : Bool) : IO Unit := do
  let prepared := forest.prepareSliding start width moves fits common prices stays memo forest.emptyWindowCache
  unless prepared.plan.overlap.isSome == expectedShared do
    throw (IO.userError s!"unexpected sliding strategy at join price {prices.join}")
  let mut next := prepared.next
  let mut cache := prepared.cache
  for shift in List.finRange (moves+1) do
    let bound : start+shift.val+width ≤ n := by have slot := shift.isLt; omega
    let scheduled := prepared.plan.windowAt shift stays next cache
    let reference := (forest.compileWindow (start+shift.val) width bound stays memo).result.aligned.block
    let actual := scheduled.aligned.block
    unless (List.finRange width).all (fun i => actual.ports.edge i == reference.ports.edge i &&
        (List.finRange width).all fun j => actual.closure.reaches i j == reference.closure.reaches i j) do
      throw (IO.userError s!"the selected schedule changed a path or edge at shift {shift.val}")
    next := scheduled.next
    cache := scheduled.cache

private def checkSlidingOverlap : IO Unit := do
  let base := identityPorts 8
  let stays := identity_classes 8
  let inventory : List (Edge 8) := [(4,0),(1,2),(0,1),(2,3),(3,4),(7,7),(6,7),(7,3)]
  let built := runForest base stays inventory
  if h : built.result.1 = 8 then
    let forest := cast (congrArg (OccurrenceForest base) h) built.result.2
    let prep := forest.prepareOverlap 0 6 2 (by decide) (by decide) stays built.memo forest.emptyWindowCache
    let first := prep.plan.windowAt 0 stays prep.next prep.cache
    let middle := prep.plan.windowAt 1 stays first.next first.cache
    let last := prep.plan.windowAt 2 stays middle.next middle.cache
    let one := forest.prepareOverlap 1 5 0 (by decide) (by decide) stays built.memo forest.emptyWindowCache
    let unchanged := one.plan.windowAt 0 stays one.next one.cache
    let _ ← compareSlidingRun forest stays built.memo 0 6 2 (by decide) (by decide)
    unless first.aligned.block.closure.reaches 4 2 &&
        !middle.aligned.block.closure.reaches 3 1 &&
        last.aligned.block.closure.reaches 4 2 &&
        first.outer.joins == 1 && middle.outer.joins == 2 && last.outer.joins == 1 &&
        unchanged.outer.joins == 0 && unchanged.leftWork.rootVisits == 0 &&
        unchanged.rightWork.rootVisits == 0 do
      throw (IO.userError "trimming a fringe retained a route using a departed occurrence")
  else
    throw (IO.userError "the sliding path fixture has the wrong width")
  let repeatedBase := identityPorts (2^129)
  let repeatedStays := identity_classes (2^129)
  let repeated := runForest repeatedBase repeatedStays (List.replicate 63 (0,0))
  if h : repeated.result.1 = 63 then
    let forest := cast (congrArg (OccurrenceForest repeatedBase) h) repeated.result.2
    let (direct,shared) ← compareSlidingRun forest repeatedStays repeated.memo 3 33 9 (by decide) (by decide)
    unless shared.joins < direct.joins && shared.bridgeBits < direct.bridgeBits &&
        shared.reads == 0 && direct.reads == 0 do
      throw (IO.userError s!"the shared-core fixture did not save bridge work: {direct.joins}, {shared.joins}")
    IO.println s!"A shared 24-occurrence core matched 10890 reads across ten sliding windows. Including preparation, joins fell from {direct.joins} to {shared.joins}, bridge entries from {direct.bridgeBits} to {shared.bridgeBits} and selector visits were {direct.visits} and {shared.visits}."
    let estimate := forest.slidingEstimate 3 33 9
    unless estimate.direct.joins == direct.joins && estimate.shared.joins == shared.joins &&
        estimate.direct.rootVisits+estimate.direct.treeVisits == direct.visits &&
        estimate.shared.rootVisits+estimate.shared.treeVisits == shared.visits &&
        estimate.direct.cost ⟨1,1,7⟩ == estimate.shared.cost ⟨1,1,7⟩ &&
        !estimate.preferShared ⟨1,1,7⟩ do
      throw (IO.userError "the repeated-endpoint estimates did not predict the observed structural work")
    checkScheduledRun forest repeatedStays repeated.memo 3 33 9 (by decide) (by decide) ⟨1,1,1⟩ false
    checkScheduledRun forest repeatedStays repeated.memo 3 33 9 (by decide) (by decide) ⟨1,1,10⟩ true
    IO.println s!"The rank-only scheduler computed model costs {estimate.direct.cost ⟨1,1,10⟩} and {estimate.shared.cost ⟨1,1,10⟩} at join price ten. It used the direct plan at join prices one and seven, including the tie. Both executed plans matched every edge and path."
  else
    throw (IO.userError "the repeated sliding history has the wrong width")
  let variedBase := identityPorts 32
  let variedStays := identity_classes 32
  let varied := runForest variedBase variedStays ((List.finRange 31).map fun i => (i.castSucc,i.castSucc))
  if h : varied.result.1 = 31 then
    let forest := cast (congrArg (OccurrenceForest variedBase) h) varied.result.2
    let (direct,shared) ← compareSlidingRun forest variedStays varied.memo 1 17 7 (by decide) (by decide)
    unless direct.bridgeBits == 0 && shared.bridgeBits == 0 && shared.joins ≥ direct.joins do
      throw (IO.userError "the sparse control should show that overlap reuse need not save joins")
    checkScheduledRun forest variedStays varied.memo 1 17 7 (by decide) (by decide) ⟨1,1,10⟩ false
    IO.println s!"On eight disjoint-port windows, joins were {direct.joins} independently and {shared.joins} with shared preparation. Both built zero bridge entries."
  else
    throw (IO.userError "the sparse sliding history has the wrong width")

private def enumeratePartitionCosts (cap : Nat) (price : Nat → Nat → Nat) : Nat → List Nat
  | 0 => [0]
  | remaining+1 => (List.finRange (min cap (remaining+1))).flatMap fun moves =>
      (enumeratePartitionCosts cap price (remaining-moves.val)).map (price (remaining+1) moves.val + ·)
termination_by requests => requests
decreasing_by omega

private def checkPartitionMinimum : IO Unit := do
  for bound in List.finRange 5 do
    for requests in List.finRange 9 do
      for seed in List.finRange 3 do
        let cap := bound.val+1
        let price (remaining moves : Nat) := (remaining*13 + moves^2*7 + seed.val*10) % (7+seed.val)
        let best := SlidingPartition.minimize cap (by omega) price requests.val
        unless (enumeratePartitionCosts cap price requests.val).min? == some best.value &&
            best.partition.groups.sum == requests.val do
          throw (IO.userError s!"dynamic programming disagreed with partition enumeration for {requests.val} requests")
  IO.println "All 135 small cost tables matched an independent enumeration of bounded consecutive partitions."

private def compareGroupedRun {k n : Nat} {base : ClosedView k} (forest : OccurrenceForest base n)
    {tag : Fin k → Nat} (stays : base.PreservesClasses tag) (memo : BridgeMemo base)
    (start width requests : Nat) (positive : 0 < width) (fits : start+width+requests ≤ n+1)
    (prices : WindowPrices) : IO (List Nat × Nat × SlidingCost × SlidingCost) := do
  let prepared := forest.prepareSlidingGroups start width requests positive fits prices stays memo forest.emptyWindowCache
  let plan := prepared.2.plan
  unless plan.modelCost prices == prepared.1.value && plan.groups == prepared.1.partition.groups do
    throw (IO.userError "the compiled groups changed the optimum or its group sizes")
  let mut chosenMemo := prepared.2.next
  let mut chosenCache := prepared.2.cache
  let mut chosen : SlidingCost := ⟨prepared.2.work.joins,prepared.2.bridgeBits,prepared.2.reads,
    prepared.2.work.rootVisits+prepared.2.work.treeVisits⟩
  let mut independentMemo := memo
  let mut independentCache := forest.emptyWindowCache
  let mut independent : SlidingCost := {}
  for shift in List.finRange requests do
    let bound : start+shift.val+width ≤ n := by have slot := shift.isLt; omega
    let direct := forest.compileWindowCached (start+shift.val) width bound stays independentMemo independentCache
    let grouped := plan.windowAt stays shift chosenMemo chosenCache
    let reference := (forest.compileWindow (start+shift.val) width bound stays memo).result.aligned.block
    let actual := grouped.aligned.block
    unless (List.finRange width).all (fun i => actual.ports.edge i == reference.ports.edge i &&
        (List.finRange width).all fun j => actual.closure.reaches i j == reference.closure.reaches i j) do
      throw (IO.userError s!"a compiled group changed an original edge or path at request {shift.val}")
    chosenMemo := grouped.next
    chosenCache := grouped.cache
    chosen := ⟨chosen.joins+grouped.work.joins,chosen.bridgeBits+grouped.bridgeBits,chosen.reads+grouped.reads,
      chosen.visits+grouped.work.rootVisits+grouped.work.treeVisits⟩
    independentMemo := direct.window.result.next
    independentCache := direct.cache
    independent := independent.addSelection direct.window.result.work
  pure (plan.groups,prepared.1.value,independent,chosen)

private def checkSlidingGroups : IO Unit := do
  checkPartitionMinimum
  let base := identityPorts (2^129)
  let stays := identity_classes (2^129)
  let built := runForest base stays (List.replicate 63 (0,0))
  if h : built.result.1 = 63 then
    let forest := cast (congrArg (OccurrenceForest base) h) built.result.2
    for (start,width,requests) in [(3,17,22),(0,1,16),(5,8,11),(3,23,33),(0,17,0),(0,31,1)] do
      for prices in ([⟨0,0,0⟩,⟨1,1,1⟩,⟨1,1,10⟩] : List WindowPrices) do
        if positive : 0 < width then
          let reference := SlidingPartition.minimize width positive
            (forest.slidingGroupPrice start width requests prices) requests
          let rolling := forest.partitionSliding start width requests positive prices
          unless rolling.value == reference.value && rolling.partition.groups == reference.partition.groups do
            throw (IO.userError s!"price reuse changed an optimum or tie at {start}, {width}, {requests}")
    IO.println "Rolling price rows matched independent estimates in 18 runs, including ties, empty requests, and width one."
    let prices : WindowPrices := ⟨1,1,10⟩
    let (groups,value,direct,shared) ← compareGroupedRun forest stays built.memo 3 17 22 (by decide) (by decide) prices
    let fixed := forest.slidingGroupPrice 3 17 22 prices 22 16 +
      forest.slidingGroupPrice 3 17 22 prices 5 4
    unless groups == List.replicate 6 2 ++ [1,1] ++ List.replicate 4 2 &&
        value == 857 && fixed == 1058 && shared.joins < direct.joins && shared.bridgeBits < direct.bridgeBits do
      throw (IO.userError s!"unexpected long-run partition or work: {groups}, {value}, {direct.joins}, {shared.joins}")
    IO.println s!"Without a common interval across 22 windows, {groups.length} chosen groups reduced model cost from {fixed} for fixed splits to {value}. All 6358 paths matched. Joins were {direct.joins} and {shared.joins}, bridge entries {direct.bridgeBits} and {shared.bridgeBits}, visits {direct.visits} and {shared.visits}, and new base reads {direct.reads} and {shared.reads}."
  else
    throw (IO.userError "the long-run fixture has the wrong width")
  let small := identityPorts 8
  let smallStays := identity_classes 8
  let ranged := runForest small smallStays [(4,0),(1,2),(0,1),(2,3),(3,4),(7,7),(6,7),(7,3),(3,6)]
  if h : ranged.result.1 = 9 then
    let forest := cast (congrArg (OccurrenceForest small) h) ranged.result.2
    let _ ← compareGroupedRun forest smallStays ranged.memo 0 4 6 (by decide) (by decide) ⟨1,1,8⟩
    let (groups,value,_,_) ← compareGroupedRun forest smallStays ranged.memo 0 4 0 (by decide) (by decide) ⟨1,1,8⟩
    unless groups.isEmpty && value == 0 do
      throw (IO.userError "an empty request sequence should have zero cost")
  else
    throw (IO.userError "the directed group fixture has the wrong width")

private def checkDeferredIsolated : IO Unit := do
  let paths : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (i.val ≤ j.val))
  let root : DeferredClosure 2 := .start paths
  let raw := appendEmpty root 32
  let first := (DeferredClosure.Session.withPairLimit (some 1) raw).queryMemo 0 1
  let restored := first.next.compact
  let compressed := (DeferredClosure.Session.withPairLimit (some 1) raw.compact).queryMemo 0 1
  let last : Fin 34 := Fin.last 33
  let tail := compressed.next.queryMemo last last
  let crossing := compressed.next.queryMemo 0 last
  let next := compressed.next.extend [] []
  let fresh : Fin 35 := Fin.last 34
  let allPairs := (List.finRange 34).flatMap fun i => (List.finRange 34).map fun j => (i,j)
  let logical := restored.queryManyMemo allPairs
  let expected := raw.toView
  unless first.value && compressed.value && first.work.rootPairs == 1 &&
      compressed.work.rootPairs == 1 && first.work.layerVisits == 32 &&
      compressed.work.layerVisits == 1 && first.next.pairEntries == 32 &&
      restored.entries == 0 && compressed.next.entries == 0 &&
      tail.value && !crossing.value && tail.work.layerVisits == 1 && tail.work.rootPairs == 0 &&
      crossing.work.layerVisits == 1 && crossing.work.rootPairs == 0 &&
      (next.queryMemo fresh fresh).value &&
      !(next.queryMemo last.castSucc fresh).value &&
      (next.queryMemo 0 1).work.layerVisits == 1 &&
      (compressed.next.queryMemo last last).value &&
      logical.values == allPairs.map (fun (i,j) => expected.read i j) do
    throw (IO.userError "isolated compaction changed a prefix or tail ordinal")
  let buried := (appendEmpty root 8).append [1] []
  let hot := (DeferredClosure.Session.withPairLimit (some 1) buried).queryMemo 0 1
  let rebased := hot.next.compact
  let reused := rebased.queryMemo 0 1
  unless hot.value && reused.value && hot.next.entries == 10 && rebased.entries == 2 &&
      rebased.pairEntries == 1 && reused.work.hits == 1 && reused.work.pairHits == 1 &&
      reused.work.rootPairs == 0 && reused.work.layerVisits == 1 do
    throw (IO.userError "compaction lost a live nonempty layer's cached bit")
  let extra := 2^128-1
  let giant := root.isolated extra
  let before := DeferredClosure.Session.empty giant
  let a : Fin (2+extra+1) := 0
  let b : Fin (2+extra+1) := 1
  let tailFirst : Fin (2+extra+1) := 2
  let tailLast := Fin.last (2+extra)
  let connected := before.extend [b] [tailLast]
  let path := connected.queryMemo a.castSucc tailLast.castSucc
  let untouched := path.next.queryMemo a.castSucc tailFirst.castSucc
  unless giant.layers == 1 && path.value && !untouched.value &&
      (before.queryMemo tailLast tailLast).value && !(before.queryMemo a tailLast).value &&
      (before.queryMemo tailLast tailLast).work.rootPairs == 0 do
    throw (IO.userError "nonempty append changed the old isolated snapshot or the wrong tail ordinal")
  IO.println "Compressing 32 empty layers reduced the first prefix query from 32 layer visits and 32 pair entries to one layer visit and zero entries."
  IO.println "An offline compaction retained the warm support and ordered pair of a nonempty layer. A new arrow reached the last of 2^128 isolated ordinals while the preceding snapshot stayed isolated."

private def checkPriorPairMemo : IO Unit := do
  let extra := 2^128-1
  let root : View 2 := .dense (Vector.ofFn fun i => Vector.ofFn fun j => decide (j.val ≤ i.val))
  let base : DeferredClosure (2+extra+1) := .start (root.isolated extra)
  let a : Fin (2+extra+1) := 0
  let b : Fin (2+extra+1) := 1
  let parent := base.append [b] [a]
  let fresh := (DeferredClosure.Session.empty parent).queryMemo a.castSucc b.castSucc
  let replay := fresh.next.queryMemo a.castSucc b.castSucc
  let plain := (DeferredClosure.Session.empty parent).queryMany (List.replicate 128 (a.castSucc,b.castSucc))
  let memo := (DeferredClosure.Session.empty parent).queryManyMemo (List.replicate 128 (a.castSucc,b.castSucc))
  let leftSibling := (fresh.next.extend [] []).queryMemo a.castSucc.castSucc b.castSucc.castSucc
  let rightSibling := (fresh.next.extend [a.castSucc] [b.castSucc]).queryMemo a.castSucc.castSucc b.castSucc.castSucc
  let ordered := (DeferredClosure.Session.empty (base.append [] [])).queryManyMemo
    [(a.castSucc,b.castSucc),(b.castSucc,a.castSucc),(a.castSucc,b.castSucc)]
  unless !fresh.value && fresh.work.rootPairs == 1 && fresh.work.pairMisses == 1 && fresh.work.pairHits == 1 &&
      !replay.value && replay.work.rootPairs == 0 && replay.work.pairHits == 1 && replay.work.misses == 0 &&
      plain.values == memo.values && plain.work.rootPairs == 129 && plain.work.pairHits == 0 &&
      memo.work.rootPairs == 1 && memo.work.pairMisses == 1 && memo.work.pairHits == 128 &&
      memo.next.entries == 2 && !leftSibling.value && leftSibling.work.rootPairs == 0 &&
      leftSibling.work.pairHits == 1 && rightSibling.value && fresh.next.entries == 2 &&
      ordered.values == [false,true,false] && ordered.work.rootPairs == 2 &&
      ordered.work.pairMisses == 2 && ordered.work.pairHits == 1 do
    throw (IO.userError "a support scan and the fallback failed to share a directed parent pair")
  let chain := appendEmpty base 32
  let i : Fin (2+extra+1+32) := 0
  let j : Fin (2+extra+1+32) := 1
  let pairs := List.replicate 128 (i,j)
  let plainChain := (DeferredClosure.Session.empty chain).queryMany pairs
  let memoChain := (DeferredClosure.Session.empty chain).queryManyMemo pairs
  let boundedChain := (DeferredClosure.Session.withPairLimit (some 1) chain).queryManyMemo pairs
  unless plainChain.values == List.replicate 128 false && plainChain.values == memoChain.values &&
      plainChain.work.rootPairs == 128 && plainChain.next.entries == 0 &&
      memoChain.work.rootPairs == 1 && memoChain.work.pairMisses == 32 &&
      memoChain.work.pairHits == 127 && memoChain.next.entries == 32 &&
      boundedChain.values == memoChain.values && boundedChain.work.rootPairs == 1 &&
      boundedChain.work.pairHits == 127 && boundedChain.work.evicted == 0 &&
      boundedChain.next.pairEntries == chain.layers && chain.layers == 32 do
    throw (IO.userError "deep fallback failed to reuse the first parent pair")
  let checkpoint : View 32 := .dense (Vector.ofFn fun src => Vector.ofFn fun dst => src == dst)
  let oneLayer := (DeferredClosure.start checkpoint).append [] []
  let distinct := (List.finRange 32).flatMap fun i => (List.finRange 32).map fun j => (i.castSucc,j.castSucc)
  let plainDistinct := (DeferredClosure.Session.empty oneLayer).queryMany distinct
  let memoDistinct := (DeferredClosure.Session.empty oneLayer).queryManyMemo distinct
  let boundedDistinct := (DeferredClosure.Session.withPairLimit (some 4) oneLayer).queryManyMemo distinct
  let bypassDistinct := (DeferredClosure.Session.withPairLimit (some 0) oneLayer).queryManyMemo distinct
  unless plainDistinct.values == memoDistinct.values && plainDistinct.work.rootPairs == 1024 &&
      memoDistinct.work.rootPairs == 1024 && memoDistinct.work.pairHits == 0 &&
      memoDistinct.work.pairMisses == 1024 && memoDistinct.next.entries == 1024 &&
      boundedDistinct.values == plainDistinct.values && boundedDistinct.work.rootPairs == 1024 &&
      boundedDistinct.work.pairHits == 0 && boundedDistinct.work.pairMisses == 1024 &&
      boundedDistinct.next.pairEntries == 4 && boundedDistinct.work.evicted == 1020 &&
      boundedDistinct.next.entries+boundedDistinct.work.evicted == boundedDistinct.work.misses &&
      bypassDistinct.values == plainDistinct.values && bypassDistinct.work.rootPairs == 1024 &&
      bypassDistinct.work.pairMisses == 1024 && bypassDistinct.work.misses == 0 &&
      bypassDistinct.next.pairEntries == 0 && bypassDistinct.work.evicted == 0 do
    throw (IO.userError "distinct directed keys unexpectedly shared an entry")
  let directed := base.append [] []
  let warm := (DeferredClosure.Session.withPairLimit (some 1) directed).queryMemo a.castSucc b.castSucc
  let switched := warm.next.queryMemo b.castSucc a.castSucc
  let oldFork := warm.next.queryMemo a.castSucc b.castSucc
  let newFork := switched.next.queryMemo a.castSucc b.castSucc
  unless !warm.value && switched.value && !oldFork.value && !newFork.value &&
      oldFork.work.rootPairs == 0 && oldFork.work.evicted == 0 &&
      newFork.work.rootPairs == 1 && newFork.work.evicted == 1 &&
      warm.next.pairEntries == 1 && switched.next.pairEntries == 1 do
    throw (IO.userError "reset discarded a live value in an older snapshot")
  let alternating := (List.replicate 64 [(a.castSucc,b.castSucc),(b.castSucc,a.castSucc)]).flatten
  let one := (DeferredClosure.Session.withPairLimit (some 1) directed).queryManyMemo alternating
  let two := (DeferredClosure.Session.withPairLimit (some 2) directed).queryManyMemo alternating
  unless one.values == two.values && one.values == (List.replicate 64 [false,true]).flatten &&
      one.work.rootPairs == 128 && one.work.evicted == 127 && one.next.pairEntries == 1 &&
      two.work.rootPairs == 2 && two.work.pairHits == 126 && two.work.evicted == 0 &&
      two.next.pairEntries == 2 do
    throw (IO.userError "pair capacities gave the wrong ordering or retention")
  IO.println "One support scan and its fallback shared the same false directed pair. Across 128 requests root probes fell from 129 to 1, with one extra pair entry."
  IO.println "Through 32 empty append layers, 128 repeated queries used one root probe. The first query added 32 pair entries and the rest hit the first parent table."
  IO.println "A cold sweep over 1024 distinct pairs saved no root probes and cached all 1024 pairs."
  IO.println "Capacity one per layer kept the 32-layer repeated workload at one root probe. Capacity four kept four entries after the 1024-pair cold sweep."
  IO.println "Alternating two directed keys used 128 root probes at capacity one and two root probes at capacity two. An older snapshot still reused its evicted key."

def main : IO Unit := do
  checkSmall
  checkPush
  checkSiblingCaches
  checkWide
  checkWideCache
  checkForkPrefixes
  checkWidePush
  checkHistory
  checkIsolatedInterval
  checkSparseAppend
  checkClassDirectory
  checkClassOccurrences
  checkMemoAppend
  checkDeferredSession
  checkDeferredIsolated
  checkSeparatedHistory
  checkCertifiedSeparation
  checkOneWayHistory
  checkCertifiedOneWay
  checkMixedBridges
  checkBridgeDiscovery
  checkBridgeProducts
  checkProductResegmentation
  checkBridgeForecast
  checkIndexedHistory
  checkIntervalReassociation
  checkIntervalTree
  checkIntervalForest
  checkDirectoryCut
  checkJoinPlan
  checkBoundedPricing
  checkSparsePricePatch
  checkRisingPriceShortcut
  checkRisingPricePremium
  checkCachedLayoutPremium
  checkWindowGroupCounts
  checkEditableWindowReach
  checkOverlappingCacheGroupLimit
  checkWindowScopedPremium
  checkCoverErasure
  checkPersistentErasure
  checkKeyEndDirectory
  checkCutCounting
  checkWindowJoinCache
  checkSlidingOverlap
  checkSlidingGroups
  checkPriorPairMemo

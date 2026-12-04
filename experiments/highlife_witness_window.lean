import CVLab.HighLifeWitnessWindow

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause
open CVLab.HighLifeRowBlocks.Clause.WitnessWindow

private def pinSource {k : Nat} (mask : Nat) (i : Fin k) : Bool := mask.testBit i.val

private def expose : Fin 3 → Fin 8 := fun i => ⟨i.val,by omega⟩

private def clauses : List (Clause (Fin 8)) :=
  [.arrow 0 3,.arrow 1 3,.arrow 0 4,.arrow 1 4,.arrow 1 5,.arrow 2 5,.pin 6 true,.pin 7 false]

private def outputs : List (Fin 8) := [3,4,6,7,5,4,5,6]

private def checkSmall : IO Unit := do
  let mut windows := 0
  let mut boundaries := 0
  for cs in [clauses,.arrow 0 1 :: clauses] do
    let s := summarize cs expose
    let plan := leastPlan cs expose outputs
    let some p := Program.ofRows plan.rows | throw (IO.userError "the observation compiler rejected a nonempty plan")
    let mut inputs := []
    for root in List.range 8 do
      let v := pinSource root
      let realizations := (List.range 256).filter fun mask =>
        cs.all (eval (pinSource mask)) && (List.finRange 3).all (fun i => pinSource mask (expose i) == v i)
      unless s.check v == !realizations.isEmpty do
        throw (IO.userError "the separator check disagreed with exhaustive assignments")
      if !realizations.isEmpty then
        let reference := outputs.toArray.map fun out => realizations.all (fun mask => pinSource mask out)
        let bits := (plan.input v).get
        unless (List.range outputs.length).all (fun i => p.read bits i == reference[i]!) do
          throw (IO.userError "the compiled witness was not the least satisfying assignment")
        inputs := (bits,reference)::inputs
        boundaries := boundaries+1
    for (x,xref) in inputs do
      for (y,yref) in inputs do
        unless (p.signature x == p.signature y) == (xref == yref) do
          throw (IO.userError "the observational signature was not exact")
        for lo in List.range (outputs.length+2) do
          for hi in List.range (outputs.length+2) do
            let first := (List.range outputs.length).find? (fun i => lo ≤ i && i < hi && xref[i]! != yref[i]!)
            unless p.firstDifference x y lo hi == first && p.differenceVisits x y lo hi ≤ p.height do
              throw (IO.userError "the window difference was not the first change in the reference")
            windows := windows+1
  IO.println s!"{boundaries} admitted boundaries matched the exhaustive least assignments. {windows} ordered windows and all signatures matched the reference."

private def checkShared : IO Unit := do
  let plan := leastPlan clauses expose outputs
  let some unit := Program.ofRows plan.rows | throw (IO.userError "the repeated witness did not compile")
  let long := unit.repeatPow2 128
  let width := 8*(2^128 : Nat)
  let zero := (plan.input (pinSource 0)).get
  let two := (plan.input (pinSource 4)).get
  let both := (plan.input (pinSource 5)).get
  let middle := (plan.input (pinSource 2)).get
  let origin : Int := -(width : Int)
  let mark (i : Nat) : Point := (0,4*(origin+(i : Int))+1)
  let first := long.firstDifference zero two (width-5) width
  let visits := long.differenceVisits zero two (width-5) width
  unless long.width == width && unit.entryCount == 2 && long.entryCount == unit.entryCount &&
      long.signature both == long.signature middle && (long.firstDifference both middle 0 width).isNone &&
      long.differenceVisits both middle 0 width == 1 && first == some (width-4) && visits == 132 &&
      (long.firstDifference zero two (width-1) width).isNone &&
      long.differenceVisits zero two (width-1) width == 1 &&
      (List.range 4).all (fun t =>
        long.cellAt zero origin (width+t) (mark (width-4)) != long.cellAt two origin (width+t) (mark (width-4)) &&
        long.cellAt zero origin (width+t) (mark (width-5)) == long.cellAt two origin (width+t) (mark (width-5))) do
    throw (IO.userError "the huge ordered readout expanded or lost a shared context or marker")
  IO.println s!"The 8*2^128 ordered outputs kept {long.entryCount} root entries. Equivalent contexts took one visit, and the remote first change took {visits} visits at a 132-bit scale."

private def wideExpose : Fin 12 → Fin 14 := fun i => ⟨i.val,by omega⟩

private def wideClauses : List (Clause (Fin 14)) :=
  (List.finRange 12).map fun i => .arrow (wideExpose i) (if i.val < 6 then 12 else 13)

private def checkWide : IO Unit := do
  let s := summarize wideClauses wideExpose
  let plan := leastPlan wideClauses wideExpose [12,13,12,13]
  let some term := Program.ofRows plan.rows | throw (IO.userError "the 12-port plan was rejected")
  let x := (plan.input (pinSource 1)).get
  let y := (plan.input (pinSource 2)).get
  let z := (plan.input (pinSource 64)).get
  unless ([0,1,2,64,4095] : List Nat).all (fun mask => s.check (pinSource mask)) &&
      plan.key.length == 12 && term.entryCount == 2 && term.signature x == term.signature y &&
      term.signature x != term.signature z && term.firstDifference x z 0 4 == some 0 &&
      term.firstDifference x z 1 4 == some 1 do
    throw (IO.userError "the wide boundary lost independent inputs or confused observational equivalence")
  IO.println "The 12-port example kept all 12 input identities and two readout descriptions, with no valuation-pair table."

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1,.arrow 0 2,.arrow 1 0,.arrow 1 2,.arrow 2 0,.arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    fun (edge,i) => if mask.testBit i then some edge else none

private def checkEquivalence : IO Unit := do
  let cases : List (List (Clause (Fin 3))) := [[],[.pin 0 true],[.pin 2 false],[.pin 0 true,.pin 2 false],[.reject]]
  let assignments := (List.range 8).map (pinSource (k := 3))
  let rows : List (Row 3) := (true,[]) :: (List.range 8).map fun mask => (false,(List.finRange 3).filter (pinSource mask))
  let mut checked := 0
  for links in List.range 64 do
    for pins in cases do
      let source := graph links ++ pins
      let boundary := summarize source id
      let legal := assignments.filter fun v => source.all (eval v)
      for left in rows do
        for right in rows do
          unless rowImplies boundary left right == legal.all (fun v => !readRow v left || readRow v right) &&
              rowsEquivalent boundary left right == legal.all (fun v => readRow v left == readRow v right) do
            throw (IO.userError "the closure test disagreed with the complete boundary reference")
          match rowRefutation boundary (summarize_closed source id) left right with
          | none =>
            unless rowsEquivalent boundary left right do throw (IO.userError "a missing refutation hid a difference")
          | some witness =>
            unless boundary.check witness.value && readRow witness.value left != readRow witness.value right do
              throw (IO.userError "the distinguishing boundary was inadmissible or failed to distinguish the rows")
          checked := checked+1
  IO.println s!"{checked} row pairs matched the implication and equivalence references, including pins, cycles, and incompatible boundaries. Failed equivalence checks returned legal separating assignments."

private def quotientRows : List (Row 10) := (List.finRange 8).map fun i => (false,[0,⟨i.val+1,by omega⟩])

private def quotientArrows : List (Clause (Fin 10)) :=
  (List.finRange 8).map fun i => .arrow ⟨i.val+1,by omega⟩ 0

private def checkedDifference {p : Program 10} (s : Summary 10) (q : Quotient p s.Accepts)
    (left right lo hi : Nat) : IO (Option Nat) := do
  let x := pinSource left
  let y := pinSource right
  if admissible : s.check x = true ∧ s.check y = true then
    return q.firstDifference ((s.check_exact x).mp admissible.1) ((s.check_exact y).mp admissible.2) lo hi
  else
    throw (IO.userError "the quotient comparison test used an unadmitted assignment")

private def checkQuotient : IO Unit := do
  let some period := Program.ofRows quotientRows | throw (IO.userError "the quotient period could not compile")
  let p := period.repeatPow2 128
  let span := p.width
  let oldClauses := .pin 9 false :: quotientArrows
  let newClauses := .pin 9 true :: quotientArrows
  let narrowClauses := .pin 0 true :: oldClauses
  let relaxedClauses : List (Clause (Fin 10)) := [.pin 9 false]
  let old := summarize oldClauses id
  let changed := summarize newClauses id
  let narrow := summarize narrowClauses id
  let relaxed := summarize relaxedClauses id
  let q := Quotient.prepare p old (summarize_closed _ _)
  let some moved := q.retarget changed (summarize_closed _ _)
    | throw (IO.userError "an irrelevant pin edit should retain all cached equivalences")
  let some narrowed := q.retarget narrow (summarize_closed _ _)
    | throw (IO.userError "a narrower boundary should retain all cached equivalences")
  let fresh := Quotient.prepare p narrow (summarize_closed _ _)
  let rejected := q.retarget relaxed (summarize_closed _ _)
  let rebuilt := Quotient.prepare p relaxed (summarize_closed _ _)
  let some diagnosis := q.refute relaxed (summarize_closed _ _)
    | throw (IO.userError "the failed retarget lacked a refutation")
  let hit ← checkedDifference changed moved 512 515 (span-3) span
  let noDiff ← checkedDifference narrow narrowed 1 3 0 span
  let oldHit ← checkedDifference old q 0 3 0 span
  let recoveredHit ← checkedDifference relaxed rebuilt 0 4 0 span
  unless span == 8*(2^128 : Nat) && p.entryCount == 8 && q.entryCount == 1 && moved.entryCount == 1 &&
      narrowed.entryCount == 1 && fresh.entryCount == 0 && rejected.isNone && oldHit == some 0 &&
      rebuilt.entryCount == 8 && recoveredHit == some 1 &&
      hit == some (span-3) && noDiff.isNone && old.check (pinSource 0) && !old.check (pinSource 512) &&
      changed.check (pinSource 512) && !changed.check (pinSource 0) &&
      relaxed.check (pinSource 2) && p.firstDifference (pinSource 0) (pinSource 2) 0 span == some 0 &&
      relaxed.check (pinSource 4) && !old.check (pinSource 4) &&
      !readRow (pinSource 4) ((false,[0,1]) : Row 10) && p.firstDifference (pinSource 0) (pinSource 4) 0 span == some 1 &&
      relaxed.check diagnosis.witness.value &&
      readRow diagnosis.witness.value diagnosis.original != readRow diagnosis.witness.value diagnosis.representative &&
      (q.refute changed (summarize_closed _ _)).isNone do
    throw (IO.userError "an edit invalidated the wrong quotient or moved a far difference")
  IO.println "On 8*2^128 outputs, 8 syntax rows became one semantic cache entry. Reversing an irrelevant pin reused it, relaxing implications produced a refutation, and tightening enabled a fresh zero-entry cache."

private def checkIndexed : IO Unit := do
  let some period := Program.ofRows quotientRows | throw (IO.userError "the indexed period could not compile")
  let oldRules := .pin 9 false :: quotientArrows
  let movedRules := .pin 9 true :: quotientArrows
  let partialRules := .pin 8 false :: oldRules
  let relaxedRules : List (Clause (Fin 10)) := [.pin 9 false]
  let forcedRules := .pin 0 true :: oldRules
  let old := summarize oldRules id
  let moved := summarize movedRules id
  let limited := summarize partialRules id
  let relaxed := summarize relaxedRules id
  let forced := summarize forcedRules id
  let impossible := summarize (.reject :: oldRules) id
  let q := Quotient.prepare period old (summarize_closed _ _)
  let some unit := q.indexRows quotientRows | throw (IO.userError "indexed rows from the source were rejected")
  let p := unit.repeatPow2 128
  let width := p.source.width
  let shifted := BoundaryChanges.detect old moved
  let localEdit := BoundaryChanges.detect old limited
  let loosened := BoundaryChanges.detect old relaxed
  let fullGuard := q.retargetAffected (summarize_closed _ _) (summarize_closed _ _) shifted
  let partialGuard := q.retargetAffected (summarize_closed _ _) (summarize_closed _ _) localEdit
  let failedGuard := q.retargetAffected (summarize_closed _ _) (summarize_closed _ _) loosened
  let unknownModels := q.retargetAffected (summarize_closed _ _) (summarize_closed _ _)
    (BoundaryChanges.detect old impossible)
  let constant := Quotient.prepare period forced (summarize_closed _ _)
  let some fixed := constant.indexRows quotientRows | throw (IO.userError "the zero-class index was rejected")
  let x : Fin 10 → Bool := pinSource 512
  let y : Fin 10 → Bool := pinSource 515
  if compatible : fullGuard.1.isSome = true then
    have reuse : q.Compatible moved := (q.retargetAffected_isSome (summarize_closed _ _)
      (summarize_closed _ _) shifted).mp compatible
    if legal : moved.check x = true ∧ moved.check y = true then
      let a := (moved.check_exact x).mp legal.1
      let b := (moved.check_exact y).mp legal.2
      let hit := p.firstDifference reuse a b (width-3) width
      let visits := p.differenceVisits reuse a b (width-3) width
      unless width == 8*(2^128 : Nat) && p.entryCount == 1 && p.source.entryCount == 8 &&
          fixed.entryCount == 0 && (q.indexRows [(false,[9])]).isNone && (q.indexRows []).isNone &&
          fullGuard.2 == 0 && partialGuard.2 == 1 && partialGuard.1.isSome &&
          unknownModels.2 == 8 && unknownModels.1.isSome &&
          failedGuard.2 == 8 && failedGuard.1.isNone && hit == some (width-3) && visits == 132 &&
          hit == p.source.firstDifference x y (width-3) width do
        throw (IO.userError "the shared class index or the affected-port guard changed a result or a work count")
      IO.println s!"On 8*2^128 outputs, the far query visited {visits} nodes with at most one class per table. The edits selected {fullGuard.2}, {partialGuard.2}, and {failedGuard.2} of 8 substitutions for revalidation."
    else
      throw (IO.userError "an admissible input pair was rejected after moving a pin")
  else
    throw (IO.userError "an unobserved port should not invalidate the class dictionary")

private def checkIndexedSmall : IO Unit := do
  let rows : List (Row 3) := [(false,[0,1]),(true,[]),(false,[2]),(false,[0]),(false,[]),(false,[0,1])]
  let some base := Program.ofRows rows | throw (IO.userError "the mixed six-row index did not compile")
  let boundary := summarize ([.arrow 1 0] : List (Clause (Fin 3))) id
  let q := Quotient.prepare base boundary (summarize_closed _ _)
  let some checked := q.indexRows rows | throw (IO.userError "mixed rows failed class lookup")
  unless checked.entryCount == 2 do throw (IO.userError "the two independent classes were merged")
  let mut cases := 0
  for a in List.range 8 do
    for b in List.range 8 do
      let x := pinSource a
      let y := pinSource b
      if legal : boundary.check x = true ∧ boundary.check y = true then
        let fitsX := (boundary.check_exact x).mp legal.1
        let fitsY := (boundary.check_exact y).mp legal.2
        for lo in List.range 8 do
          for hi in List.range 8 do
            let wanted := base.firstDifference x y lo hi
            unless checked.firstDifference q.compatible_self fitsX fitsY lo hi == wanted do
              throw (IO.userError "a two-class window changed its first difference")
            cases := cases+1
  IO.println s!"{cases} windows with two distinct class names, four constant or repeated occurrences, and constrained boundaries matched the raw source."

def main : IO Unit := do
  checkSmall
  checkShared
  checkWide
  checkEquivalence
  checkQuotient
  checkIndexed
  checkIndexedSmall

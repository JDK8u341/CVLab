import CVLab.HighLifePersistentDirectory

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def factor (j : Nat) : WitnessTransfer 3 3 :=
  ⟨Vector.ofFn fun i => (j+i.val)%11 == 0,
   Vector.ofFn fun i => Vector.ofFn fun t => (t.val+1)%3 == i.val && (j+i.val)%7 != 0⟩

private def ordered (a b : Nat × Nat) : Bool :=
  decide (a.1 < b.1) || (a.1 == b.1 && decide (a.2 ≤ b.2))

private def pairedBatch (tree : TransferIndex (fun _ => 3) start stop height) (pending : List (Nat × Nat)) :
    IO (Nat × Nat) := do
  let input := Vector.ofFn fun i : Fin 3 => i == 0
  if fit : pending.all (fun q => decide (start ≤ q.1 ∧ q.1 ≤ stop)) = true then
    have inside (q : Nat × Nat) (member : q ∈ pending) : start ≤ q.1 ∧ q.1 ≤ stop :=
      of_decide_eq_true (List.all_eq_true.mp fit q member)
    let (answers, applied) := tree.readBatch pending input inside
    unless (answers.map Prod.fst).mergeSort ordered == pending.mergeSort ordered do
      throw (IO.userError "batch lost the identity or multiplicity of a request")
    let mut separate := 0
    for answer in answers do
      let ((cut, _), bits) := answer
      if lo : start ≤ cut then
        if hi : cut ≤ stop then
          let (reference, cost) := tree.readCutCounted cut lo hi input.get
          unless reference == bits do throw (IO.userError s!"a shared assignment disagreed at cut {cut}")
          separate := separate+cost
        else throw (IO.userError "a returned cut exceeds the index")
      else throw (IO.userError "a returned cut precedes the index")
    let interior := pending.filter (fun q => decide (q.1 < stop))
    let terminal := if interior.length == pending.length then 0 else 1
    unless applied <= cutApplicationBudget interior.length height 1 + terminal && applied <= separate do
      throw (IO.userError "the shared batch exceeded its level budget")
    pure (applied, separate)
  else throw (IO.userError "invalid input in the batch fixture")

private def generic : IO Unit := do
  let packed := TransferIndex.build factor 0 12
  let terminal := packed.1
  let tree := packed.2
  let dense := (List.range (terminal+1)).reverse.map fun cut => (cut, cut)
  let clustered := (List.range 128).reverse.map fun j => (1900+j, j)
  let (denseWork, denseSeparate) ← pairedBatch tree dense
  let (clusterWork, clusterSeparate) ← pairedBatch tree clustered
  let repeated := (List.range 64).map fun j => (terminal, j)
  let (terminalWork, terminalSeparate) ← pairedBatch tree (repeated ++ [(terminal,0)])
  let (emptyWork, _) ← pairedBatch tree []
  let shift := TransferIndex.build factor 13 8
  let _ ← pairedBatch shift.2 [(269,17),(13,0),(141,1),(140,0),(142,2),(141,2),(141,2)]
  unless denseWork == terminal && clusterWork < clusterSeparate && terminalWork == 1 && emptyWork == 0 do
    throw (IO.userError "expected reduction in separate transfer applications")
  IO.println s!"At 4097 cuts the batch used {denseWork} applications and individual queries used {denseSeparate}."
  IO.println s!"At 128 neighboring cuts the batch used {clusterWork} applications and individual queries used {clusterSeparate}."
  IO.println s!"At the final cut the repeated batch used {terminalWork} application across {terminalSeparate} requests. Shifted cuts and empty requests also agreed."

private def source (body : List (Clause (Fin 3))) : NamedNetwork 3 3 := .leaf body id
private def carrier : Prepared (source [.arrow 1 2]) := Prepared.build _
private def before : Prepared (source [.arrow 0 1]) := Prepared.build _
private def after : Prepared (source [.arrow 1 0]) := Prepared.build _

private def route (depth : Nat) (stop : Nat := 0) : List (RouteFrame 3 3) :=
  (List.range depth).map fun j =>
    let a : Assembly 3 3 3 := ⟨3,id,id,fun i => if j+1+stop == depth && i.val == 0 then 1 else i,[]⟩
    if j%2 == 0 then .left a carrier else .right a carrier

private def batch (cache : IndexedRoute 3 3) (directory : cache.Directory)
    (pending : List (Nat × (Nat × RouteExit 3))) (v : Vector Bool 3) :
    IO (List ((Nat × (Nat × RouteExit 3)) × Option Bool) × Nat) := do
  if good : pending.all (fun q => decide (q.1 < cache.length)) = true then
    pure (directory.queryBatch pending v (fun q member => of_decide_eq_true (List.all_eq_true.mp good q member)))
  else throw (IO.userError "a query must exit at a real frame")

private def actual : IO Unit := do
  let depth := 131
  let frames := route depth
  let original := IndexedRoute.prepare frames before.view.summary before.summary_closed
  let updated := original.replace after.view.summary after.summary_closed
  let directory := updated.cache.directory
  let reference := (RouteFrame.path frames).apply after
  let pending := (List.range depth).reverse.flatMap fun cut =>
    [(cut,(3*cut,.bag 0)), (cut,(3*cut+1,.sibling (.leaf 0))), (cut,(3*cut+2,.bag 9))]
  let mut checked := 0
  for mask in [:8] do
    let v := Vector.ofFn fun i : Fin 3 => mask.testBit i.val
    if updated.cache.root.check v.get then
      let (values,_) ← batch updated.cache directory pending v
      let order := fun q : Nat × (Nat × RouteExit 3) => (q.1,q.2.1)
      unless (values.map (order ∘ Prod.fst)).mergeSort ordered == (pending.map order).mergeSort ordered do
        throw (IO.userError "the directory lost requested tags")
      for ((cut, (_, exit)), bit) in values do
        let some frame := frames[cut]? | throw (IO.userError "the reference has no such route frame")
        let address := (RouteFrame.path (frames.take cut)).address (frame.exitAddress exit)
        unless bit == reference.view.query v.get address do
          throw (IO.userError s!"off-route read differs from the nested witness at {cut}")
        checked := checked+1
  IO.println s!"Compared {checked} local bag and sibling results to nested address reads after an edit."

private def deep : IO Unit := do
  let depth := 4093
  let frames := route depth
  let original := IndexedRoute.prepare frames before.view.summary before.summary_closed
  let updated := original.replace after.view.summary after.summary_closed
  let v := Vector.ofFn fun _ : Fin 3 => true
  let pending : List (Nat × (Nat × RouteExit 3)) :=
    [(depth-1,(0,.bag 0)), (0,(1,.bag 0)), (depth-1,(2,.sibling (.leaf 0))),
     (2048,(3,.sibling (.leaf 0))), (depth-1,(4,.bag 9)), (depth-1,(0,.bag 0))]
  let (old, _) ← batch original original.directory pending v
  let (fresh, work) ← batch updated.cache updated.cache.directory pending v
  let values := fun rows : List ((Nat × (Nat × RouteExit 3)) × Option Bool) =>
    (rows.map fun (q, bit) => (q.2.1, bit)).mergeSort (fun left right => decide (left.1 ≤ right.1))
  unless updated.closures == 1 && original.root.check v.get && updated.cache.root.check v.get &&
      values old == [(0,some false),(0,some false),(1,some true),(2,some false),(3,some true),(4,none)] &&
      values fresh == [(0,some true),(0,some true),(1,some true),(2,some true),(3,some true),(4,none)] do
    throw (IO.userError "the deep edit did not produce the expected local and sibling bits")
  IO.println s!"Read the changed bag and sibling bits at cut {depth-1} of a {depth}-frame route with {work} shared boundary applications across all six requests."

private def shared (cache : IndexedRoute 3 3) (dir : cache.PersistentDirectory)
    (pending : List (Nat × (Nat × RouteExit 3))) (v : Vector Bool 3) : IO (ExitReads 3 Nat) := do
  if good : pending.all (fun q => decide (q.1 < cache.length)) = true then
    pure (dir.queryBatch pending v (fun q member => of_decide_eq_true (List.all_eq_true.mp good q member)))
  else throw (IO.userError "a grouped query names a missing frame")

private def packedResults (res : ExitReads 3 Nat) : List ((Nat × Nat) × Option Bool) :=
  (res.results.map (fun (q, bit) => ((q.1, q.2.1), bit))).mergeSort (fun one two => ordered one.1 two.1)

private def checkEdit (frames : List (RouteFrame 3 3)) {program : NamedNetwork 3 3} (leaf : Prepared program)
    (cache : IndexedRoute 3 3) (dir : cache.PersistentDirectory) (expected : Nat) :
    IO (Σ updated : IndexedRoute 3 3, updated.PersistentDirectory) := do
  let patch := dir.replace leaf.view.summary leaf.summary_closed
  let updated := patch.routeEdit.cache
  let updatedDir := patch.directory
  unless patch.routeEdit.closures == expected && patch.work.leaves == expected &&
      patch.work.branches <= expected-1+2*cache.height && (expected != 0 || patch.work.branches == 0) do
    throw (IO.userError "unexpected persistent row reconstruction count")
  let pending := (List.range frames.length).reverse.flatMap fun cut =>
    [(cut,(cut,.bag 0)),(cut,(cut+frames.length,.sibling (.leaf 0))),(cut,(cut+2*frames.length,.bag 9))]
  let witness := (RouteFrame.path frames).apply leaf
  for mask in [:8] do
    let values := Vector.ofFn fun i : Fin 3 => mask.testBit i.val
    if updated.root.check values.get then
      let result ← shared updated updatedDir pending values
      unless result.results.length == pending.length && result.closures == frames.length do
        throw (IO.userError "three exit requests per cut must use one closure")
      let mut reference := []
      for request in pending do
        let (cut, (tag, exit)) := request
        let some frame := frames[cut]? | throw (IO.userError "invalid reference address")
        let address := (RouteFrame.path (frames.take cut)).address (frame.exitAddress exit)
        reference := ((cut, tag), witness.view.query values.get address) :: reference
      unless packedResults result == reference.mergeSort (fun one two => ordered one.1 two.1) do
        throw (IO.userError "persistent grouped reads disagree with nested witnesses")
  unless (updatedDir.get frames.length).isNone && (updatedDir.get (frames.length+1)).isNone do
    throw (IO.userError "padded directory slots should read as absent")
  pure ⟨updated, updatedDir⟩

private def persistent : IO Unit := do
  let depth := 131
  for stop in [0,1,7,63,129,130,131] do
    let frames := route depth stop
    let saved := IndexedRoute.prepare frames before.view.summary before.summary_closed
    let dir := saved.persistentDirectory
    let expected := min (stop+1) depth
    let first ← checkEdit frames after saved dir expected
    let second ← checkEdit frames before first.1 first.2 expected
    let _ ← checkEdit frames before second.1 second.2 0
    let _ ← checkEdit frames before saved dir 0
  IO.println "Compared all 131 cuts after 28 edits, including retained snapshots, equivalent interfaces, and full-route replacement."

private def deepPersistent : IO Unit := do
  let depth := 4093
  let frames := route depth
  let beforeCache := IndexedRoute.prepare frames before.view.summary before.summary_closed
  let dir := beforeCache.persistentDirectory
  let patch := dir.replace after.view.summary after.summary_closed
  let afterCache := patch.routeEdit.cache
  let pending : List (Nat × (Nat × RouteExit 3)) :=
    (List.range 4096).map fun j =>
      if j%4 == 0 then (0,(j,.bag 0))
      else if j%4 == 1 then (2048,(j,.sibling (.leaf 0)))
      else if j%4 == 2 then (depth-1,(j,.sibling (.leaf 0)))
      else (depth-1,(j,.bag 0))
  let v := Vector.ofFn fun _ : Fin 3 => true
  let old ← shared beforeCache dir pending v
  let new ← shared afterCache patch.directory pending v
  let empty ← shared afterCache patch.directory [] v
  unless patch.routeEdit.closures == 1 && patch.work.leaves == 1 && patch.work.branches == 12 &&
      old.closures == 3 && new.closures == 3 && new.applications == 10 &&
      empty.results.isEmpty && empty.closures == 0 && empty.applications == 0 do
    throw (IO.userError "the deep example must reuse all but one directory row and open only three bags")
  let expected := fun edited => pending.map (fun q => ((q.1,q.2.1), some (edited || q.1 != depth-1)))
  unless packedResults old == (expected false).mergeSort (fun one two => ordered one.1 two.1) &&
      packedResults new == (expected true).mergeSort (fun one two => ordered one.1 two.1) do
    throw (IO.userError "a deep persistent read returned wrong bits or lost request identities")
  IO.println s!"In a {depth}-frame route the edit rebuilt {patch.work.leaves} directory leaf and {patch.work.branches} branches."
  IO.println s!"The batch of {pending.length} exits used {new.closures} bag closures and {new.applications} transfer applications."

def main : IO Unit := do
  generic
  actual
  deep
  persistent
  deepPersistent

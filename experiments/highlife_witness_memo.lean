import CVLab.HighLifeIndexedWitnessMemo

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def bits (mask : Nat) (i : Fin 3) : Bool := mask.testBit i.val

private def transfer (one two : Nat) : WitnessTransfer 3 2 :=
  ⟨Vector.replicate 2 false, Vector.ofFn (fun out => Vector.ofFn (bits (if out == 0 then one else two)))⟩

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1, .arrow 0 2, .arrow 1 0, .arrow 1 2, .arrow 2 0, .arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    (fun (edge, i) => if mask.testBit i then some edge else none)

private def partialOrder : Summary 3 := summarize ([.arrow 0 1, .arrow 1 0, .arrow 1 2] : List (Clause (Fin 3))) id

private theorem onlyTwoClasses : (transfer 3 6).minimalKey partialOrder [1,0,1] = [0,2] := by decide

private def small : IO Unit := do
  let outputs : List (Fin 2) := [1,0,1]
  let candidates := (List.range 8).map fun bitmap => (List.finRange 3).filter (bits bitmap)
  let pins : List (List (Clause (Fin 3))) := [[],[.pin 0 true],[.pin 2 false],[.pin 0 true,.pin 2 false],[.reject]]
  let mut cases := 0
  for edges in List.range 64 do
    for extra in pins do
      let summary := summarize (graph edges ++ extra) id
      let models := ((List.range 8).map bits).filter summary.check
      for a in List.range 8 do
        for b in List.range 8 do
          let test := transfer a b
          let optimal := test.minimalKey summary outputs
          let enough := fun key : List (Fin 3) => models.all (fun x => models.all fun y =>
            key.map x != key.map y || outputs.map (test.run x) == outputs.map (test.run y))
          let projected := test.project summary outputs
          unless enough optimal && candidates.all (fun key => !(enough key) || optimal.length ≤ key.length) do
            throw (IO.userError s!"an insufficient or nonminimum key on graph {edges}, rows {a} and {b}")
          unless projected.key == optimal && models.all (fun v => projected.read (projected.input v) == outputs.map (test.run v)) do
            throw (IO.userError "the projected readout did not preserve the output list")
          cases := cases+1
  IO.println s!"Compared {cases} joint minimal keys with all coordinate subsets on three ports, and verified each projected readout."

private def leaf (body : List (Clause (Fin 8))) : NamedNetwork 8 8 := .leaf body id
private def priorLeaf : Prepared (leaf [.arrow 0 1]) := Prepared.build _
private def changedLeaf : Prepared (leaf [.arrow 1 0]) := Prepared.build _
private def sibling : Prepared (leaf [.arrow 1 2]) := Prepared.build _
private def route (depth : Nat) : List (RouteFrame 8 8) :=
  (List.range depth).map fun j =>
    let a : Assembly 8 8 8 := ⟨8, id, id, fun i => if j+1 == depth && i.val == 0 then 1 else i, []⟩
    if j%2 == 0 then .left a sibling else .right a sibling

private def rootRequest (mask : Nat) (i : Fin 8) : Bool := mask.testBit i.val

private def stress (cache : IndexedRoute 8 8) (cut : Nat) (inside : cut ≤ cache.length) : IO Unit := do
  let outputs : List (Fin 8) := [0,1,0]
  let empty := cache.prepareCutMemo cut inside outputs
  let mut memo := empty
  let mut misses := 0
  let mut hits := 0
  let mut rejected := 0
  let mut readRows := 0
  let mut copied := 0
  let references := (memo.memo.plan.rows.map (fun row => row.2.length)).sum
  unless memo.memo.key == [0] && references == 3 do
    throw (IO.userError "the projected readout must refer to exactly one input class and retain three rows")
  for mask in List.range 256 do
    let input := rootRequest mask
    match memo.readChecked input with
    | none =>
      unless !cache.root.check input do throw (IO.userError "a legal request was rejected")
      rejected := rejected+1
    | some run =>
      unless cache.root.check input && run.step.values == outputs.map (cache.readCut cut inside input).get do
        throw (IO.userError "memoized reading disagrees with the cut")
      memo := run.resume
      if run.step.hit then hits := hits+1 else misses := misses+1
      readRows := readRows+run.step.rows
      copied := copied+run.step.nodes
  let positive := rootRequest 7
  let negative := rootRequest 0
  let some again := memo.readChecked positive | throw (IO.userError "positive request is legal")
  let some old := empty.readChecked positive | throw (IO.userError "positive request is legal for the old snapshot")
  unless again.step.hit && !old.step.hit && old.step.values == again.step.values do
    throw (IO.userError "retained snapshots must not acquire cache entries from later snapshots")
  unless hits == 94 && misses == 2 && rejected == 160 && readRows == 6 && copied == 4 do
    throw (IO.userError s!"unexpected deep memo budget: {hits} hits, {misses} misses, {rejected} rejected, {readRows} rows, {copied} trie nodes")
  let edit := cache.replace changedLeaf.view.summary changedLeaf.summary_closed
  have onward : cut ≤ edit.cache.length := by simpa only [edit, IndexedRoute.replace_length] using inside
  let some moved := memo.tryMove changedLeaf.view.summary changedLeaf.summary_closed edit rfl onward
    | throw (IO.userError "the unchanged prefix and equal root should permit moving the memo")
  for v in [negative, positive] do
    let some run := moved.readChecked v | throw (IO.userError "a migrated legal request was rejected")
    unless run.step.hit && run.step.rows == 0 && run.step.nodes == 0 &&
        run.step.values == outputs.map (edit.cache.readCut cut onward v).get do
      throw (IO.userError "the migrated memo did not preserve its two exact entries")
  let terminal := cache.prepareCutMemo cache.length (Nat.le_refl _) outputs
  let some warmed := terminal.readChecked positive | throw (IO.userError "the terminal may be admitted")
  have terminalFit : cache.length ≤ edit.cache.length := by simp only [edit, IndexedRoute.replace_length]; exact Nat.le_refl _
  unless edit.closures == 1 && (warmed.resume.tryMove changedLeaf.view.summary changedLeaf.summary_closed edit rfl terminalFit).isNone do
    throw (IO.userError "a cut across the changed segment should not be migrated")
  IO.println s!"On a {cache.length}-frame route, the key used one of eight ports. Of 96 legal requests, {hits} hit and {misses} evaluated {readRows} rows in total."
  IO.println s!"The sparse plan stored {references} key references across its three requested outputs."
  IO.println "A stable edit preserved both populated entries for the earlier cut, and refused migration at the edited terminal cut."

private def changedAdmission : IO Unit := do
  let cache := IndexedRoute.prepare ([] : List (RouteFrame 8 8)) priorLeaf.view.summary priorLeaf.summary_closed
  let memo := cache.prepareCutMemo 0 (Nat.zero_le _) [0]
  let edit := cache.replace changedLeaf.view.summary changedLeaf.summary_closed
  let some warmed := memo.readChecked (rootRequest 0) | throw (IO.userError "the zero request should be legal")
  unless edit.closures == 0 &&
    (warmed.resume.tryMove changedLeaf.view.summary changedLeaf.summary_closed edit rfl (Nat.zero_le _)).isNone do
      throw (IO.userError "a changed model set must refuse migration even at the root cut")

private def contractedAdmission : IO Unit := do
  let loose := Prepared.build (leaf [])
  let tight := Prepared.build (leaf [.pin 0 false])
  let cache := IndexedRoute.prepare ([] : List (RouteFrame 8 8)) loose.view.summary loose.summary_closed
  let target := cache.prepareCutMemo 0 (Nat.zero_le _) [0]
  let some seeded := target.readChecked (rootRequest 0) | throw (IO.userError "zero should be legal in the loose model")
  let edit := cache.replace tight.view.summary tight.summary_closed
  let some restricted := seeded.resume.tryMove tight.view.summary tight.summary_closed edit rfl (Nat.zero_le _)
    | throw (IO.userError "a stricter root with the same prefix should retain the memo")
  let some checked := restricted.readChecked (rootRequest 0) | throw (IO.userError "zero should still be legal")
  let newer := edit.cache.prepareCutMemo 0 (Nat.zero_le _) [0]
  unless checked.step.hit && checked.step.values == [false] && (restricted.readChecked (rootRequest 1)).isNone &&
      restricted.memo.key.length == 1 && newer.memo.key.isEmpty do
    throw (IO.userError "a stricter root should reuse the old key even if it admits a shorter key")
  let undo := edit.cache.replace loose.view.summary loose.summary_closed
  unless (restricted.tryMove loose.view.summary loose.summary_closed undo rfl (Nat.zero_le _)).isNone do
    throw (IO.userError "loosening a root should fail the migration check")
  IO.println "A strict contraction kept a cached entry, and the reverse expansion required a new plan."

def main : IO Unit := do
  small
  let depth := 4093
  let cache := IndexedRoute.prepare (route depth) priorLeaf.view.summary priorLeaf.summary_closed
  let cut := 2048
  if inside : cut ≤ cache.length then stress cache cut inside
  else throw (IO.userError "expected a deep indexed route")
  changedAdmission
  contractedAdmission

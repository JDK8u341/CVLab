import CVLab.HighLifeConditionalWitnessMemo

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def request {k : Nat} (mask : Nat) (i : Fin k) : Bool := mask.testBit i.val

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1, .arrow 0 2, .arrow 1 0, .arrow 1 2, .arrow 2 0, .arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    (fun (edge, i) => if mask.testBit i then some edge else none)

private def exhaustive : IO Unit := do
  let inputs := (List.range 8).map (request (k := 3))
  let keys := inputs.map fun bits => (List.finRange 3).filter bits
  let pins : List (List (Clause (Fin 3))) := [[], [.pin 0 true], [.pin 2 false], [.pin 0 true,.pin 2 false], [.reject]]
  let outputs : List (Fin 2) := [1,0,1]
  let mut checked := 0
  for edges in List.range 64 do
    for pins in pins do
      let root := summarize (graph edges ++ pins) id
      let admitted := inputs.filter root.check
      for bitmap in List.range 8 do
        let transfer : WitnessTransfer 3 2 := ⟨Vector.ofFn (fun out => out == 1 && bitmap%2 == 0),
          Vector.ofFn fun out => Vector.ofFn fun i => if out == 0 then request bitmap i else !request bitmap i⟩
        let original := transfer.project root outputs
        for outer in keys do
          for v in admitted do
            let fiber := admitted.filter (fun w => outer.map w == outer.map v)
            let specialized := original.specialize root outer v
            let answers := fiber.map fun w => outputs.map (transfer.run w)
            let sample := outputs.map (transfer.run v)
            let constant := sample.zipIdx |>.map (fun (bit, i) =>
              if answers.all (fun answer => answer[i]? == some bit) then some bit else none)
            unless specialized.key == transfer.fiberKey root outer v outputs && specialized.constantMask == constant do
              throw (IO.userError s!"different key or constants on graph {edges}, row {bitmap}, outer {outer}")
            unless fiber.all (fun w => specialized.read (specialized.input w) == outputs.map (transfer.run w)) do
              throw (IO.userError "specialization disagrees with the original dense transfer")
            checked := checked+1
  IO.println s!"Compared {checked} sparse conditional plans with the dense key and finite fiber reference."

private def inspect {n k : Nat} (route : IndexedRoute n k) (cut : Nat) (inside : cut ≤ route.length)
    (outputs : List (Fin k)) (fresh : route.CutMemo cut inside outputs) {outer : List (Fin k)}
    (state : ConditionalWitnessMemo route.root fresh.memo.plan outer) (v : Fin k → Bool) (key : List (Fin k))
    (compilations rows : Nat) (hit : Bool) : IO (ConditionalWitnessMemo route.root fresh.memo.plan outer) := do
  let some result := state.readChecked v | throw (IO.userError "fixture must pass root admission")
  unless result.inner.values == outputs.map (route.readCut cut inside v).get do
    throw (IO.userError "conditional memo changed the cut result")
  unless result.inner.cache.key == key && result.compilations == compilations && result.inner.rows == rows &&
      result.inner.hit == hit && result.outerNodes == (if hit then 0 else outer.length+1) &&
      result.inner.nodes == (if hit then 0 else key.length+1) do
    throw (IO.userError s!"unexpected work: compiled {result.compilations}, key {result.inner.cache.key}, evaluated {result.inner.rows}, hit {result.inner.hit}")
  pure result.state

private def distinct : IO Unit := do
  let previous : NamedNetwork 16 16 := .leaf [.arrow 0 1,.arrow 1 0] id
  let replacement : NamedNetwork 16 16 := .leaf [.arrow 0 1] id
  let ready := Prepared.build previous
  let edited := Prepared.build replacement
  let old := IndexedRoute.prepare ([] : List (RouteFrame 16 16)) ready.view.summary ready.summary_closed
  let new := (old.replace edited.view.summary edited.summary_closed).cache
  let outputs := List.finRange 16
  let oldMemo := old.prepareCutMemo 0 (Nat.zero_le _) outputs
  let fresh := new.prepareCutMemo 0 (Nat.zero_le _) outputs
  let start := fresh.prepareConditional oldMemo.memo
  unless oldMemo.memo.key.length == 15 && fresh.memo.key.length == 16 do throw (IO.userError "unexpected global keys")
  let a ← inspect new 0 (Nat.zero_le _) outputs fresh start (request 0) [1] 1 1 false
  let b ← inspect new 0 (Nat.zero_le _) outputs fresh a (request 2) [1] 0 1 false
  let c ← inspect new 0 (Nat.zero_le _) outputs fresh b (request 3) [] 1 0 false
  let d ← inspect new 0 (Nat.zero_le _) outputs fresh c (request 0) [1] 0 0 true
  let e ← inspect new 0 (Nat.zero_le _) outputs fresh d (request 3) [] 0 0 true
  let _ ← inspect new 0 (Nat.zero_le _) outputs fresh start (request 2) [1] 1 1 false
  unless (e.readChecked (request 1)).isNone do throw (IO.userError "a warm entry must not admit an illegal input")
  IO.println "Sixteen distinct outputs used a one-port inner key on the split fiber and an empty inner key on the fixed fiber."

private def stale : IO Unit := do
  let previous : NamedNetwork 3 3 := .leaf [.pin 1 false] id
  let replacement : NamedNetwork 3 3 := .leaf [.pin 1 true] id
  let ready := Prepared.build previous
  let edited := Prepared.build replacement
  let old := IndexedRoute.prepare ([] : List (RouteFrame 3 3)) ready.view.summary ready.summary_closed
  let new := (old.replace edited.view.summary edited.summary_closed).cache
  let outputs : List (Fin 3) := [1]
  let some prior := (old.prepareCutMemo 0 (Nat.zero_le _) outputs).readChecked (request 0)
    | throw (IO.userError "old fixed value must be legal")
  let fresh := new.prepareCutMemo 0 (Nat.zero_le _) outputs
  let start := fresh.prepareConditional prior.resume.memo
  let some result := start.readChecked (request 2) | throw (IO.userError "new fixed value must be legal")
  unless prior.step.values == [false] && result.inner.values == [true] && result.inner.rows == 0 &&
      result.inner.cache.key.isEmpty && result.compilations == 1 do
    throw (IO.userError "a fixed replacement must fill the new bit without evaluating a row")
  let _ ← inspect new 0 (Nat.zero_le _) outputs fresh result.state (request 6) [] 0 0 true
  IO.println "A stale false bit was replaced by a certified true constant with zero row evaluations."

private def leaf (clauses : List (Clause (Fin 3))) : NamedNetwork 3 3 := .leaf clauses id

private def contributor : Prepared (leaf [.arrow 1 2]) := Prepared.build _

private def frames (depth : Nat) : List (RouteFrame 3 3) :=
  (List.range depth).map fun j =>
    let a : Assembly 3 3 3 := ⟨3,id,id,fun i => if j+1 == depth && i.val == 0 then 1 else i,[]⟩
    if j%2 == 0 then .left a contributor else .right a contributor

private def deep : IO Unit := do
  let prepared := Prepared.build (leaf [.arrow 0 1])
  let original := IndexedRoute.prepare (frames 4093) prepared.view.summary prepared.summary_closed
  let changed := Prepared.build (leaf [.arrow 1 0])
  let edit := original.replace changed.view.summary changed.summary_closed
  let new := edit.cache
  let inside : original.length ≤ new.length := by simp only [new, edit, IndexedRoute.replace_length]; exact Nat.le_refl _
  let outputs := (0 : Fin 3) :: List.replicate 8191 (2 : Fin 3)
  let old := original.prepareCutMemo original.length (Nat.le_refl _) outputs
  let fresh := new.prepareCutMemo original.length inside outputs
  let start := fresh.prepareConditional old.memo
  unless edit.closures == 1 && old.memo.key == [2] do throw (IO.userError "unexpected edit fixture")
  let a ← inspect new original.length inside outputs fresh start (request 7) [0] 1 1 false
  let b ← inspect new original.length inside outputs fresh a (request 4) [0] 0 1 false
  let c ← inspect new original.length inside outputs fresh b (request 7) [0] 0 0 true
  let _ ← inspect new original.length inside outputs fresh c (request 0) [] 1 0 false
  IO.println s!"After the {original.length}-frame edit, the split fiber evaluated one out of 8192 requested positions on each inner miss."

def main : IO Unit := do
  exhaustive
  distinct
  stale
  deep

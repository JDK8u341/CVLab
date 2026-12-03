import CVLab.HighLifeIndexedRowMemo
import CVLab.HighLifeConditionalFiberKey

open CVLab CVLab.HighLifeRowBlocks CVLab.HighLifeRowBlocks.Clause

private def request (mask : Nat) (i : Fin 3) : Bool := mask.testBit i.val
private def leaf (clauses : List (Clause (Fin 3))) : NamedNetwork 3 3 := .leaf clauses id

private def graph (mask : Nat) : List (Clause (Fin 3)) :=
  (([.arrow 0 1, .arrow 0 2, .arrow 1 0, .arrow 1 2, .arrow 2 0, .arrow 2 1] : List (Clause (Fin 3))).zipIdx).filterMap
    (fun (edge, i) => if mask.testBit i then some edge else none)

private def table (mask : Nat) (forced : Bool) : WitnessTransfer 3 2 :=
  ⟨Vector.ofFn (fun out => out == 1 && forced), Vector.ofFn fun out =>
    Vector.ofFn fun i => if out == 0 then request mask i else !request mask i⟩

private def exhaustive : IO Unit := do
  let settings := (List.range 8).map request
  let keys := (List.range 8).map fun bits => (List.finRange 3).filter (request bits)
  let choices : List (List (Clause (Fin 3))) := [[], [.pin 0 true], [.pin 2 false], [.pin 0 true,.pin 2 false], [.reject]]
  let outputs : List (Fin 2) := [1,0,1]
  let answers := (List.range 8).map fun i => [i.testBit 0, i.testBit 1, i.testBit 2]
  let mut checked := 0
  for edges in List.range 64 do
    for pins in choices do
      let root := summarize (graph edges ++ pins) id
      let legal := settings.filter root.check
      for bitmap in List.range 8 do
        let transfer := table bitmap (bitmap%2 == 0)
        let plan := transfer.project root outputs
        for key in keys do
          for v in legal do
            let fiber := legal.filter (fun w => key.map w == key.map v)
            if bitmap == 0 then
              let fixed := root.fiberSummary key v
              unless settings.all (fun w => fixed.check w == (root.check w && key.map w == key.map v)) do
                throw (IO.userError "the compact summary admitted a valuation outside its fiber")
            for answer in answers do
              let exact := (outputs.zip answer).map fun (out, bit) =>
                if fiber.all (fun w => transfer.run w out == bit) then some bit else none
              let verdict := plan.classifyRows root key v answer
              unless verdict.mask == exact do
                throw (IO.userError s!"row verdict disagreed on graph {edges}, row {bitmap}, key {key}")
              checked := checked+outputs.length
  IO.println s!"Compared {checked} individual row decisions with full enumeration on three-port fibers."

private def inspect (cache : IndexedRoute 3 3) (cut : Nat) (fits : cut ≤ cache.length) (outputs : List (Fin 3))
    (state : cache.RowFiberMemo cut fits outputs) (v : Fin 3 → Bool) (checks retained computed : Nat) (hit : Bool) :
    IO (cache.RowFiberMemo cut fits outputs) := do
  let some result := state.readChecked v | throw (IO.userError "fixture must pass new root admission")
  unless result.values == outputs.map (cache.readCut cut fits v).get do
    throw (IO.userError "row splicing changed the ordered output")
  unless result.checked == checks && result.guardNodes == checks*(state.guard.key.length+1) &&
      result.reusedRows == retained && result.freshRows == computed && result.hit == hit &&
      result.freshNodes == (if hit || retained == outputs.length then 0 else state.plan.key.length+1) do
    throw (IO.userError s!"unexpected work: checked {result.checked}, retained {result.reusedRows}, evaluated {result.freshRows}, hit {result.hit}")
  pure result.state

private def expanded : IO Unit := do
  let narrow := Prepared.build (leaf [.arrow 0 1,.arrow 1 0])
  let broad := Prepared.build (leaf [.arrow 0 1])
  let old := IndexedRoute.prepare ([] : List (RouteFrame 3 3)) narrow.view.summary narrow.summary_closed
  let new := (old.replace broad.view.summary broad.summary_closed).cache
  let outputs : List (Fin 3) := [1,2,1,0,2]
  let original := old.prepareCutMemo 0 (Nat.zero_le _) outputs
  let some off := original.readChecked (request 0) | throw (IO.userError "failed to warm false key")
  let some on := off.resume.readChecked (request 3) | throw (IO.userError "failed to warm true key")
  unless on.resume.memo.key == [0,2] do throw (IO.userError "the old key should identify two shared classes")
  let reused := new.prepareRowFiberMemo 0 (Nat.zero_le _) outputs on.resume
  let a ← inspect new 0 (Nat.zero_le _) outputs reused (request 0) 1 3 2 false
  let b ← inspect new 0 (Nat.zero_le _) outputs a (request 3) 1 5 0 false
  let c ← inspect new 0 (Nat.zero_le _) outputs b (request 2) 0 3 2 false
  let d ← inspect new 0 (Nat.zero_le _) outputs c (request 0) 0 0 0 true
  let e ← inspect new 0 (Nat.zero_le _) outputs d (request 3) 0 5 0 false
  let _ ← inspect new 0 (Nat.zero_le _) outputs e (request 4) 0 0 5 false
  let _ ← inspect new 0 (Nat.zero_le _) outputs reused (request 2) 1 3 2 false
  unless (e.readChecked (request 1)).isNone do throw (IO.userError "the expanded boundary still enforces its implication")
  IO.println "After expansion, three of five rows survived on a split fiber. The two disputed positions were computed separately on fresh keys."

private def contributor : Prepared (leaf [.arrow 1 2]) := Prepared.build _

private def route (depth : Nat) : List (RouteFrame 3 3) :=
  (List.range depth).map fun j =>
    let a : Assembly 3 3 3 := ⟨3,id,id,fun i => if j+1 == depth && i.val == 0 then 1 else i,[]⟩
    if j%2 == 0 then .left a contributor else .right a contributor

private def deep (old : IndexedRoute 3 3) : IO Unit := do
  let outputs := (0 : Fin 3) :: List.replicate 8191 (2 : Fin 3)
  let changed := Prepared.build (leaf [.arrow 1 0])
  let edit := old.replace changed.view.summary changed.summary_closed
  let new := edit.cache
  let atEnd : old.length ≤ new.length := by simp only [new, edit, IndexedRoute.replace_length]; exact Nat.le_refl _
  let initial := old.prepareCutMemo old.length (Nat.le_refl _) outputs
  let some off := initial.readChecked (request 0) | throw (IO.userError "old terminal request must be legal")
  let some on := off.resume.readChecked (request 7) | throw (IO.userError "old terminal request must be legal")
  unless edit.closures == 1 && on.resume.memo.key == [2] do throw (IO.userError "the fixture should change one factor")
  let memo := new.prepareRowFiberMemo old.length atEnd outputs on.resume
  let a ← inspect new old.length atEnd outputs memo (request 7) 1 8191 1 false
  let b ← inspect new old.length atEnd outputs a (request 4) 0 8191 1 false
  let c ← inspect new old.length atEnd outputs b (request 7) 0 0 0 true
  let _ ← inspect new old.length atEnd outputs c (request 0) 1 8192 0 false
  IO.println s!"After editing the terminal cut of {old.length} frames, 8191 of 8192 positions were reused on each new key of the split fiber."

private def distinctOutputs : IO Unit := do
  let previous : NamedNetwork 16 16 := .leaf [.arrow 0 1,.arrow 1 0] id
  let replacement : NamedNetwork 16 16 := .leaf [.arrow 0 1] id
  let ready := Prepared.build previous
  let edited := Prepared.build replacement
  let old := IndexedRoute.prepare ([] : List (RouteFrame 16 16)) ready.view.summary ready.summary_closed
  let new := (old.replace edited.view.summary edited.summary_closed).cache
  let outputs := List.finRange 16
  let some seed := (old.prepareCutMemo 0 (Nat.zero_le _) outputs).readChecked (fun _ => false)
    | throw (IO.userError "the old model admits the all-false boundary")
  let memo := new.prepareRowFiberMemo 0 (Nat.zero_le _) outputs seed.resume
  let input : Fin 16 → Bool := fun i => i == 1
  let some result := memo.readChecked input | throw (IO.userError "the new model admits a change at port one")
  unless result.values == outputs.map input && result.reusedRows == 15 && result.freshRows == 1 && result.checked == 1 do
    throw (IO.userError "expected exactly one new value across sixteen distinct output names")
  let globalKey := (WitnessTransfer.identity 16).minimalKey new.root outputs
  let conditional := (WitnessTransfer.identity 16).fiberKey new.root seed.resume.memo.key input outputs
  unless globalKey.length == 16 && conditional == [1] do
    throw (IO.userError "the conditional key should contain only port one")
  IO.println "On sixteen distinct outputs, one row was reevaluated after expansion, and the fiber key used one port."

def main : IO Unit := do
  exhaustive
  expanded
  distinctOutputs
  let initial := Prepared.build (leaf [.arrow 0 1])
  deep (IndexedRoute.prepare (route 4093) initial.view.summary initial.summary_closed)

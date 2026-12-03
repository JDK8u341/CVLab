import CVLab.HighLifeIndexedFiberMemo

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
  let choices : List (List (Clause (Fin 3))) := [[], [.pin 0 true], [.pin 2 false], [.pin 0 true, .pin 2 false], [.reject]]
  let answers : List (List Bool) := [[],[false,false],[false,true],[true,false],[true,true]]
  let outputs : List (Fin 2) := [1,0]
  let mut count := 0
  for edges in List.range 64 do
    for pins in choices do
      let summary := summarize (graph edges ++ pins) id
      let legal := settings.filter summary.check
      for mask in List.range 8 do
        let compiled := table mask (mask%2 == 0)
        let plan := compiled.project summary outputs
        for key in keys do
          for v in legal do
            let fiber := legal.filter fun w => key.map w == key.map v
            for answer in answers do
              let exact := fiber.all fun w => outputs.map (compiled.run w) == answer
              unless compiled.checkFiber summary outputs key v answer == exact && plan.checkFiber summary key v answer == exact do
                throw (IO.userError s!"fiber verdict disagrees for graph {edges}, row mask {mask} and ports {key}")
              count := count+1
  IO.println s!"Compared {count} fiber cases with full legal-fiber enumeration, checking dense and sparse endpoint reads."

private def getRead (cache : IndexedRoute 3 3) (cut : Nat) (fits : cut ≤ cache.length) (outputs : List (Fin 3))
    (memo : cache.FiberMemo cut fits outputs) (v : Fin 3 → Bool) (reuse : Bool) (checks rows : Nat) :
    IO (cache.FiberMemo cut fits outputs) := do
  let some step := memo.readChecked v | throw (IO.userError "expected a legal request")
  unless step.values == outputs.map (cache.readCut cut fits v).get do
    throw (IO.userError "a selective answer disagreed with a fresh cut read")
  unless step.reused == reuse && step.checks == checks && step.fallbackRows == rows &&
      step.guardNodes == checks*(memo.guard.key.length+1) do
    throw (IO.userError s!"wanted reuse {reuse}, {checks} checks, {rows} rows; got {step.reused}, {step.checks}, {step.fallbackRows}")
  pure step.state

private def expansion : IO Unit := do
  let restricted := Prepared.build (leaf [.arrow 0 1,.arrow 1 0])
  let expanded := Prepared.build (leaf [.arrow 0 1])
  let old := IndexedRoute.prepare ([] : List (RouteFrame 3 3)) restricted.view.summary restricted.summary_closed
  let edit := old.replace expanded.view.summary expanded.summary_closed
  let new := edit.cache
  let outputs : List (Fin 3) := [1,1]
  let init := old.prepareCutMemo 0 (Nat.zero_le _) outputs
  let some off := init.readChecked (request 0) | throw (IO.userError "failed to warm the false entry")
  let some on := off.resume.readChecked (request 3) | throw (IO.userError "failed to warm the true entry")
  unless on.resume.memo.key == [0] do throw (IO.userError "the old equal ports should use the first port as representative")
  unless (on.resume.tryMove expanded.view.summary expanded.summary_closed edit rfl (Nat.zero_le _)).isNone do
    throw (IO.userError "the all-or-nothing migration should reject strict expansion")
  let migrated := new.prepareFiberMemo 0 (Nat.zero_le _) outputs on.resume
  let a ← getRead new 0 (Nat.zero_le _) outputs migrated (request 3) true 1 0
  let b ← getRead new 0 (Nat.zero_le _) outputs a (request 7) true 0 0
  let c ← getRead new 0 (Nat.zero_le _) outputs b (request 0) false 1 2
  let d ← getRead new 0 (Nat.zero_le _) outputs c (request 2) false 0 2
  let e ← getRead new 0 (Nat.zero_le _) outputs d (request 4) false 0 0
  let f ← getRead new 0 (Nat.zero_le _) outputs e (request 6) false 0 0
  let _ ← getRead new 0 (Nat.zero_le _) outputs f (request 3) true 0 0
  let _ ← getRead new 0 (Nat.zero_le _) outputs migrated (request 7) true 1 0
  unless (e.readChecked (request 1)).isNone do throw (IO.userError "the new implication must still reject its violating assignment")
  let unwarmed := new.prepareFiberMemo 0 (Nat.zero_le _) outputs off.resume
  let _ ← getRead new 0 (Nat.zero_le _) outputs unwarmed (request 3) false 0 2
  IO.println "After strict expansion, one populated fiber was reused and one split into two fallback entries. Both verdicts persisted."

private def stale : IO Unit := do
  let prior := Prepared.build (leaf [.pin 1 true])
  let next := Prepared.build (leaf [.pin 1 false])
  let old := IndexedRoute.prepare ([] : List (RouteFrame 3 3)) prior.view.summary prior.summary_closed
  let new := (old.replace next.view.summary next.summary_closed).cache
  let outputs : List (Fin 3) := [1]
  let some stored := (old.prepareCutMemo 0 (Nat.zero_le _) outputs).readChecked (request 2)
    | throw (IO.userError "old root should admit the positive assignment")
  unless stored.step.values == [true] && stored.resume.memo.key.isEmpty do throw (IO.userError "old output should be constant true")
  let memo := new.prepareFiberMemo 0 (Nat.zero_le _) outputs stored.resume
  let after ← getRead new 0 (Nat.zero_le _) outputs memo (request 0) false 1 1
  let _ ← getRead new 0 (Nat.zero_le _) outputs after (request 4) false 0 0
  IO.println "A fiber that stayed constant but changed value rejected the stale stored answer."

private def contributor : Prepared (leaf [.arrow 1 2]) := Prepared.build _

private def route (depth : Nat) : List (RouteFrame 3 3) :=
  (List.range depth).map fun j =>
    let a : Assembly 3 3 3 := ⟨3, id, id, fun i => if j+1 == depth && i.val == 0 then 1 else i, []⟩
    if j%2 == 0 then .left a contributor else .right a contributor

private def changedPrefix (old : IndexedRoute 3 3) : IO Unit := do
  let out : List (Fin 3) := [0,2]
  let changed := Prepared.build (leaf [.arrow 1 0])
  let edit := old.replace changed.view.summary changed.summary_closed
  let new := edit.cache
  let atEnd : old.length ≤ new.length := by simp only [new, edit, IndexedRoute.replace_length]; exact Nat.le_refl _
  let some zero := (old.prepareCutMemo old.length (Nat.le_refl _) out).readChecked (request 0)
    | throw (IO.userError "the initial terminal query should be legal")
  let some one := zero.resume.readChecked (request 7) | throw (IO.userError "the initial terminal query should be legal")
  unless one.resume.memo.key == [2] && zero.step.values == [false,false] && one.step.values == [false,true] && edit.closures == 1 do
    throw (IO.userError "fixture did not isolate one edited factor and two old answers")
  unless (one.resume.tryMove changed.view.summary changed.summary_closed edit rfl atEnd).isNone do
    throw (IO.userError "the terminal cut includes the changed factor")
  let memo := new.prepareFiberMemo old.length atEnd out one.resume
  let a ← getRead new old.length atEnd out memo (request 0) true 1 0
  let b ← getRead new old.length atEnd out a (request 7) false 1 2
  let c ← getRead new old.length atEnd out b (request 4) false 0 2
  let _ ← getRead new old.length atEnd out c (request 7) false 0 0
  IO.println s!"At the terminal cut of {old.length} frames, the changed transfer retained one of two populated fibers."

def main : IO Unit := do
  exhaustive
  expansion
  stale
  let initial := Prepared.build (leaf [.arrow 0 1])
  changedPrefix (IndexedRoute.prepare (route 4093) initial.view.summary initial.summary_closed)

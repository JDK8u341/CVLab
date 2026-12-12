import CVLab.FrontSixthExactCache

open CVLab CVLab.FrontSixth.History.ActionRank.Horizon.AllAges.Relative.Many.ExactOne

private def rehit (work : SeparatorTree.CacheWork) : Bool :=
  work.hits == 1 && work.misses == 0 && work.attempts == 0

private def assignment (used idle : Bool) : Fin 4 → Bool :=
  fun i => if i = 0 then used else if i = 3 then idle else i == 1

/-- Variable 0 occurs twice in the second clause. Pin 3 is repeated
    in the caller's interface but absent from the diagram. -/
private def contexts : IO Unit := do
  let d : Diagram 4 := .join (.atom ⟨0,1,2⟩) (.atom ⟨0,0,1⟩)
  let pins : List (Fin 4) := [0,3,3,1]
  let a := assignment false false
  let b := assignment false true
  let c := assignment true false
  let e := assignment true true
  let fresh := d.prepareCache pins
  unless (d.port pins).length == 2 && fresh.rootEntries == 0 &&
      (fresh.cached a).isNone && (fresh.cached c).isNone do
    throw (IO.userError "Unexpected initial cache or port layout.")
  let (x,first,work) := fresh.query a
  unless x.map List.ofFn == some [false,true,false,false] && first.rootEntries == 1 &&
      (first.cached c).isNone && (fresh.cached a).isNone && 0 < work.misses do
    throw (IO.userError "Incorrect first witness or changed old snapshot.")
  let freshBits := some [false,true,false,true]
  unless (first.cached b).map (Option.map List.ofFn) == some freshBits do
    throw (IO.userError "Cached success did not update the unused pin.")
  let (y,second,hit) := first.query b
  unless y.map List.ofFn == freshBits && rehit hit && second.rootEntries == 1 do
    throw (IO.userError "Changing only an unused pin caused a new search.")
  let (bad,third,miss) := second.query c
  unless bad.isNone && (third.cached c).map Option.isNone == some true &&
      (second.cached c).isNone && 0 < miss.misses && third.rootEntries == 2 do
    throw (IO.userError "A missing key and a cached rejection were confused.")
  let (badAgain,fourth,neg) := third.query e
  let (back,final,retained) := fourth.query a
  unless badAgain.isNone && rehit neg && rehit retained && back.map List.ofFn == x.map List.ofFn &&
      final.rootEntries == 2 && (final.cached e).map Option.isNone == some true do
    throw (IO.userError "A known failure or success was evicted.")
  IO.println s!"Two active pins. First query {repr work}. Reused success, rejection and retained success in one hit each. Root entries {final.rootEntries}."

/-- The left clause forces (false,true), the right (true,false).
    Separate witnesses must not be combined into a joint answer. -/
private def conflict : IO Unit := do
  let left : Diagram 2 := .atom ⟨0,0,1⟩
  let right : Diagram 2 := .atom ⟨0,1,1⟩
  let free := fun _ : Fin 2 => false
  let a := ((left.prepareCache []).query free).1
  let b := ((right.prepareCache []).query free).1
  unless a.map List.ofFn == some [false,true] && b.map List.ofFn == some [true,false] do
    throw (IO.userError "A satisfiable repeated-variable clause was lost.")
  let (joint,next,_) := ((left.join right).prepareCache []).query free
  let (again,_,work) := next.query (fun _ => true)
  unless joint.isNone && again.isNone && next.rootEntries == 1 && rehit work &&
      (next.cached free).map Option.isNone == some true do
    throw (IO.userError "Two incompatible local witnesses passed the joint check.")
  IO.println "Two separately satisfiable clauses have no common witness. Reused the negative result with an empty interface."

/-- Check sparse identity addressing without tabulating the ambient type. -/
private def sparse : IO Unit := do
  let n := 10^40
  let last : Fin n := ⟨n-1,by unfold n; decide⟩
  let d : Diagram n := .join (.atom ⟨0,0,last⟩) (.atom ⟨0,last,1⟩)
  let pins := [last,2,2]
  let (some x,next,_) := (d.prepareCache pins).query (fun i => i == last)
    | throw (IO.userError "Missing sparse witness.")
  let (some y,_,work) := next.query (fun i => i == last || i == 2)
    | throw (IO.userError "Missing sparse reused witness.")
  unless (d.port pins).length == 1 && !x 0 && !x 1 && !x 2 && x last &&
      !y 0 && !y 1 && y 2 && y last && rehit work do
    throw (IO.userError "A sparse identity or an unused pinned value changed.")
  IO.println "Fin (10^40), three used identities, one active pin. Four witness reads per query."

def main : IO Unit := do
  contexts
  conflict
  sparse

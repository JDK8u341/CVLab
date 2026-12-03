import CVLab.HighLifeSummaryNames
import CVLab.HighLifeSummaryCapacity

open CVLab CVLab.HighLifeRowBlocks
open CVLab.HighLifeRowBlocks.Clause

private def two : Fin 2 → Fin 2 := id

private def sourceTarget (i : Fin 2) : Bool := i.val = 0

private def serial : Assembly 2 2 2 :=
  ⟨3,fun i => ⟨i.val,by omega⟩,fun i => ⟨i.val+1,by omega⟩,
    fun i => ⟨2*i.val,by omega⟩,[]⟩

private def directed : Network 2 := .leaf [.arrow 0 1] two
private def disconnected : Network 2 := .leaf [] two

private def powers : Nat → Summary 2
  | 0 => directed.compile
  | n+1 =>
    let child := powers n
    serial.join child child

private def tailPath : Nat → SummaryPath 2 2 × Summary 2
  | 0 => (.here,directed.compile)
  | n+1 =>
    let (path,child) := tailPath n
    (.right serial child path,serial.join child child)

private def reference (clauses : List (Clause (Fin 4))) (pick : Fin 2 → Fin 4) (pins : Fin 2 → Bool) : Bool :=
  (List.range 16).any fun mask =>
    let v : Fin 4 → Bool := fun i => mask.testBit i.val
    clauses.all (eval v) && (List.finRange 2).all fun i => v (pick i) == pins i

private def checkTables : IO Nat := do
  let pairs := (List.finRange 4).flatMap fun i =>
    (List.finRange 4).filterMap fun j => if i = j then none else some (i,j)
  let mut tested := 0
  for graph in [:4096] do
    let edges := pairs.zipIdx.filterMap fun ((i,j),pos) =>
      if graph.testBit pos then some (Clause.arrow i j) else none
    for fixed in ([[],[.pin 1 true],[.pin 2 false],[.pin 1 true,.pin 2 false]] :
        List (List (Clause (Fin 4)))) do
      let constraints := edges ++ fixed
      for pick in [(fun i : Fin 2 => if i.val = 0 then 0 else 3),(fun _ => 1)] do
        let table := summarize constraints pick
        for code in [:4] do
          let pins : Fin 2 → Bool := fun i => code.testBit i.val
          let expected := reference constraints pick pins
          unless table.check pins == expected do
            throw (IO.userError s!"boundary table differs from brute force on {graph}")
          let updated := table.addPin 0 true
          unless updated.check pins == (expected && pins 0) do
            throw (IO.userError "new unary pin changed other interface semantics")
          tested := tested+1
  return tested

private def checkSerial : IO Nat := do
  let positive : Summary 2 := directed.compile
  let empty : Summary 2 := disconnected.compile
  let mut tested := 0
  for first in [false,true] do
    for last in [false,true] do
      let left := if first then positive else empty
      let right := if last then positive else empty
      let joined := serial.join left right
      for mask in [:4] do
        let request : Fin 2 → Bool := fun i => mask.testBit i.val
        let satisfiable := [false,true].any fun hidden =>
          (!first || !request 0 || hidden) && (!last || !hidden || request 1)
        unless joined.check request == satisfiable do
          throw (IO.userError "serial summary does not enforce the joint hidden name")
        tested := tested+1
  return tested

private def checkShared : IO Unit := do
  let height := 128
  let (cache,closed) := tailPath height
  let reused := cache.plug disconnected.compile
  let whole := powers height
  unless !closed.check sourceTarget && reused.check sourceTarget && !whole.check sourceTarget &&
      cache.reads == height do
    throw (IO.userError "breaking a shared chain must change the joint boundary relation")
  IO.println s!"Shared chain representing {2^height} edges, recompiled {cache.reads} joins for one edge change."

private def globalSize : Nat := 2^128

private def distant : Fin 3 → Fin globalSize := fun i =>
  if i.val = 0 then ⟨0,by decide⟩ else if i.val = 1 then ⟨2^100,by decide⟩ else ⟨2^127,by decide⟩

private def firstPart : List (Clause (Fin globalSize)) := [.arrow (distant 0) (distant 1)]
private def lastPart : List (Clause (Fin globalSize)) := [.arrow (distant 1) (distant 2)]

private def flatSerial : NamedNetwork globalSize 2 :=
  .join serial (.leaf firstPart (distant ∘ serial.leftSlot)) (.leaf lastPart (distant ∘ serial.rightSlot))

example : NamedNetwork.Represents globalSize flatSerial (distant ∘ serial.keep)
    (serial.localClauses.map (rename distant) ++ firstPart ++ lastPart) :=
  .join serial distant (.leaf firstPart (distant ∘ serial.leftSlot)) (.leaf lastPart (distant ∘ serial.rightSlot))
    ((checkNamedAssembly_exact serial distant firstPart lastPart).mp (by decide))

private def checkNamed : IO Unit := do
  let wrong : Fin 3 → Fin globalSize := fun i => if i.val = 1 then ⟨17,by decide⟩ else distant i
  let repeated : Fin 3 → Fin globalSize := fun i => if i.val = 1 then distant 0 else distant i
  let badExposure : Assembly 2 2 2 := {serial with leftSlot := fun _ => ⟨0,by decide⟩}
  unless checkNamedAssembly serial distant firstPart lastPart &&
    !(checkNamedAssembly serial wrong firstPart lastPart) &&
    !(checkNamedAssembly serial repeated firstPart lastPart) &&
    !(checkNamedAssembly badExposure distant firstPart lastPart) do
    throw (IO.userError "a lost shared name, repeated bag index, or hidden bag incidence was accepted")
  let table := flatSerial.compile
  for mask in [:4] do
    let request : Fin 2 → Bool := fun i => mask.testBit i.val
    unless table.check request == (!request 0 || request 1) do
      throw (IO.userError "local compaction changed a named path")
  IO.println s!"Named compiler kept the shared path in a universe of {globalSize} names."

private def checkCapacity : IO Unit := do
  for w in List.finRange 64 do
    let summary := SummaryCapacity.boundary (l := 2) (r := 3) w
    let scene := SummaryCapacity.fabric (l := 2) (r := 3) w 0
    for i in List.finRange 2 do
      for j in List.finRange 3 do
        let request := SummaryCapacity.query i j
        let physical := scene.history.all fun obs => read (request ∘ scene.name) obs.clock obs.point == obs.bit
        unless summary.check request == !w.val.testBit (3*i.val+j.val) &&
            physical == summary.check request do
          throw (IO.userError "a bipartite graph entry could not be separated by the common boundary query")
  IO.println "384 separating queries checked against the actual HighLife row reader."

def main : IO Unit := do
  let tableCount ← checkTables
  let serialCount ← checkSerial
  IO.println s!"{tableCount} exact boundary tables and unary updates; {serialCount} serial checks."
  checkShared
  checkNamed
  checkCapacity

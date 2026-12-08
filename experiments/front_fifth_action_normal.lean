import CVLab.FrontFifthActionProgram

open CVLab CVLab.SharedProgram CVLab.FrontFifth.History
open CVLab.FrontFifth.History.ActionNormal

private def examples (age : Nat) : List (List FrontStream.Block) :=
  [[],[⟨true,0⟩,⟨false,0⟩],[⟨true,1⟩],[⟨true,2*age-23⟩],
   [⟨true,2*age-22⟩],[⟨true,2*age⟩],[⟨true,2*age+9⟩],
   [⟨false,8⟩],[⟨false,9⟩],
   [⟨false,1⟩,⟨true,2*age⟩],[⟨false,8⟩,⟨true,2*age⟩],
   [⟨true,8⟩,⟨false,1⟩],[⟨true,9⟩,⟨false,1⟩],
   [⟨true,8⟩,⟨false,2⟩,⟨true,4⟩]]

private def checkKeys (high : Bool) (age : Nat) (late : 28 ≤ age) : IO (Nat × Nat) := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let mut rows := []
  let mut reads := 0
  for blocks in examples age do
    let summary := Segment.compile blocks
    let action := Certified.ofSummary program late summary
    let mut reference := []
    for ordinal in List.finRange (minimumCount high age) do
      let code := fromNumber high late ordinal
      let expected := program.advance late code blocks
      unless action.key.run code == expected do
        throw (IO.userError s!"Wrong decoded ordinal at age {age}, input history {ordinal.val}")
      reference := (number high late expected).val :: reference
      reads := reads+1
    rows := (action.key,reference) :: rows
  let mut pairs := 0
  for ((left,refLeft),i) in rows.zipIdx do
    for (right,refRight) in rows.drop i do
      unless decide (left = right) == (refLeft == refRight) do
        throw (IO.userError "Canonical equality disagreed with all history ordinals")
      pairs := pairs+1
  return (reads,pairs)

private def checkComposition (high : Bool) (age : Nat) (late : 28 ≤ age) : IO Nat := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let patterns : List (List FrontStream.Block × List FrontStream.Block) :=
    [([⟨true,2⟩],[⟨true,5⟩]),
     ([⟨true,2*age-23⟩],[⟨true,1⟩]),
     ([⟨true,3⟩],[⟨true,8⟩,⟨false,1⟩]),
     ([⟨true,8⟩,⟨false,1⟩],[⟨true,3⟩]),
     ([⟨true,8⟩,⟨false,1⟩],[⟨true,8⟩,⟨false,1⟩]),
     ([⟨false,8⟩],[⟨true,2*age⟩])]
  for (a,b) in patterns do
    let left := Certified.ofSummary program late (Segment.compile a)
    let right := Certified.ofSummary program late (Segment.compile b)
    let composed := (left.thenDo right).key
    let recomputed := (Certified.ofSummary program late (Segment.compile (a++b))).key
    unless decide (composed = recomputed) do
      throw (IO.userError s!"Composition produced a different key at age {age}")
  return patterns.length

private def mixed (high : Bool) (t : Nat) : Program (ActionProgram.Op high t) [] .action :=
  .node (.block true (2*t-15)) .nil
    (.node (.block false 7) .nil
      (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))

private def closedQuery (high : Bool) (t copies : Nat) (initial : CompactCode high t) :
    Program (ActionProgram.Op high t) [] .response :=
  ((mixed high t).bind (ActionProgram.double high t copies)).bind
    (.node (.initial initial) .nil
      (.node .apply (.cons (.there .here) (.cons .here .nil))
        (.node (.read blankFuture 0) (.cons .here .nil) (.ret .here))))

private def checkShared : IO Unit := do
  let t : Nat := 4*10^100+27
  have late : 28 ≤ t := by dsimp [t]; omega
  let repetitions := 256
  for high in [false,true] do
    let program := BlockProgram.prepare (Compiled.prepare high (phaseOf t))
    let blank := program.catalog.compress (.inr ⟨0,none⟩)
    let full := (Sum.inl ⟨2*t-7,by omega⟩ : CompactCode high t)
    let graph ← IO.mkRef (closedQuery high t repetitions blank)
    let expectedNodes := repetitions+6
    let expectedEdges := 2*repetitions+5
    let p ← graph.get
    unless p.nodes == expectedNodes && p.edges == expectedEdges do
      throw (IO.userError "The doubling program did not preserve shared node and edge counts")
    let result ← IO.mkRef false
    let start ← IO.monoNanosNow
    result.set ((← graph.get).eval (ActionProgram.interpret program late) .nil).2
    let finish ← IO.monoNanosNow
    let other := (closedQuery high t repetitions full).eval (ActionProgram.interpret program late) .nil
    unless (← result.get) == !high && other.2 == !high do
      throw (IO.userError "The shared computation returned the wrong fifth-line bit")
    IO.println s!"Rule flag {high} evaluated {expectedNodes} nodes and {expectedEdges} edges for 2^{repetitions} copies in {(finish-start)/1000} μs."

def main : IO Unit := do
  let mut reads := 0
  let mut pairs := 0
  let mut compositions := 0
  for age in [28,29,30,31] do
    if late : 28 ≤ age then
      for high in [false,true] do
        let (a,b) ← checkKeys high age late
        reads := reads+a
        pairs := pairs+b
        compositions := compositions+(← checkComposition high age late)
  IO.println s!"Checked {reads} ordinal reads, {pairs} pair comparisons and {compositions} direct compositions."
  checkShared

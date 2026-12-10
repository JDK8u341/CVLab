import CVLab.FrontActionCapacity
import CVLab.FrontSixthActionExamples
import CVLab.FrontSixthActionProgram

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontFifth.History (phaseOf blankFuture)
open CVLab.FrontFifth.History.Segment (compile repeated repeatPowTwo)

private def examples (age : Nat) : List (List FrontStream.Block) :=
  [[],[⟨true,0⟩,⟨false,0⟩],[⟨true,1⟩],[⟨true,2*age-23⟩],
   [⟨true,2*age-22⟩],[⟨true,2*age⟩],[⟨false,8⟩],[⟨false,9⟩],
   [⟨false,1⟩,⟨true,2*age⟩],[⟨true,8⟩,⟨false,1⟩],
   [⟨true,9⟩,⟨false,1⟩],[⟨true,8⟩,⟨false,2⟩,⟨true,4⟩]]

private def checkKeys (high : Bool) (age : Nat) (late : 60 ≤ age) : IO (Nat × Nat × Nat) := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf age))
  let mut keys := []
  let mut reads := 0
  for blocks in examples age do
    let action := program.prepareAction late (compile blocks)
    let mut reference := []
    for ordinal in List.finRange (minimumCount high age) do
      let code := fromNumber high ordinal
      let expected := program.advance late code blocks
      unless action.key.run code == expected do
        throw (IO.userError s!"Wrong six-line action output at age {age}, input label {ordinal.val}")
      reference := (number high expected).val :: reference
      reads := reads+1
    keys := (blocks,action,reference) :: keys
  let mut pairs := 0
  let mut compositions := 0
  for ((a,left,leftRef),i) in keys.zipIdx do
    for (b,right,rightRef) in keys.drop i do
      unless decide (left.key = right.key) == (leftRef == rightRef) do
        throw (IO.userError "Six-line key equality disagreed with the block reference")
      let combined := (left.thenDo right).key
      let compiled := (program.prepareAction late (compile (a++b))).key
      unless decide (combined = compiled) do
        throw (IO.userError "Six-line key composition disagreed with compilation of concatenation")
      compositions := compositions+1
      pairs := pairs+1
  return (reads,pairs,compositions)

private def pulseAction (high : Bool) (t : Nat) : Program (ActionProgram.Op high t) [] .action :=
  let dead : Nat := if high then 4 else 5
  .node (.block false 8) .nil
    (.node (.block true (2*t-dead)) .nil
      (.node .concat (.cons (.there .here) (.cons .here .nil))
        (.node (.block false dead) .nil
          (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))))

private def closedQuery (high : Bool) (t e : Nat) (initial : CompactCode high t) :
    Program (ActionProgram.Op high t) [] .response :=
  ((pulseAction high t).bind (ActionProgram.double high t e)).bind
    (.node (.initial initial) .nil
      (.node .apply (.cons (.there .here) (.cons .here .nil))
        (.node (.read blankFuture 0) (.cons .here .nil) (.ret .here))))

private def checkSharedSmall (high : Bool) (t : Nat) (late : 60 ≤ t) : IO Unit := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf t))
  let code := (Sum.inl ⟨2*t-7,by omega⟩ : CompactCode high t)
  let dead : Nat := if high then 4 else 5
  let input : List FrontStream.Block := [⟨false,8⟩,⟨true,2*t-dead⟩,⟨false,dead⟩]
  let expected := program.catalog.decode late (program.advance late code (repeated 3 input)) blankFuture 0
  let graph := closedQuery high t 3 code
  let actual := graph.eval (FrontFifth.History.OrdinalActionProgram.interpret (ActionProgram.reader program late)) .nil
  unless actual == expected do
    throw (IO.userError s!"Six-line shared query disagreed with expanded blocks at age {t}")

private def checkSharedHuge : IO Unit := do
  let e := 256
  for high in [false,true] do
    let t := 4*10^100+(if high then 28 else 29)
    have late : 60 ≤ t := by cases high <;> dsimp [t] <;> omega
    let program ← IO.mkRef (BlockProgram.prepare (Compiled.prepare high (phaseOf t)))
    let code := (Sum.inl ⟨2*t-7,by omega⟩ : CompactCode high t)
    let graph ← IO.mkRef (closedQuery high t e code)
    let p ← graph.get
    unless p.nodes == e+8 && p.edges == 2*e+7 do
      throw (IO.userError "Six-line repeated action lost shared references")
    let result ← IO.mkRef (FrontFifth.blank,false)
    let reader := ActionProgram.reader (← program.get) late
    let ready ← IO.mkRef reader
    let start ← IO.monoNanosNow
    result.set ((← graph.get).eval (FrontFifth.History.OrdinalActionProgram.interpret (← ready.get)) .nil)
    let finish ← IO.monoNanosNow
    unless (← result.get) == (FrontFifth.blank,true) do
      throw (IO.userError "Six-line graph did not read the pulse from the repeated input")
    IO.println s!"Rule flag {high}: {p.nodes} nodes, {p.edges} edges, 2^{e} input copies and one actual six-line read in {(finish-start)/1000} μs."

private def checkRepeatRewrite : IO Unit := do
  let e := 10^100
  for high in [false,true] do
    let t := 4*10^100+(if high then 28 else 29)
    have late : 60 ≤ t := by cases high <;> dsimp [t] <;> omega
    let input : List FrontStream.Block := [⟨true,2*t-17⟩,⟨false,1⟩]
    let program ← IO.mkRef (BlockProgram.prepare (Compiled.prepare high (phaseOf t)))
    let summary ← IO.mkRef (compile input)
    let ready ← program.get
    let code := ready.catalog.compress (.inr ⟨0,none⟩)
    let reference := ready.catalog.decode late (ready.advance late code (repeated 3 input)) blankFuture 0
    let result ← IO.mkRef (FrontFifth.blank,false)
    let start ← IO.monoNanosNow
    let compiled := repeatPowTwo e (← summary.get)
    let output := ready.applySummary late compiled code
    result.set (ready.catalog.decode late output blankFuture 0)
    let finish ← IO.monoNanosNow
    unless (← result.get) == reference && compiled.deadCount == 8 do
      throw (IO.userError "The capped doubling rewrite disagreed with the eight-copy reference")
    IO.println s!"Rule flag {high}: one read from 2^(10^100) copies via the three-doubling summary in {(finish-start)/1000} μs."

private def checkCover (high : Bool) (t : Nat) (late : 60 ≤ t) : IO Unit := do
  let program := BlockProgram.prepare (Compiled.prepare high (phaseOf t))
  let short := shortCount high (phaseOf t)
  let highest : Fin (2*t-6) := ⟨2*t-7,by omega⟩
  let lowest : Fin (2*t-6) := ⟨0,by omega⟩
  let constant := Fin.castAdd ((2*t+1)*8^7) (Fin.castAdd short highest)
  let digits := (NamedSeparatorGlue.boundaryCode 8 7).rank (fun i => if i.val = 0 then 3 else 0)
  let leading : Fin (2*t+1) := ⟨2*t,by omega⟩
  let mixed := Fin.natAdd (2*t-6+short) (NamedTreeCounts.rankPair leading digits)
  let run := FrontFifth.History.coveredAction (program.guarded late)
  for code in [Sum.inl lowest,Sum.inl highest,program.catalog.compress (.inr ⟨0,none⟩)] do
    unless run constant code == program.advance late code [⟨false,1⟩,⟨true,2*t+1⟩] &&
        run mixed code == program.advance late code [⟨true,2*t+1⟩,⟨false,1⟩,⟨true,2⟩] do
      throw (IO.userError s!"The symbolic action cover disagreed with the block reference at age {t}")

def main : IO Unit := do
  let mut reads := 0
  let mut pairs := 0
  let mut compositions := 0
  for age in [60,61,62,63] do
    if late : 60 ≤ age then
      for high in [false,true] do
        let (a,b,c) ← checkKeys high age late
        reads := reads+a
        pairs := pairs+b
        compositions := compositions+c
        checkSharedSmall high age late
        checkCover high age late
  IO.println s!"Checked {reads} ordinal outputs, {pairs} key comparisons, {compositions} compositions, eight shared reads and 48 symbolic cover evaluations."
  checkSharedHuge
  checkRepeatRewrite

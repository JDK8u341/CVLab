import CVLab.FrontBoundaryRecover
import CVLab.FrontSixthActionBits
import CVLab.FrontSixthActionPower

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontFifth.History (phaseOf canonical blankFuture advancePast SegmentForm)
open CVLab.FrontFifth.History.OrdinalAction (compile)

section
variable {program : BlockProgram high t} {late : 60 ≤ t}

/-- Use the materialized array length. Computing the type index as a
    runtime natural number would rebuild the entire boundary directory. -/
private def checkRanks (dir : Directory program late) : IO Nat := do
  let firstLive := minimumCount high t
  let firstInterior := firstLive+2*t
  let firstEdge := firstInterior+InteriorSize high t
  let total := dir.size
  have exactSize : total = count program late := dir.size_exact
  unless 2^(dir.bits-1) < total && total ≤ 2^dir.bits do
    throw (IO.userError "Incorrect fixed-width budget.")
  if total < 2^dir.bits then
    unless (dir.unpack? (BitVec.ofNat dir.bits total)).isNone do
      throw (IO.userError "Accepted the first unused bit pattern.")
  unless 0 < firstLive && firstLive < firstInterior && firstInterior < firstEdge && firstEdge < total do
    throw (IO.userError "Expected four nonempty action families.")
  for n in [0,firstLive-1,firstLive,firstInterior-1,firstInterior,firstEdge-1,firstEdge,total-1] do
    if bound : n < total then
      let i : Fin (count program late) := ⟨n,by rwa [← exactSize]⟩
      let recovered := (dir.rank (dir.get i) ⟨i,(dir.get_exact i).symm⟩).val
      let packed := dir.pack (Nat.le_refl dir.bits) i
      unless (dir.unpack? packed).map Fin.val == some n && recovered.val == n do
        throw (IO.userError s!"Rank {n} returned {recovered.val}.")
    else
      throw (IO.userError "Rank sample exceeded the directory range.")
  return total

/-- Compare both ways of constructing the rank against the original
    block compiler and direct advancement at four selected histories. -/
private def checkPair (dir : Directory program late) (a b : Input) (dead : Nat) :
    IO (Fin (count program late)) := do
  let joined := dir.compose (dir.encode a) (dir.encode b)
  let direct := dir.encode (a++b)
  let expected := compile (program.ordinal late) (SegmentForm.ofBlocks (a++b))
  let key := dir.get joined
  unless joined.val == direct.val && decide (key = expected) do
    throw (IO.userError "Rank composition disagreed with compilation of concatenation.")
  let codes : List (CompactCode high t) :=
    [.inl ⟨0,by omega⟩, .inl ⟨2*t-7,by omega⟩, .inl ⟨t-dead-7,by omega⟩,
      program.catalog.compress (.inr ⟨0,none⟩)]
  for code in codes do
    unless key.run code == program.advance late code (a++b) do
      throw (IO.userError "A ranked key disagreed with direct block advancement.")
  return joined

private def checkCones (dir : Directory program late) (i : Fin (count program late))
    (blocks : Input) (dead : Nat) : IO Unit := do
  let past := canonical (t-dead)
  let futures := [blankFuture,fun z : Int => z % 17 != 3]
  for future in futures do
    let row := FrontPair.join (advancePast past blocks) future
    for offset in [0,6,7,2*t] do
      let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row t ((offset : Int)-t)
      let answer := dir.decode i past future offset
      unless answer == (FrontFifth.readColumn cone.outer,cone.sixth) do
        throw (IO.userError s!"Physical cone disagreed with the decoded rank at offset {offset}.")

private def checkPowers (dir : Directory program late) (dead : Nat) : IO Unit := do
  let pulse : Input := [⟨true,2*t-3⟩,⟨false,1⟩]
  let initial : CompactCode high t := .inl ⟨t-7,by omega⟩
  let mut checks := 0
  for input in [[⟨true,1⟩],[⟨false,1⟩],[⟨true,t⟩,⟨false,dead⟩],pulse] do
    let rank := dir.encode input
    for n in [0,1,3,7,8,9,13] do
      let actual := dir.get (dir.power rank n)
      let ref := compile (program.ordinal late) (SegmentForm.ofBlocks (copies input n))
      unless decide (actual = ref) do
        throw (IO.userError s!"Power disagreed with the expanded word at n={n}.")
      checks := checks+1
    let graph := ActionProgram.double (Γ := []) high t 3
    let viaGraph : Fin (count program late) := graph.eval (Value := dir.Value) (s := .action) dir.interpret (.cons (s := .action) rank .nil)
    unless graph.nodes == 3 && graph.edges == 6 && viaGraph.val == (dir.doubleFast rank 3).val do
      throw (IO.userError "Shared doubling changed the action rank.")
  let unit := dir.encode [⟨true,1⟩]
  let last := dir.power unit (2*t-1)
  let full := dir.power unit (2*t)
  unless last.val != full.val && full.val == (dir.power unit (2*t+1)).val do
    throw (IO.userError "Unexpected stabilization point for the live unit shift.")
  let e ← IO.mkRef (10^100 : Nat)
  let source ← IO.mkRef (dir.encode pulse)
  let key := dir.get (← source.get)
  let blank := program.catalog.compress (.inr ⟨0,none⟩)
  unless key.run initial != key.run blank do
    throw (IO.userError "The test needs a nonconstant action before repetition.")
  let graph : SharedProgram.Program (ActionProgram.Op high t) [] .action :=
    .node (.block true (2*t-3)) .nil
      (.node (.block false 1) .nil
        (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))
  let query : SharedProgram.Program (ActionProgram.Op high t) [] .response :=
    (graph.bind (ActionProgram.double high t 3)).bind
      (.node (.initial initial) .nil
        (.node .apply (.cons (.there .here) (.cons .here .nil))
          (.node (.read blankFuture (dead-1)) (.cons .here .nil) (.ret .here))))
  let small : Response := query.eval (Value := dir.Value) (s := .response) dir.interpret .nil
  let start ← IO.monoNanosNow
  let result ← IO.mkRef (dir.doubleFast (← source.get) (← e.get))
  let answer ← IO.mkRef (program.catalog.decode late ((dir.get (← result.get)).run initial) blankFuture (dead-1))
  let finish ← IO.monoNanosNow
  let expected := program.catalog.decode late (program.advance late initial (copies pulse 8)) blankFuture (dead-1)
  unless (← answer.get) == expected && small == expected && expected == (FrontFifth.blank,true) &&
      (← result.get).val < minimumCount high t &&
      (dir.doubleFast unit (← e.get)).val == full.val do
    throw (IO.userError "A huge doubling chain lost the pulse or failed to saturate.")
  IO.println s!"{dir.bits} bits per action, {checks} powers, 4 doubling checks, one closed graph, 2^(10^100) copies and a pulse read in {(finish-start)/1000} μs."

end

private def check (high : Bool) (t : Nat) (late : 60 ≤ t)
    (table : BoundaryPhase.Table high phase) (same : phaseOf t = phase) : IO Unit := do
  let dead := if high then 4 else 5
  let start ← IO.monoMsNow
  let prepared ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t)))
  let ready ← prepared.get
  let stored ← IO.mkRef (table.atAge ready late same)
  let dir ← stored.get
  let built ← IO.monoMsNow
  let total ← checkRanks dir
  checkPowers dir dead
  let pairs : List (Input × Input) := [
    ([],[⟨true,2*t-1⟩]),
    ([⟨true,2*t-1⟩],[⟨true,1⟩]),
    ([⟨true,6⟩],[⟨false,1⟩,⟨true,2⟩]),
    ([⟨false,8⟩,⟨true,7⟩],[⟨false,2⟩,⟨true,3⟩])]
  for (a,b) in pairs do
    let _ ← checkPair dir a b dead
  let left : Input := [⟨true,t⟩]
  let right : Input := [⟨false,dead⟩]
  let pulse ← checkPair dir left right dead
  let initial : CompactCode high t := .inl ⟨t-dead-7,by omega⟩
  let code := (dir.get pulse).run initial
  unless ready.catalog.decode late code blankFuture 0 == (FrontFifth.blank,true) do
    throw (IO.userError "The interior action lost the isolated sixth-line pulse.")
  if t < 100 then
    checkCones dir pulse (left++right) dead
  let elapsed := (← IO.monoMsNow)-built
  let label := if t < 100 then s!"age {t}, {total} actions, 8 cone reads" else
    s!"{Nat.log2 t+1}-bit age, {Nat.log2 total+1}-bit count"
  IO.println s!"HighLife {high}, {label}, {dir.entries.toArray.size} boundary keys, 8 rank round trips, 5 compositions, 20 history probes and one pulse. Preparation {built-start} ms, checks {elapsed} ms."
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  if args.any (fun arg => !["small","large"].contains arg) then
    throw (IO.userError "Choose small or large, or omit arguments to check both.")
  for high in [false,true] do
    let base := if high then 60 else 61
    have late : 60 ≤ base := by cases high <;> decide
    let start ← IO.monoMsNow
    let shared ← IO.mkRef (BoundaryPhase.Table.prepare high (phaseOf base))
    let table ← shared.get
    IO.println s!"Shared phase table prepared in {(← IO.monoMsNow)-start} ms."
    if args.isEmpty || args.contains "small" then check high base late table rfl
    if args.isEmpty || args.contains "large" then
      check high (4*10^100+base) (by omega) table (by apply Fin.ext; simp only [phaseOf]; omega)

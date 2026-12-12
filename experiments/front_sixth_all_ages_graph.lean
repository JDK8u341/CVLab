import CVLab.FrontSixthAllAgesGraph

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontFifth.History (advancePast canonical phaseOf)
open CVLab.PeriodicColumns (planarRule sixthCone readFifthIsolated readSixthIsolated)

-- The source age is merely a type index. No source catalog is constructed.
private abbrev Op := ActionProgram.Op false 0

private def repeatBlock (bit : Bool) (n e : Nat) : Program Op Γ .action :=
  (Program.node (.block bit n) .nil (.ret .here)).bind (ActionProgram.double false 0 e)

/-- For slots [a,b], compute c=b+a, then c+c+a followed by 120 live cells.
    The two uses of c share one computed value. The third a uses its own
    original slot again after two intermediate nodes. -/
private def combine : Program Op [.action,.action] .action :=
  .node .concat (.cons (.there .here) (.cons .here .nil))
    (.node .concat (.cons .here (.cons .here .nil))
      (.node .concat (.cons .here (.cons (.there (.there .here)) .nil))
        (.node (.block true 120) .nil
          (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))))

private def pair (a b : Word) : Word :=
  Graph.run combine (.cons a (.cons b .nil))

private def future (x : Int) : Bool := decide (x < 8 ∨ 9 ≤ x ∧ x < 18 ∨ 20 ≤ x)

/-- The test only expands the graph on a small instance. For larger
    doublings arithmetic on the constant runs gives a direct reference. -/
private def prepare : IO (List (Word × Input)) := do
  let small := (repeatBlock (Γ := []) false 3 2).bind ((repeatBlock true 7 3).bind combine)
  let literal := Graph.expand small .nil
  let simple := Graph.evaluate small
  unless literal.length == 33 && simple.width == FrontStream.span literal do
    throw (IO.userError "The small closed graph changed width.")
  let first := repeatBlock (Γ := []) true (5^100) 102
  let second := repeatBlock (Γ := []) false 3 334
  let begin ← IO.monoNanosNow
  let cachedA ← IO.mkRef (Graph.evaluate first)
  let cachedB ← IO.mkRef (Graph.evaluate second)
  let a ← cachedA.get
  let b ← cachedB.get
  let forward ← IO.mkRef (pair a b)
  let swapped ← IO.mkRef (pair b a)
  let finish ← IO.monoNanosNow
  let m := 4*10^100
  let n := 3*2^334
  let nodes := first.nodes+second.nodes+combine.nodes
  let edges := first.edges+second.edges+combine.edges
  unless nodes == 443 && edges == 880 && a.width == m && b.width == n do
    throw (IO.userError "Unexpected graph size or doubled width.")
  IO.println s!"Prepared two shared inputs and both slot orders in {(finish-begin)/1000} us. One order uses {nodes} nodes and {edges} edges. Checked {literal.length} literal blocks in a small closed graph."
  let one : Input := [⟨false,n⟩,⟨true,m⟩,⟨false,n⟩,⟨true,2*m+120⟩]
  let two : Input := [⟨true,m⟩,⟨false,n⟩,⟨true,m⟩,⟨false,2*n⟩,⟨true,120⟩]
  return [(← forward.get,one),(← swapped.get,two),(simple,literal)]

private def check (q : BlockProgram high v) (late : 60 ≤ v)
    (batch : List (Word × Input)) : IO Unit := do
  let code := q.catalog.compress (.inr ⟨0,none⟩)
  let bits := samples future 0 24
  let mut seen := []
  let mut cones := 0
  let mut isolated := 0
  let mut elapsed := 0
  for ((w,input),i) in batch.zipIdx do
    unless w.width == FrontStream.span input && w.replay.length ≤ 9 &&
        FrontStream.span w.replay == w.width do
      throw (IO.userError s!"Invalid replay in word {i}.")
    for initial in [code, .inl ⟨0,by omega⟩, .inl ⟨2*v-7,by omega⟩] do
      unless w.apply q late initial == q.advance late initial input do
        throw (IO.userError s!"Shared action disagreed with a direct advance in word {i}.")
    if i == 2 then continue
    let start ← IO.monoNanosNow
    let saved ← IO.mkRef (w.window q late code bits)
    elapsed := elapsed+((← IO.monoNanosNow)-start)
    let out ← saved.get
    unless out.length == 24 do throw (IO.userError "Expected 24 observations.")
    seen := (out.filter (fun answer => answer.1.1.1.1.1)).length :: seen
    let lo : Int := if i == 0 then -(8*10^100+120) else -120
    for (answer,j) in out.zipIdx do
      let x := (j : Int)-v
      if v < 100 then
        let row := FrontPair.join (advancePast (canonical 0) input) future
        let cone := sixthCone (planarRule high) row v x
        unless answer == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError s!"Cone mismatch at slot order {i}, offset {j}.")
        cones := cones+1
      else
        -- All these centers lie in the final long run for the first
        -- ordering, and deep inside a dead interval for the second.
        let expected : Response := if i == 0 then
          ((FrontQuad.readRun lo 7 v x,readFifthIsolated high lo 7 v x),
            readSixthIsolated high lo 7 v x)
          else (FrontFifth.blank,false)
        unless answer == expected do
          throw (IO.userError s!"Endpoint mismatch at slot order {i}, offset {j}.")
        isolated := isolated+1
  let counts := seen.reverse
  unless counts == (if v < 100 then [8,4] else [4,0]) do
    throw (IO.userError s!"Unexpected outer-line counts {counts}.")
  let age := if v < 100 then s!"age {v}" else s!"{v.log2+1}-bit age"
  let name := if high then "HighLife" else "Life"
  IO.println s!"{name}, {age}, 9 applications, {cones} cones, {isolated} endpoint checks. Two 24-column windows in {elapsed/1000} us, outer counts {counts}."
  (← IO.getStdout).flush

def main : IO Unit := do
  let stored ← IO.mkRef (← prepare)
  for high in [false,true] do
    for v in [62,4*10^100+62] do
      if late : 60 ≤ v then
        let prepared ← IO.mkRef (BlockProgram.prepare (t := v) (Compiled.prepare high (phaseOf v)))
        check (← prepared.get) late (← stored.get)
      else throw (IO.userError "Invalid target age.")

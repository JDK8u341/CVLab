import CVLab.FrontSixthCutWindow

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontFifth.History (advancePast canonical phaseOf)
open CVLab.PeriodicColumns (planarRule sixthCone readFifthIsolated readSixthIsolated)

private def units (bits : List Bool) : Input := bits.map (fun bit => ⟨bit,1⟩)

private def future (x : Int) : Bool :=
  decide (x < 8 ∨ (9 ≤ x ∧ x < 18) ∨ 20 ≤ x)

/-- The entire output window lies in a known maximal run [lo,hi] of the
    original row. Read each column in those coordinates, independently
    of both the scan and the recentered, clipped cut representation. -/
private def isolated (high : Bool) (t : Nat) (lo hi x : Int) : Response :=
  ((FrontQuad.readRun lo hi t x,readFifthIsolated high lo hi t x),
    readSixthIsolated high lo hi t x)

private structure Example (high : Bool) (t : Nat) where
  code : CompactCode high t
  pastLength : Nat
  left : Input
  right : Input
  merged : Input
  lo : Int
  hi : Int

private def casesFor (q : BlockProgram high t) (late : 60 ≤ t) : List (Example high t) :=
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  let empty : Input := [⟨false,0⟩]
  [⟨blank,0,[⟨true,t⟩],[⟨false,0⟩,⟨true,t-4⟩],[⟨true,2*t-4⟩],4-2*(t : Int),7⟩,
   ⟨.inl ⟨2*t-10,by omega⟩,2*t-3,empty,[],[],3-2*(t : Int),7⟩,
   ⟨blank,0,[⟨false,4⟩,⟨true,t-3⟩],[⟨true,t⟩,⟨false,1⟩],
     [⟨false,4⟩,⟨true,2*t-3⟩,⟨false,1⟩],2-2*(t : Int),-2⟩,
   ⟨.inl ⟨t-11,by omega⟩,t-4,[⟨true,t⟩,⟨false,1⟩],[⟨false,3⟩],
     [⟨true,t⟩,⟨false,4⟩],-2*(t : Int),-5⟩]

private def check (q : BlockProgram high t) (late : 60 ≤ t) : IO Unit := do
  let bits := samples future 0 24
  let mut cones := 0
  let mut outer := 0
  let mut sixth := 0
  let mut elapsed := 0
  for (item,i) in (casesFor q late).zipIdx do
    let w := (encode item.left).append (encode item.right)
    let merged := encode item.merged
    let code := item.code
    let start := w.apply q late code
    unless (w.window q late code []).isEmpty && w.width == merged.width &&
        start == q.advance late code item.merged do
      throw (IO.userError s!"Invalid word or empty window in case {i}.")
    let clock ← IO.monoNanosNow
    let out ← IO.mkRef (w.window q late code bits)
    elapsed := elapsed + ((← IO.monoNanosNow)-clock)
    let result ← out.get
    unless result.length == 24 && result == merged.window q late code bits do
      throw (IO.userError s!"Splitting a constant block changed window {i}.")
    let final := q.advance late start (units bits)
    for k in [0,1,7,8,9,13,24] do
      let left := bits.take k
      let right := bits.drop k
      let a := scan q late start left
      let b := scan q late a.2 right
      let moved := merged.append (encode (units left))
      unless a.1 ++ b.1 == result && b.2 == final && a.2 == moved.apply q late code &&
          b.1 == moved.window q late code right do
        throw (IO.userError s!"Failed to resume at bit {k} of window {i}.")
    for (answer,j) in result.zipIdx do
      let x := (j : Int)-t
      let word := item.merged ++ units (bits.take j)
      let single := (encode word).cut q late code (future j)
      unless item.lo ≤ x && x ≤ item.hi && answer == single &&
          answer == isolated high t item.lo item.hi x do
        throw (IO.userError s!"Point mismatch in window {i}, column {j}.")
      if answer.1.1.1.1.1 then outer := outer+1
      if answer.2 then sixth := sixth+1
      if t < 100 && [0,4,7,8,23].contains j then
        let past := canonical item.pastLength
        let row := FrontPair.join (advancePast past item.merged) future
        let cone := sixthCone (planarRule high) row t x
        unless answer == (FrontFifth.readColumn cone.outer,cone.sixth) &&
            answer == q.catalog.decode late start future j do
          throw (IO.userError s!"Physical mismatch in window {i}, column {j}.")
        cones := cones+1
  unless outer == 9 && sixth == (if high then 4 else 8) do
    throw (IO.userError s!"Unexpected channel activity, outer {outer}, sixth {sixth}.")
  let age := if t < 100 then s!"age {t}" else s!"{t.log2+1}-bit age"
  let name := if high then "HighLife" else "Life"
  IO.println s!"{name}, {age}, 4 empty and 4 length-24 windows, 28 resumptions, 96 cuts, 96 isolated reads, {cones} cones. Lit outer {outer}, sixth {sixth}. Four windows in {elapsed/1000} us after preparation."
  (← IO.getStdout).flush

def main : IO Unit := do
  for high in [false,true] do
    for t in [62,4*10^100+62] do
      if late : 60 ≤ t then
        let prepared ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t)))
        check (← prepared.get) late
      else throw (IO.userError "Age below 60.")

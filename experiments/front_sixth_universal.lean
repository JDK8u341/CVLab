import CVLab.FrontSixthRelativeUniversal
import CVLab.FrontSixthLayout
import CVLab.FrontSixthNaturalGraph

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontFifth.History (phaseOf)
open Relative.Universal Dense
open CVLab.SharedProgram
open CVLab.FrontFifth.History (advancePast canonical)
open CVLab.PeriodicColumns (planarRule sixthCone readFifthIsolated readSixthIsolated)

private def huge := 4*10^100+62
private def suffix (w : Nat) : Input := [⟨false,w-7⟩,⟨true,7⟩]
private def reset (w m : Nat) : Input := [⟨false,w-m-2⟩,⟨true,m⟩,⟨false,1⟩,⟨true,1⟩]

/-- Check the absolute batch pointer as well as the rank within this
    width. The flash subindex is zero only while it is compressed. -/
private def checkRank (z w : Nat) : IO Bool := do
  let a := restore z
  let x := slot w a.form
  let small := compress x
  unless locate z == w && a.width == w && (Relative.name a).minWidth == w &&
      (Relative.shortest a).width == w && ordinal a == z && compile a.replay == z &&
      start w + localRank a == z && first w x == w && expand w small == x do
    throw (IO.userError s!"Invalid round trip at z={z}, w={w}.")
  match x.1 with
  | .flash h k base =>
    unless small.2 == 0 && w == 8*x.2 + base + h.val + 2 &&
        Relative.name a == .reset k.val (some (h,x.2,base)) do
      throw (IO.userError s!"Incorrect flash pointer at {z}.")
    return true
  | _ => return false

private def prefixChecks : IO Unit := do
  let begin ← IO.monoNanosNow
  let mut z := 0
  let mut flash := 0
  let mut counts := (0,0,0)
  for w in [:136] do
    unless z == start w && z + inc w == Relative.capacity w do
      throw (IO.userError s!"Bad cumulative count at {w}.")
    for _ in [:inc w] do
      if ← checkRank z w then flash := flash+1
      match probes z with
      | 6 => counts := (counts.1+1,counts.2)
      | 7 => counts := (counts.1,counts.2.1+1,counts.2.2)
      | 3 => counts := (counts.1,counts.2.1,counts.2.2+1)
      | _ => throw (IO.userError "Unexpected search depth.")
      z := z+1
  let finish ← IO.monoNanosNow
  unless z == 4242 && flash == 303 && start 120 == 3518 && counts == (211,3307,724) &&
      ((List.range 8).map fun j => inc (120+j)) == [40,45,45,44,49,46,44,49] do
    throw (IO.userError "Initial counts or first two periods changed.")
  IO.println s!"0..{z-1} verified in {(finish-begin)/1000} us, {flash} flash pointers. Interior probes 6/7/3 occurred {counts} times."

/-- Repeat the first complete period at a very large batch number,
    including the two ranks just outside that period. -/
private def farChecks : IO Unit := do
  let w₀ := 120 + 8*huge
  let z₀ := 3518 + 362*huge
  let mut flash := 0
  for i in [:364] do
    let z := z₀+i-1
    let w := locate (3518+i-1) + 8*huge
    unless probes z == 3 do throw (IO.userError "Unexpected far search depth.")
    if ← checkRank z w then
      flash := flash+1
      if 0 < i && i ≤ 362 then
        let old := restore (3518+i-1)
        let oldSlot := slot old.width old.form
        let newSlot := slot w (restore z).form
        unless oldSlot.1 == newSlot.1 && newSlot.2 == oldSlot.2+huge do
          throw (IO.userError "Flash batch did not translate by the required amount.")
  unless flash == 123 && start w₀ == z₀ && start (w₀+8) == z₀+362 &&
      locate (z₀-1) == w₀-1 && locate (z₀+362) == w₀+8 do
    throw (IO.userError "Far period boundary changed.")
  IO.println s!"364 far ranks checked at batch 4*10^100+62, including {flash} flashes, three probes each."

private def algebra : IO Unit := do
  let inputs := [[],[⟨true,7⟩],suffix 8,suffix huge,reset 128 120,reset huge 121,
    reset huge (huge-7),[⟨true,huge⟩]]
  unless compile (suffix huge) == 93 && compile (suffix 8) == 93 &&
      compile [⟨true,7⟩] != 93 && compile (reset huge 121) == 3679 &&
      compile (reset 128 120) == 3679 && compile (reset 128 118) != 3679 do
    throw (IO.userError "Wrong cross-width identification.")
  for a in inputs do
    let x := compile a
    let u := Layout.compile a
    for b in inputs do
      let joined := append x (compile b)
      let placed := Layout.restore (Layout.append u (Layout.compile b))
      unless joined == compile (a++b) && ordinal placed.word == joined &&
          placed.width == FrontStream.span (a++b) do
        throw (IO.userError "Unbounded append mismatch.")
    for n in [0,1,2,7,huge] do
      let relative := power x n
      let placed := Layout.restore (Layout.power u n)
      unless relative == ordinal placed.word && placed.width == FrontStream.span a*n do
        throw (IO.userError "Unbounded power mismatch.")
      if n < huge then
        unless relative == compile (copies a n) do throw (IO.userError "Literal power mismatch.")
  unless power 93 huge == 93 && power 3679 huge == 3679 &&
      power (compile [⟨true,huge⟩]) huge == compile [⟨true,huge*huge⟩] do
    throw (IO.userError "Unexpected large power.")
  IO.println "64 appends and 40 powers match layout, including eight 335-bit exponents. Stable suffix/reset ids 93 and 3679."

private def seed : Program (ActionProgram.Op false 0) [] .action :=
  .node (.block false 5) .nil (.node (.block true 121) .nil
    (.node .concat (.cons (.there .here) (.cons .here .nil))
      (.node (.block false 1) .nil
        (.node .concat (.cons (.there .here) (.cons .here .nil))
          (.node (.block true 1) .nil
            (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))))))

/-- Time only the three graph interpreters, using the same closed program.
    Expanding the 334-fold doubling as a list is never requested. -/
private def graphCheck (e : Nat) : IO (Nat × Nat) := do
  let input := reset 128 121
  let g ← IO.mkRef (seed.bind (ActionProgram.double false 0 e))
  let graph ← g.get
  let init ← IO.monoNanosNow
  let r ← IO.mkRef (NaturalGraph.relative graph)
  let rel ← IO.monoNanosNow
  let p ← IO.mkRef (NaturalGraph.placed graph)
  let loc ← IO.monoNanosNow
  let w ← IO.mkRef (NaturalGraph.width graph)
  let endWidth ← IO.monoNanosNow
  let z ← r.get
  let y ← p.get
  let width ← w.get
  unless z == 3679 && z == power (compile input) (2^e) && y == Layout.power (Layout.compile input) (2^e) &&
      width == 128*2^e && (Layout.restore y).width == width && ordinal (Layout.restore y).word == z &&
      graph.nodes == 7+e && graph.edges == 6+2*e do
    throw (IO.userError "Graph evaluation mismatch.")
  if e ≤ 4 then
    let literal := Graph.expand graph .nil
    unless compile literal == z && Layout.compile literal == y && literal.length == 4*2^e do
      throw (IO.userError "Literal graph mismatch.")
  IO.println s!"{e} doublings, {graph.nodes} nodes, {graph.edges} edges. Relative {z} ({z.log2+1} bits) in {(rel-init)/1000} us, layout {y.log2+1} bits in {(loc-rel)/1000} us, span {width.log2+1} bits in {(endWidth-loc)/1000} us."
  return (z,y)

/-- The finite reference cone is centered at the cut, so at age 62 it
    uses only the final copy of the 128-cell seed. The second input is
    a long isolated run ending at column 7 of the observation window. -/
private def windows (high : Bool) (t : Nat) (late : 60 ≤ t) (pair : Nat × Nat) : IO Unit := do
  let init ← IO.monoNanosNow
  let held ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare high (phaseOf t)))
  let q ← held.get
  let ready ← IO.monoNanosNow
  let bits := List.replicate 8 true
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  let run : Input := [⟨false,huge⟩,⟨true,2*t-4⟩]
  let cases := [(pair,reset 128 121),((compile run,Layout.compile run),run)]
  let mut restoreNs := 0
  let mut relativeNs := 0
  let mut layoutNs := 0
  let mut lit := []
  let mut graphSixth := []
  for (((z,y),input),i) in cases.zipIdx do
    let unpackStart ← IO.monoNanosNow
    let a ← IO.mkRef (restore z)
    let b ← IO.mkRef (Layout.restore y).word
    let x ← a.get
    let u ← b.get
    let begin ← IO.monoNanosNow
    let left ← IO.mkRef (x.window q late blank bits)
    let middle ← IO.monoNanosNow
    let right ← IO.mkRef (u.window q late blank bits)
    let stop ← IO.monoNanosNow
    restoreNs := restoreNs + (begin-unpackStart)
    relativeNs := relativeNs + (middle-begin)
    layoutNs := layoutNs + (stop-middle)
    let out ← left.get
    unless out == (← right.get) && out.length == 8 do throw (IO.userError "Changed window.")
    lit := (out.filter (fun col => col.1.1.1.1.1)).length :: lit
    for (answer,j) in out.zipIdx do
      if i == 0 && answer.2 then graphSixth := j :: graphSixth
      let direct := q.advance late blank (input ++ [⟨true,j⟩])
      unless answer == readCut q late direct true do throw (IO.userError "Direct point mismatch.")
      let center := (j : Int)-t
      if t == 62 then
        let row := FrontPair.join (advancePast (canonical 0) input) (fun j => decide (j ≤ 7))
        let cone := sixthCone (planarRule high) row t center
        unless answer == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError "Physical cone mismatch.")
      else if i == 1 then
        let lo := -((2*t-4 : Nat) : Int)
        let expected := ((FrontQuad.readRun lo 7 t center,readFifthIsolated high lo 7 t center),
          readSixthIsolated high lo 7 t center)
        unless answer == expected do throw (IO.userError "Isolated run mismatch.")
  unless lit.reverse == [0,4] && (high || t != 62 || graphSixth.reverse == [1,4]) do
    throw (IO.userError "Lost a nontrivial window.")
  let label := if high then "HighLife" else "Life"
  let context := if t == 62 then "age 62, 16 cones" else "335-bit age, eight endpoint checks"
  IO.println s!"{label}, {context}. Prepare {(ready-init)/1000} us, restore both pairs {(restoreNs)/1000} us. Two eight-column windows on restored words, relative {relativeNs/1000} us, layout {layoutNs/1000} us, outer lit counts {lit.reverse}, graph sixth-line hits {graphSixth.reverse}."

def main : IO Unit := do
  prefixChecks
  farChecks
  algebra
  let _ ← graphCheck 2
  let pair ← graphCheck 334
  for high in [false,true] do
    windows high 62 (by decide) pair
    windows high huge (by decide) pair

import CVLab.FrontSixthAllAgesBound
import CVLab.FrontSixthCutRead

open CVLab CVLab.FrontSixth.History CVLab.FrontSixth.History.ActionRank
open CVLab.FrontSixth.History.ActionRank.Horizon
open CVLab.FrontFifth.History (phaseOf advancePast canonical Segment)
open AllAges

private def parser : IO Unit := do
  let mut accepted := 0
  let mut rejected := 0
  for width in [:21] do
    for z in [:29*width+3] do
      if let some item := check? width z then
        unless item.width == width && item.code.val == z &&
            FrontStream.span item.replay == width && item.replay.length ≤ 9 do
          throw (IO.userError "Invalid width or payload after validation.")
        accepted := accepted+1
      else
        rejected := rejected+1
  IO.println s!"Checked every payload through 29L+2 for widths 0..20. Accepted {accepted}, rejected {rejected}."

private def samples (m : Nat) : List Input :=
  let mixed : List Input := [[],[⟨false,0⟩],[⟨true,6⟩],[⟨false,1⟩],[⟨true,9⟩,⟨false,1⟩],
    [⟨false,2⟩,⟨true,13⟩,⟨false,0⟩,⟨true,7⟩],
    [⟨true,1⟩,⟨false,1⟩,⟨true,m⟩,⟨false,1⟩,⟨true,2⟩,⟨false,1⟩],
    [⟨true,57⟩,⟨false,m⟩,⟨true,3⟩],[⟨false,m⟩,⟨true,1⟩,⟨false,1⟩,⟨true,6⟩]]
  mixed ++ (List.finRange 29).map (Pulse.word 62 638 0)

private def check (q : BlockProgram high v) (late : 60 ≤ v)
    (words : List (Input × Word)) (wide : Word) (m : Nat) : IO Unit := do
  let codes : List (CompactCode high v) :=
    [q.catalog.compress (.inr ⟨0,none⟩),.inl ⟨0,by omega⟩,.inl ⟨2*v-7,by omega⟩]
  let mut probes := 0
  let mut cones := 0
  for ((raw,item),i) in words.zipIdx do
    let pieces := splitTail 7 raw
    let a := encode pieces.1
    let b := encode pieces.2
    let c := encode [⟨false,1⟩,⟨true,2⟩]
    let left := (a.append b).append c
    let right := a.append (b.append c)
    unless left.width == item.width+3 && right.width == left.width do
      throw (IO.userError "Nested replay changed the span.")
    for code in codes do
      let original := q.advance late code raw
      let expected := q.advance late original [⟨false,1⟩,⟨true,2⟩]
      unless item.apply q late code == original && left.apply q late code == expected &&
          right.apply q late code == expected && q.advance late code item.replay == original do
        throw (IO.userError s!"All-age action or repeated replay mismatch for word {i}.")
      probes := probes+1
    if v < 100 && (i == 6 || i == 9 || i == 12) then
      let past := canonical 23
      let future := fun z : Int => z % 9 == 3
      let row := FrontPair.join (advancePast past raw) future
      for j in ([0,1,7] : List Nat) do
        let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row v ((j : Int)-v)
        unless item.decode q late past future j == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError "All-age word disagreed with direct physical evolution.")
        cones := cones+1
      for bit in [false,true] do
        let row := FrontPair.join (advancePast past raw) (fun _ => bit)
        let col := PeriodicColumns.sixthCone (PeriodicColumns.planarRule high) row v (-(v : Int))
        unless item.cut q late (q.catalog.encode past) bit == (FrontFifth.readColumn col.outer,col.sixth) do
          throw (IO.userError "Endpoint read disagreed with direct physical evolution.")
        cones := cones+1
  let code ← IO.mkRef (q.catalog.compress (.inr ⟨0,none⟩))
  let start ← IO.monoNanosNow
  let result ← IO.mkRef (wide.cut q late (← code.get) true)
  let finish ← IO.monoNanosNow
  let outer := (← result.get).1.1.1.1.1
  unless outer == decide (2*v ≤ m) do
    throw (IO.userError "Late query crossed the wrong physical threshold.")
  let label := if v < 100 then s!"age {v}" else s!"{v.log2+1}-bit age"
  IO.println s!"HighLife {high}, {label}, {probes} direct/replay/left/right probes, {cones} cones. Six bits {← result.get} in {(finish-start)/1000} μs."
  (← IO.getStdout).flush

def main : IO Unit := do
  parser
  let age := 4*10^100+62
  let m := 2*age
  -- Eight large run parameters separated by exactly seven dead cells.
  let long : Input := (List.range 7).flatMap (fun i => [⟨true,m+17*i⟩,⟨false,1⟩]) ++ [⟨true,m⟩]
  let original := (Segment.compile long).blocks
  let lengths := (original.filter fun b => b.value).map fun b => b.length
  let cost := (lengths.map fun n => n.log2+1).sum
  let wide ← IO.mkRef (encode long)
  let w ← wide.get
  unless lengths.length == 8 && w.replay.length == 2 do throw (IO.userError "Wrong size comparison.")
  IO.println s!"Eight retained run lengths use {cost} unsigned value bits. New payload bound {(29*w.width).log2+1} bits plus {w.width.log2+1} span bits. Replay uses {w.replay.length} blocks."
  let mut stored := []
  for raw in samples m do
    let item := encode raw
    let some verified := check? item.width item.code.val | throw (IO.userError "Rejected generated payload.")
    stored := (raw,verified) :: stored
  let batch ← IO.mkRef stored.reverse
  for high in [false,true] do
    for v in [62,70,age,age+4] do
      if late : 60 ≤ v then
        let ready ← IO.mkRef (BlockProgram.prepare (t := v) (Compiled.prepare high (phaseOf v)))
        check (← ready.get) late (← batch.get) (← wide.get) m
      else throw (IO.userError "Invalid read age.")

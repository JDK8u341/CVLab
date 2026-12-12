import CVLab.FrontSixthAllAgesRewrite
import CVLab.FrontSixthAllAgesSharp

open CVLab CVLab.SharedProgram CVLab.FrontSixth.History
open CVLab.FrontSixth.History.ActionRank CVLab.FrontSixth.History.ActionRank.Horizon.AllAges
open CVLab.FrontFifth.History (phaseOf canonical advancePast)

private def blockGraph (t : Nat) : Program (ActionProgram.Op false 0) [] .action :=
  .node (.block false 1) .nil
    (.node (.block true (2*t-11)) .nil
      (.node .concat (.cons (.there .here) (.cons .here .nil))
        (.node (.block false 7) .nil
          (.node .concat (.cons (.there .here) (.cons .here .nil)) (.ret .here)))))

private def check (q : BlockProgram true t) (late : 60 ≤ t) : IO Unit := do
  let blank := q.catalog.compress (.inr ⟨0,none⟩)
  let code := q.advance late blank (prior t)
  let inputs : List Input := [[],[⟨false,0⟩],[⟨true,1⟩],deadUnit,[⟨true,2⟩,⟨false,1⟩],
    [⟨false,1⟩,⟨true,3⟩],[⟨false,1⟩,⟨true,7⟩],prior t ++ copies deadUnit 7]
  let mut checked := 0
  for input in inputs do
    let item := encode input
    for n in [:13] do
      let repeated := item.power n
      let direct := copies input n
      unless repeated.width == FrontStream.span direct &&
          (compactCopies item.replay n).length ≤ 73 do
        throw (IO.userError "Unexpected length or rewrite size.")
      for start in [blank,code] do
        unless repeated.apply q late start == q.advance late start direct do
          throw (IO.userError "Power changed an action.")
        checked := checked+1
  let mut cones := 0
  for n in [7,8] do
    for bit in [false,true] do
      let result := ((encode deadUnit).power n).cut q late code bit
      unless result.2 == (n == 7) do throw (IO.userError "Seventh/eighth pulse missing.")
      if t < 100 then
        let row := FrontPair.join (advancePast (canonical 0) (prior t ++ copies deadUnit n)) (fun _ => bit)
        let cone := PeriodicColumns.sixthCone (PeriodicColumns.planarRule true) row t (-(t : Int))
        unless result == (FrontFifth.readColumn cone.outer,cone.sixth) do
          throw (IO.userError "Seventh/eighth pulse disagreed with direct cone.")
        cones := cones+1
  let live := (encode [⟨true,1⟩]).power (2*t)
  unless (live.cut q late blank true).1.1.1.1.1 && live.width == 2*t do
    throw (IO.userError "Long live shift missed the outer threshold.")
  let e := 512
  let graph := blockGraph t
  let chain := graph.bind (ActionProgram.double false 0 e)
  let begin ← IO.monoNanosNow
  let repeated ← IO.mkRef (Graph.evaluate chain)
  let middle ← IO.monoNanosNow
  let fast ← IO.mkRef (Graph.powerOfTwo graph e)
  let finish ← IO.monoNanosNow
  let a ← repeated.get
  let b ← fast.get
  let bits := [false,true,false,true,true,true]
  let window := b.window q late blank bits
  unless a.width == b.width && b.width == 2^e*(1+(2*t-11)+7) &&
      a.window q late blank bits == window && window[0]!.2 &&
      a.apply q late code == b.apply q late code do
    throw (IO.userError "Large graph replacement changed width, action or window.")
  IO.println s!"HighLife {t.log2+1}-bit age, {checked} power probes, seven/eight critical bits 1/0, {cones} cones. {chain.nodes} nodes and {chain.edges} edges, width uses {b.width.log2+1} bits. Construction {(middle-begin)/1000} us vs {(finish-middle)/1000} us. Six-column window agrees."

def main : IO Unit := do
  for t in [61,4*10^100+61] do
    if late : 60 ≤ t then
      let q ← IO.mkRef (BlockProgram.prepare (t := t) (Compiled.prepare true (phaseOf t)))
      check (← q.get) late
    else throw (IO.userError "Invalid age.")
